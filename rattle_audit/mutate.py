"""Breaks each function on purpose, and lists the wrong bodies that still meet its contract."""
import argparse
import contextlib
import json
import os
import queue
import re
import shutil
import signal
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

from . import proofs
from .lex import lex
from .project import Review, find_crates, read_crate
from .source import Parser, line_of, squeeze

SURVIVED, REFUSED, BROKEN, TIMEOUT = "survived", "refused", "broken", "timeout"
SWAPS = {
    "<": "<=", "<=": "<", ">": ">=", ">=": ">", "==": "!=", "!=": "==", "&&": "||", "||": "&&",
    "+": "-", "-": "+", "*": "+", "/": "*", "%": "/", "+=": "-=", "-=": "+=",
}
OPERATOR = re.compile(r"(<=|>=|==|!=|&&|\|\||\+=|-=|[<>+\-*/%])\s")
INTEGER = re.compile(r"(\d[\d_]*?)_?((?:[iu](?:8|16|32|64|128|size))?)")
INTS = {sign + size for sign in "iu" for size in ("8", "16", "32", "64", "128", "size")}
KEYWORDS = {"return", "in", "if", "while", "match", "else", "break", "let", "mut", "as", "move", "for", "loop"}
KEPT = {"let", "use", "const", "static", "fn", "struct", "enum", "impl", "trait", "type", "mod", "pub", "ghost",
        "return", "break", "continue", "macro_rules", "unsafe", "extern"}
BLOCKS = {"if", "while", "for", "loop", "match"}


@dataclass
class Mutant:
    function: str  # as the code writes it
    name: str  # as the prover writes it
    file: str
    line: int
    what: str
    start: int
    end: int
    text: str
    public: bool  # whether a person has to read its contract, as rattle-audit lists them
    whole: bool = False  # whether it replaces the whole body
    status: str = ""
    proof: str = ""  # what its proof needed, if not the crate's own proofs alone

    def apply(self, src):
        return src[: self.start] + self.text + src[self.end :]


def proof_name(f):
    """What the prover calls a function: `m::f` is `m-f`, and a method is `m-impl-Type-T-f`."""
    owner = ["impl", f.header] if f.header else [f.owner] if f.owner else []
    return "-".join([*f.modules, *owner, f.name])


def constant(result):
    """Bodies that ignore the arguments."""
    if not result or result == "()":
        return [""]
    if result == "bool":
        return ["true", "false"]
    if result in INTS:
        return ["0", "1"]
    if result.startswith("Option<"):
        return ["None"]
    if result.startswith("Vec<"):
        return ["Vec::new()"]
    if result == "String":
        return ["String::new()"]
    if result.startswith("Result<()"):
        return ["Ok(())"]
    return []


LIST = re.compile(r"&(?:'\w+ )?(mut )?(?:\[(\w+)\]|Vec<(\w+)>)")


def cheats(f):
    """Whole bodies that do no work: they ignore the arguments, give one back, or fill with zeros."""
    result = squeeze(f.result)
    out = constant(result)
    for p in f.params:
        if not re.fullmatch(r"\w+", p.name):
            continue
        kind = squeeze(p.type)
        if kind == result and (kind in INTS or kind == "bool"):
            out.append(p.name)
        elif result == f"Option<{kind}>" and kind in INTS:
            out.append(f"Some({p.name})")
        elif (m := LIST.fullmatch(kind)) and (item := m[2] or m[3]) in INTS:
            if not m[1]:
                for form in ("{}", "Some({})"):
                    if result == form.replace("(", "<").replace(")", ">").replace("Some", "Option").format(f"Vec<{item}>"):
                        out += [form.format(f"{p.name}.to_vec()"), form.format(f"vec![0; {p.name}.len()]")]
            elif not result:
                out.append(f"{p.name}.fill(0);")
                if m[3]:
                    out.append(f"{p.name}.clear();")
    return out


class Breaker:
    def __init__(self, src, rust_only):
        self.src = src
        self.p = Parser(src, "", contracts=not rust_only)
        self.toks = self.p.toks

    def of(self, f, inner):
        """The edits of one body, as (start, end, text, what). `inner` has the bodies of functions within it."""
        opening, closing = f.body
        found = []
        old = self.src[opening + 1 : closing].strip()
        for body in cheats(f):
            if body != old:
                found.append((opening + 1, closing, f" {body} " if body else "", f"the whole body is {body or 'empty'}"))
        first = next(i for i, t in enumerate(self.toks) if t.pos == opening)
        for i in range(first, self.p.close[first]):
            t = self.toks[i]
            if any(a <= t.pos <= b for a, b in inner) or t.kind == "clause":
                continue
            if t.kind == "punct" and t.text == "{":
                found += self.statements(i, f)
            found += self.token(i)
        return found

    def statements(self, i, f):
        """Deletes each statement of the block at i that gives no value."""
        toks, close, j = self.toks, self.p.close[i], i + 1
        while j < close:
            first, k, done = j, j, False
            while k < close and not done:
                if self.p.is_at(k, ";"):
                    done = True
                elif k in self.p.close:
                    ends = toks[k].text == "{" and toks[first].text in BLOCKS
                    k = self.p.close[k]
                    done = ends and (k + 1 >= close or toks[k + 1].text not in ("else", ".", "?", ";"))
                if not done:
                    k += 1
            if not done:
                return  # a value, or the arms of a `match`
            gives = k + 1 == close and toks[k].text == "}" and f.result
            if toks[first].kind != "clause" and toks[first].text not in KEPT | {"#", ";"} and not gives:
                a, b = toks[first].pos, toks[k].end
                yield a, b, "", f"without `{shorten(self.src[a:b])}`"
            j = k + 1

    def token(self, i):
        t, before = self.toks[i], self.toks[i - 1]
        if t.kind == "punct" and self.src[t.pos - 1].isspace() and (m := OPERATOR.match(self.src, t.pos)):
            operand = before.kind in ("num", "str") or before.text in (")", "]") or (
                before.kind == "id" and before.text not in KEYWORDS)
            if operand:
                new = SWAPS[m[1]]
                yield t.pos, m.end(1), new, f"`{m[1]}` is `{new}`"
        elif t.kind == "num" and before.text != "." and (m := INTEGER.fullmatch(t.text)):
            value = int(m[1].replace("_", ""))
            for n in (value + 1, value - 1):
                if n >= 0:
                    yield t.pos, t.end, f"{n}{m[2]}", f"`{t.text}` is `{n}{m[2]}`"
        elif t.kind == "id" and t.text in ("true", "false"):
            new = "false" if t.text == "true" else "true"
            yield t.pos, t.end, new, f"`{t.text}` is `{new}`"
        elif t.kind == "id" and t.text == "if" and not self.p.is_at(i + 1, "let"):
            # The test of an `if`, but not a match guard's, which ends in `=>`.
            j = i + 1
            while j < len(self.toks) and not (self.toks[j].text in ("{", "=>") and self.toks[j].kind == "punct"):
                j = self.p.close.get(j, j) + 1
            if self.p.is_at(j, "{") and not any(self.p.is_at(k, "let") for k in range(i, j)):
                a, b = self.toks[i + 1].pos, self.toks[j - 1].end
                yield a, b, f"!({self.src[a:b]})", f"`if {shorten(self.src[a:b])}` is negated"


def shorten(text, most=60):
    text = squeeze(text)
    return text if len(text) <= most else text[: most - 2] + ".."


def mutants(crate, only=()):
    """The mutants of each function whose own text has an `ensures`, and the functions that were left out."""
    found, sources = [], {}
    surface = {id(f) for f in Review(crate, {crate.name: crate}).surface}
    bodies = [f for f in crate.functions if f.body and not f.test]
    for f in bodies:
        if not f.of("ensures") or (only and not any(f.path.startswith(o) for o in only)):
            continue
        path = crate.root / f.file
        if path not in sources:
            src = path.read_text(encoding="utf-8")
            sources[path] = (src, Breaker(src, path.suffix == ".rs"))
        src, breaker = sources[path]
        inner = [g.body for g in bodies if g.file == f.file and f.body[0] < g.body[0] and g.body[1] < f.body[1]]
        seen = set()
        for start, end, text, what in breaker.of(f, inner):
            made = squeeze(src[:start] + text + src[end:])
            if made not in seen:
                seen.add(made)
                whole = (start, end) == (f.body[0] + 1, f.body[1])
                found.append((path, Mutant(f.path, proof_name(f), f.file, line_of(src, start), what, start, end, text, id(f) in surface, whole)))
    return found


class ToolError(Exception):
    pass


def run(command, cwd):
    done = subprocess.run(command, cwd=cwd, capture_output=True, text=True)
    if done.returncode:
        raise ToolError(f"`{' '.join(map(str, command))}` failed:\n{done.stderr.strip()[-3000:]}")
    return done.stdout.strip()


def workspace_of(folder):
    for parent in [folder, *folder.parents]:
        if (parent / "MODULE.bazel").is_file():
            return parent
    raise ToolError(f"no MODULE.bazel at or above {folder}")


def build_trial(workspace, target, bazel):
    """Builds the target's `.dev` script, and returns it."""
    label = f"{target}.dev"
    run([bazel, "build", label], workspace)
    files = run([bazel, "cquery", "--output=files", label], workspace).splitlines()
    return Path(run([bazel, "info", "execution_root"], workspace)) / files[0]


def locate(folder, crate, target, bazel):
    """The workspace of a crate, its target, its place in the workspace and its trial."""
    here = Path(os.path.abspath(folder))  # links stay, since Bazel goes by their own paths
    workspace = workspace_of(here)
    place = here.relative_to(workspace)
    if not target:
        rules = [r for r in crate.rules if r.kind in ("rattle_library", "rattle_binary")]
        rules = rules or [r for r in crate.rules if r.name == crate.name]  # a macro that makes one
        if len(rules) != 1:
            raise ToolError("say which rule to prove with --target")
        target = f"//{'' if place == Path() else place.as_posix()}:{rules[0].name}"
    return workspace, target, place, build_trial(workspace, target, bazel)


class Worker:
    """A copy of what the trial reads, mostly links, so that a mutant never touches your files."""

    def __init__(self, script, folder, limit, crate, place):
        self.limit, self.crate = limit, crate
        shutil.copytree(f"{script}.runfiles", folder / "files", symlinks=True)
        self.root = folder / "files" / "_main"
        self.script = script
        self.state = folder / "state"
        self.proofs = Path(place, "proofs")  # relative to the root
        self.has_proofs = (self.root / self.proofs / "Lib.antt").is_file()

    def trial(self, name, *extra):
        env = {**os.environ, "RATTLE_DEV_STATE": str(self.state)}
        process = subprocess.Popen(
            [self.script, "--only", name, "--no-callees", *extra], cwd=self.root, env=env, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            out, _ = process.communicate(timeout=self.limit)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.communicate()
            return TIMEOUT, ""
        return verdict(process.returncode, out), out

    @contextlib.contextmanager
    def files(self, changed):
        """Puts other text in some files for a while."""
        before = {}
        try:
            for name, text in changed.items():
                place = self.root / name
                before[place] = place.read_bytes() if place.is_file() else None
                place.parent.mkdir(parents=True, exist_ok=True)
                place.unlink(missing_ok=True)  # it may be a link to your file
                place.write_text(text, encoding="utf-8")
            yield
        finally:
            for place, data in before.items():
                place.unlink(missing_ok=True)
                if data is not None:
                    place.write_bytes(data)

    def lemmas(self, texts, name=None):
        """The files and arguments that add lemmas to the proofs, without those for `name`."""
        old = {}
        if self.has_proofs:
            for path in (self.root / self.proofs).rglob("*.antt"):
                old[path.relative_to(self.root)] = path.read_text(encoding="utf-8")
        new = {p: proofs.without(t, name) for p, t in old.items()} if name else dict(old)
        lib, args = self.proofs / "Lib.antt", []
        named = []
        for n, lemma in enumerate(texts):
            module = f"{proofs.MODULE}-{n}"
            file = self.proofs / f"{module}.antt"
            new[file] = proofs.lemma_file(lemma, module)
            args += ["--antt", f"{module}.antt={file}"]
            named.append((module, lemma[1]))
        if named:
            new[lib] = proofs.with_lemmas(new.get(lib, ""), self.crate, named)
            if not self.has_proofs:
                args += ["--antt", f"Lib.antt={lib}"]
        return {p: t for p, t in new.items() if old.get(p) != t}, args

    def provable(self, name, lemmas):
        """Those lemmas that Rattle proves, at most one for each spec. `name` is a function that proves."""
        kept = {}
        for lemma in lemmas:
            if lemma[0] not in kept:
                files, args = self.lemmas([lemma])
                with self.files(files):
                    if self.trial(name, *args)[0] == SURVIVED:
                        kept[lemma[0]] = lemma
        return list(kept.values())

    def try_mutant(self, relative, mutant, lemmas=()):
        broken = mutant.apply((self.root / relative).read_text(encoding="utf-8"))
        with self.files({relative: broken}):
            status = self.trial(mutant.name)[0]
            if status != REFUSED or not mutant.whole:
                return status, ""
            # The proofs speak of the old body, so this refusal may say nothing about the new one.
            for texts, why in (((), "without the old body's proofs"), (lemmas, "with a lemma by induction")):
                files, args = self.lemmas(texts, mutant.name)
                if files:
                    with self.files(files):
                        if self.trial(mutant.name, *args)[0] == SURVIVED:
                            return SURVIVED, why
            return status, ""


def verdict(code, out):
    """A refusal by the prover speaks of goals or of a file of proofs/. Any other error is the code's own."""
    if not code:
        return SURVIVED if "passes its trial" in out else BROKEN
    return REFUSED if "has goals that" in out or re.search(r"--> \S*proofs/", out) else BROKEN


def test(found, crate, place, workspace, script, jobs, limit, tell):
    """Sets each mutant's status. Returns the functions that don't prove as they are, with the output."""
    pool, unproved = queue.Queue(), {}
    with tempfile.TemporaryDirectory(prefix="rattle-mutate-") as folder:
        for n in range(min(jobs, max(1, len(found)))):
            pool.put(Worker(script, Path(folder, str(n)), limit, crate, place))

        def borrow(job):
            worker = pool.get()
            try:
                return job(worker)
            finally:
                pool.put(worker)

        with ThreadPoolExecutor(jobs) as threads:
            names = dict.fromkeys(m.name for _, m in found)
            for name, (status, out) in zip(names, threads.map(lambda n: borrow(lambda w: w.trial(n)), names)):
                if status != SURVIVED:
                    unproved[name] = out.strip() or status
            ready = [(p, m) for p, m in found if m.name not in unproved]
            filled = [m for _, m in ready if m.whole and re.search(r"fill\(0\)|vec!\[0;", m.text)]
            lemmas = borrow(lambda w: w.provable(filled[0].name, proofs.candidates(crate))) if filled else []

            def one(job):
                path, mutant = job
                useful = lemmas if mutant in filled else []
                mutant.status, mutant.proof = borrow(
                    lambda w: w.try_mutant(Path(os.path.abspath(path)).relative_to(workspace), mutant, useful))
                tell(mutant)

            list(threads.map(one, ready))
    return unproved


def parse_args(argv):
    p = argparse.ArgumentParser(
        prog="rattle-mutate",
        description="Breaks each function that has an `ensures`, and lists the wrong bodies that still meet its contract.")
    p.add_argument("path", type=Path, help="a crate that proves, in a Bazel module that uses Rattle")
    p.add_argument("--target", help="its Bazel target, such as //demo:demo, if it isn't the crate's one rule")
    p.add_argument("--function", action="append", default=[], metavar="PREFIX", help="only functions whose path starts so, such as m::f")
    p.add_argument("--jobs", type=int, default=4, help="how many to try at once (default: 4)")
    p.add_argument("--timeout", type=float, default=300, metavar="SECONDS", help="for each mutant (default: 300)")
    p.add_argument("--bazel", default="bazel", help="the bazel to run")
    p.add_argument("--list", action="store_true", help="only list the mutants, which needs no Bazel")
    p.add_argument("--strict", action="store_true", help="exit with 1 if a mutant survived")
    p.add_argument("--json", action="store_true", help="print JSON")
    return p.parse_args(argv)


def main(argv=None):
    args = parse_args(argv)

    def fail(message):
        print(f"rattle-mutate: {message}", file=sys.stderr)
        return 2

    if not args.path.is_dir() or args.path.resolve() not in {r.resolve() for r in find_crates(args.path)}:
        return fail(f"{args.path} is not a crate (looked for src/main.rt and src/lib.rt)")
    crate = read_crate(args.path, args.path)
    if crate.errors:
        return fail("\n".join(["could not read the crate", *crate.errors]))
    found = mutants(crate, args.function)
    if not found:
        return fail("no function with an `ensures` to break")
    if args.list:
        for _, m in found:
            print(f"{m.function}  {m.file}:{m.line}  {m.what}")
        return 0

    try:
        workspace, target, place, script = locate(args.path, crate, args.target, args.bazel)
        tell = (lambda m: None) if args.json else (lambda m: print(".", end="", file=sys.stderr, flush=True))
        unproved = test(found, crate, place, workspace, script, max(1, args.jobs), args.timeout, tell)
    except (ToolError, OSError) as e:
        return fail(e)
    tried = [m for _, m in found if m.status]
    survived = [m for m in tried if m.status == SURVIVED]
    if args.json:
        print(json.dumps({
            "target": target,
            "mutants": [{k: getattr(m, k) for k in ("function", "file", "line", "what", "public", "status", "proof")} for m in tried],
            "unproved": unproved}, indent=2, ensure_ascii=False))
    else:
        show(tried, survived, unproved)
    if not tried:
        return 2
    return 1 if args.strict and survived else 0


def show(tried, survived, unproved):
    print(file=sys.stderr)
    functions = {}
    for m in tried:
        functions.setdefault(m.function, []).append(m)
    for public, title in (
        (True, "SURVIVED: the contract allows each of these bodies too"),
        (False, "SURVIVED IN INTERNAL FUNCTIONS, whose callers are proved from the same contracts"),
    ):
        if group := [m for m in survived if m.public == public]:
            print(title)
            for m in group:
                print(f"    {m.function}  {m.file}:{m.line}  {m.what}" + (f"  ({m.proof})" if m.proof else ""))
            print()
    print("FUNCTION: survived, refused, didn't compile, timed out")
    for name, group in functions.items():
        counts = [sum(m.status == s for m in group) for s in (SURVIVED, REFUSED, BROKEN, TIMEOUT)]
        print(f"    {name}: {', '.join(map(str, counts))}")
    for name, why in unproved.items():
        print(f"\nSKIPPED {name}, since it doesn't prove as it is:\n    " + "\n    ".join(why.splitlines()[:6]))
    print("\nA refused mutant doesn't show that the contract rules it out, since its proof may only be missing.")


if __name__ == "__main__":
    sys.exit(main())
