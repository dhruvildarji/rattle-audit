"""Signs that a contract says less than it seems to. Each is a hint, not a verdict."""
import re
from dataclasses import dataclass

from . import antt
from .lex import blank_comments

WARNING, NOTE = "warning", "note"

ABOUT = {
    "pattern-binds": (WARNING, "A name or literal in a pattern binds a new variable here, so it matches anything."),
    "main-promises-nothing": (WARNING, "`main` has no `ensures` or `always`, so a verdict on the program says at most that it is memory safe and keeps its marks, such as `#[total]`."),
    "result-free": (WARNING, "The function returns a value, but no `ensures` speaks of `result`."),
    "change-free": (WARNING, "The function can change what this `&mut` points to, but no `ensures` speaks of its `.new`."),
    "old-forgotten": (WARNING, "The `ensures` speaks of `.new` but never of `.old`, so it may not say what happens to the earlier contents."),
    "new-in-requires": (WARNING, "A precondition on `.new` can make the whole contract empty."),
    "trivial": (WARNING, "The clause holds of everything, or of nothing."),
    "io-without-always": (WARNING, "Outside `main`, `requires io` or `ensures io` with no `always io` allows any IO."),
    "dead-macro": (NOTE, "This macro writes contracts. Its calls aren't expanded here, so read it by hand."),
    "no-ensures": (NOTE, "Part of the public surface, returns or changes something, and promises nothing about it."),
    "may-not-return": (NOTE, "An `ensures` holds only if the function returns, and nothing says that this one does (no `#[total]`)."),
}


@dataclass
class Finding:
    check: str
    name: str
    file: str
    line: int
    detail: str = ""

    @property
    def severity(self):
        return ABOUT[self.check][0]


LITERAL = re.compile(r"(?:\d+[iu](?:\d+|size)|-\d+|b?'.+')$")
NO_VALUE = {"", "()", "!"}


def says_io(clause):
    return clause.name == "io"


def mentions(clauses, what):
    return any(re.search(what, blank_comments(c.text)) for c in clauses)


def check_patterns(text, names):
    """Names that a pattern binds though they look like they compare. `names` -> what each one is."""
    out = []
    for kind, pattern in antt.patterns(blank_comments(text)):
        words = [t for t in pattern if t not in antt.OPEN | antt.CLOSE | {",", ";"}]
        for n, t in enumerate(words):
            shown = " ".join(pattern)
            if t in names:
                out.append(f"`{t}` in the pattern `{shown}` is not the {names[t]} of that name")
            elif LITERAL.match(t):
                out.append(f"`{t}` in the pattern `{shown}` is not a number or character")
            elif "::" in t and (kind == "let" or n):
                out.append(f"`{t}` in the pattern `{shown}` may not be the variant")
            elif len(t) > 1 and re.search(r"\w", t) and re.search(r"[∷+×]", t):
                out.append(f"`{t}` in the pattern `{shown}` is one name, since it has no spaces")
    return out


def trivial(clause):
    text = " ".join(blank_comments(clause.text).split())
    same = re.fullmatch(r"(\S+) ≡ (\S+)", text)
    if clause.word == "ensures" and (text == "⊤" or (same and same[1] == same[2])):
        return "always true"
    if clause.word == "requires" and text == "⊥":
        return "never true, so nothing can call it and any body meets it"
    return ""


def check_function(f, crate, constants, surface):
    out = []

    def found(check, detail=""):
        out.append(Finding(check, f.path, f.file, f.line, detail))

    ensures = [c for c in f.of("ensures") if not c.star]
    raw = [c for c in f.clauses if c.star]
    returns = f.result not in NO_VALUE
    changed = [p for p in f.params if p.mut_ref]
    names = {**constants, **{p.name: "parameter" for p in f.params if re.fullmatch(r"\w+", p.name)}}
    for c in f.clauses:
        for detail in check_patterns(c.text, names):
            found("pattern-binds", detail)
        if why := trivial(c):
            found("trivial", f"`{c.word}{' ' + c.name if c.name else ''}` is {why}")
    for p in changed:
        new, old = rf"(?<![\w.]){re.escape(p.name)}\.new\b", rf"(?<![\w.]){re.escape(p.name)}\.old\b"
        if mentions([c for c in f.of("requires") if not c.star], new):
            found("new-in-requires", f"`{p.name}.new`")
        if not ensures:
            continue
        if mentions(ensures, rf"(?<![\w.]){re.escape(p.name)}(?![\w.'-])"):
            continue  # a spec that takes the whole reference sees both values
        if not mentions(ensures, new):
            if not raw and not f.result.startswith("&"):
                found("change-free", f"`{p.name}`")
        elif not mentions(ensures, old) and not mentions(ensures, rf"(?:^|×|\()\s*{re.escape(p.name)}\.new ≡|≡ {re.escape(p.name)}\.new\s*(?:$|×|\))"):
            # `x.new ≡ ..` says all of the new value, so it needn't cite the old one.
            found("old-forgotten", f"`{p.name}`")
    if ensures and returns and not raw and not mentions(ensures, r"(?<![\w.])result(?![\w])"):
        found("result-free", f"it returns `{f.result}`")
    is_main = f.name == "main" and not f.modules and not f.owner
    io = [c for c in f.of("requires") + f.of("ensures") if says_io(c)]
    if io and not f.of("always") and not is_main and not f.of("spec"):
        found("io-without-always")
    if is_main and crate.binary and not (f.of("ensures") or f.of("always")):
        found("main-promises-nothing")
    if surface and not is_main and not f.trait and not f.foreign:
        if not f.of("ensures") and not f.of("spec") and (returns or changed):
            found("no-ensures")
        marks = f.attrs + ([] if "partial" in f.attrs else crate.attrs)
        ends = f.of("total_if") or f.of("spec") or any(a in ("total", "total(derives)") for a in marks)
        if ensures and not ends:
            found("may-not-return")
    return out


def check(crate, review):
    constants = {i.name: "constant" for i in crate.items if i.kind in ("const", "static") and i.name != "_"}
    out = []
    for f in review.surface:
        out += check_function(f, crate, constants, True)
    for e in review.entries:
        if e.kind == "definition":
            for detail in check_patterns(e.of.code, constants):
                out.append(Finding("pattern-binds", e.name, e.file, e.line, detail))
        elif getattr(e.of, "ghosts", None):
            for g in e.of.ghosts:
                for detail in check_patterns(g.text, constants):
                    out.append(Finding("pattern-binds", e.name, e.file, e.line, detail))
    for s in crate.sources:
        out += [Finding("dead-macro", name + "!", s.file, line) for name, line in s.macros]
    return out


PLAIN_RULES = {
    "rattle_library", "rattle_binary", "rattle_test", "rattle_logic", "filegroup", "genrule", "alias", "exports_files",
    "sh_test", "sh_binary", "test_suite", "package_group", "config_setting",
}


def trusted(crate):
    """What a build takes without a proof, as (what, where, detail)."""
    out = []
    build = next((n for n in ("BUILD.bazel", "BUILD") if (crate.root / n).is_file()), "")
    place = build if crate.shown == "." else f"{crate.shown}/{build}"
    if not crate.rules:
        out.append(("unknown build", crate.shown, "no rule was found, so whether proofs are checked, and with which axioms, can't be told"))
    for r in crate.rules:
        # A macro of the project's own can set these attributes where this tool doesn't look.
        if r.kind not in PLAIN_RULES and not r.flags:
            out.append((f"{r.kind}(..)", f"{place}:{r.line}", f"rule `{r.name}`: a macro that isn't read here, and may skip proofs or allow axioms"))
        for flag, value in r.flags.items():
            meaning = {
                "proved": "no proof is checked" if value == "False" else "whether proofs are checked depends on this",
                "unproved": "modules with no proof",
                "unproved_tests": "tests with no proof",
                "axioms": "axioms that proofs may use",
            }[flag]
            out.append((f"{flag} = {' '.join(value.split())}", f"{place}:{r.line}", f"rule `{r.name}`: {meaning}"))
    for f in crate.functions:
        if not f.foreign or f.test:
            continue
        if f.foreign == "Rattle":
            detail = "defined by another crate, which has to prove it"
        elif f.of("ensures") or f.of("requires") or f.clauses:
            detail = f'extern "{f.foreign}": its contract is an axiom'
        elif f.safe:
            detail = f'extern "{f.foreign}" and `safe` with no contract: assumed safe at any arguments'
        else:
            detail = f'extern "{f.foreign}" with no contract'
        out.append((f.name, f"{f.file}:{f.line}", detail))
    for m in crate.modules.values():
        for d in m.decls.values():
            if d.kind == "axiom":
                out.append((d.name, f"{d.file}:{d.line}", "an axiom"))
        for line in m.holes:
            out.append(("hole", f"{m.file}:{line}", "an unfinished proof or definition, which a build refuses"))
    return out
