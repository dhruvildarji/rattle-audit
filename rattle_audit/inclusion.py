"""Asks Rattle whether a function's new contract still promises all that its old one did.

A caller is proved from the contract of what it calls, and never from its body. So a function with the old contract
that only calls the new function proves if the new contract covers the old one.
"""
import re
import tempfile
from pathlib import Path

from . import antt, mutate

COVERED, OPEN, UNCHECKED = "covered", "open", "unchecked"
PREFIX = "rattle_old_"
VALUE = re.compile(r"`known\.([^`\s]+)` = `([^`]*)`")


def rests_on(review, name):
    """The names that cite a definition, by way of others or not, and its own, which a contract may share."""
    seen, queue = {name}, [name]
    while queue:
        new = review.cited_by.get(queue.pop(), set()) - seen
        seen |= new
        queue += new
    return seen


class Meanings:
    """What each name of a version's crates stands for, as text."""

    def __init__(self, audits):
        self.definitions, self.items, self.imports = {}, {}, {}
        for crate, *_ in audits:
            for path, module in crate.modules.items():
                for d in module.decls.values():
                    self.definitions[(d.file, d.name)] = " ".join(d.code.split())
                self.imports[module.file] = {(i.path, *sorted(i.names.items())) for i in module.imports}
            for s in crate.sources:
                for name, text in s.aliases.items():
                    self.items.setdefault((s.file, "type", name), []).append(text)
                for i in s.items:
                    texts = [i.text, *(g.text for g in i.ghosts)]
                    self.items.setdefault((i.file, i.kind, i.name), []).append(" ".join(" ".join(texts).split()))
                self.imports[s.file] = s.uses | {(i.path, *sorted(i.names.items())) for t in s.imports for i in antt.parse_imports(t)}

    def of(self, entry):
        if entry.kind == "definition":
            return self.definitions.get((entry.file, entry.name.rsplit(".", 1)[-1]))
        return [t for (file, _, name), texts in sorted(self.items.items())
                if file == entry.file and name == entry.name.rsplit("::", 1)[-1] for t in texts]

    def named(self, name):
        """The types, traits and constants of a name. An impl's contracts are entries of their own."""
        return sorted(t for (_, kind, n), texts in self.items.items() if n == name and kind != "impl" for t in texts)


def moved(old, old_review, before, after):
    """The first thing that the old contract rests on and that isn't the same now, or None."""
    files = {old.file}
    for e in old_review.entries:
        if e.kind == "contract" or old.path not in rests_on(old_review, e.name):
            continue
        files.add(e.file)
        was = before.of(e)
        if not was or was != after.of(e):
            return f"{e.kind} `{e.name}`"
    # A type with no contract of its own isn't among the entries, but its fields matter.
    names, seen = set(old.words) | {old.owner}, set()
    while names - seen:
        name = min(names - seen)
        seen.add(name)
        files |= {file for file, kind, n in before.items if n == name and kind != "impl"}
        was = before.named(name)
        if was != after.named(name):
            return f"`{name}`"
        names |= {w for t in was for w in re.findall(r"\w+", t)}
    for file in sorted(files):
        if before.imports.get(file, set()) - after.imports.get(file, set()):
            return f"an import of {file}"
    for name in sorted(old_review.unresolved):
        if old.path in rests_on(old_review, name):
            return f"`{name}`, which this tool couldn't find,"
    return None


def wrapper(old, new, root_attrs, marks):
    """A function with the old contract that calls the new one, or why there is none. `marks` are the old function's."""
    if not old.source or not new.body:
        return None, "it has no body"
    if new.trait or new.in_trait:
        return None, "a trait's method can't have a twin"
    if any(f.of(w) for f in (old, new) for w in ("always", "canceled", "spec", "ghost")):
        return None, "it has more than `requires` and `ensures`"
    words = old.signature.split("fn ", 1)[0].split()
    if set(words) - {"pub", "unsafe", "const"} and not re.fullmatch(r"(pub(\s*\([^)]*\))?\s*)?(const\s+)?(unsafe\s+)?", " ".join(words) + " "):
        return None, f"it is `{' '.join(words)}`"
    names = [p.name for p in old.params]
    if not all(re.fullmatch(r"[A-Za-z_]\w*", n) for n in names) or "_" in names:
        return None, "its parameters are patterns"
    own = {a.split("(")[0] for a in old.attrs}
    attrs = []
    if marks["always returns"] == 2:
        attrs.append("total")
    else:
        if "total" in root_attrs:
            attrs.append("partial")
        if marks["never panics"] == 2:
            attrs.append("never_panics")
    if "unconfined" in own:
        attrs.append("unconfined")
    if names[:1] == ["self"]:
        call = f"self.{new.name}({', '.join(names[1:])})"
    else:
        call = f"{'Self::' if new.owner else ''}{new.name}({', '.join(names)})"
    kind = "".join(w + " " for w in ("const", "unsafe") if w in words)
    if "unsafe" in words:
        call = f"unsafe {{ {call} }}"
    head = re.sub(r"^fn\s+\w+", lambda _: f"{kind}fn {PREFIX}{old.name}", old.source)
    return "".join(f"#[{a}]\n" for a in attrs) + f"{head.rstrip()}\n{{\n    {call}\n}}", None


def examples(out, names):
    """The arguments for which the solver says that the old contract fails. They can be wrong, if it lacks a fact."""
    found = {}
    for path, value in VALUE.findall(out):
        at = path.split(".")
        if at[0] == "args" and len(at) > 1 and at[1] in names:
            found.setdefault(".".join(at[1:]), value)
    return ", ".join(f"{n} = {v}" for n, v in found.items())


def said(status, out):
    first = next((line.strip() for line in out.splitlines() if line.startswith("error")), status)
    return f"Rattle says: {first[:200]}"


def ask(worker, relative, old, new, text):
    """(status, detail) for one pair."""
    src = (worker.root / relative).read_text(encoding="utf-8")
    at = new.body[1] + 1
    with worker.files({relative: f"{src[:at]}\n\n{text}\n{src[at:]}"}):
        name = mutate.proof_name(new)
        name = name[: len(name) - len(new.name)] + PREFIX + old.name
        status, out = worker.trial(name)
    if status == mutate.SURVIVED:
        return COVERED, ""
    if status == mutate.REFUSED and f"{PREFIX}{old.name}` has goals" in out:
        return OPEN, examples(out, [p.name for p in old.params])
    return UNCHECKED, said(status, out)


def prove(changes, crate, folder, old_review, before, after, bazel, limit):
    """Sets `proved` and `detail` of each change. A change has `old`, `new` and `marks`."""
    todo = []
    for c in changes:
        c.proved = UNCHECKED
        if what := moved(c.old, old_review, before, after):
            c.detail = f"{what} changed too, so the old text may mean something else now"
            continue
        text, why = wrapper(c.old, c.new, {a.split("(")[0] for a in crate.attrs}, c.marks)
        if text is None:
            c.detail = why
        else:
            todo.append((c, text))
    if not todo:
        return
    try:
        workspace, _, place, script = mutate.locate(folder, crate, None, bazel)
        with tempfile.TemporaryDirectory(prefix="rattle-audit-") as d:
            worker = mutate.Worker(script, Path(d), limit, crate, place)
            for c, text in todo:
                inside = Path(c.new.file).relative_to(Path(crate.shown))
                status, out = worker.trial(mutate.proof_name(c.new))
                if status != mutate.SURVIVED:
                    c.detail = f"the new code doesn't prove as it is. {said(status, out)}"
                else:
                    c.proved, c.detail = ask(worker, place / inside, c.old, c.new, text)
                    if c.proved == OPEN and any("promises that it" in t or "condition that it" in t for v, t in c.reasons if v != "stronger"):
                        c.detail = ""  # no argument shows that a function may not end
    except (mutate.ToolError, OSError) as e:
        for c, _ in todo:
            if not c.detail and c.proved == UNCHECKED:
                c.detail = str(e).strip().splitlines()[0]
