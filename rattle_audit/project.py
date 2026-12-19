"""Crates on disk, and which of their text a verdict's meaning rests on."""
import ast
import re
from dataclasses import dataclass, field
from pathlib import Path

from . import antt, source
from .lex import LexError

FLAGS = ("proved", "unproved", "unproved_tests", "axioms")
SKIP = {".git", "target", "node_modules", "build"}


@dataclass
class Rule:
    kind: str
    name: str
    line: int
    flags: dict  # the attributes in FLAGS that lower what is proved, as text


@dataclass
class Crate:
    name: str
    root: Path
    shown: str
    binary: bool
    rules: list
    sources: list = field(default_factory=list)
    modules: dict = field(default_factory=dict)  # AnTT module path -> antt.Module
    errors: list = field(default_factory=list)

    @property
    def functions(self):
        return [f for s in self.sources for f in s.functions]

    @property
    def items(self):
        return [i for s in self.sources for i in s.items]

    @property
    def attrs(self):
        """The inner attributes of the crate's root, which set its defaults."""
        roots = ("src/main.rt", "src/lib.rt", "src/main.rs", "src/lib.rs")
        return [a for s in self.sources if s.file.endswith(roots) for a in s.attrs]


def build_rules(folder):
    for name in ("BUILD.bazel", "BUILD"):
        path = folder / name
        if path.is_file():
            break
    else:
        return []
    text = path.read_text(errors="replace")
    try:
        tree = ast.parse(text)  # Starlark's calls are Python's
    except SyntaxError:
        return []
    rules = []
    for node in ast.walk(tree):
        if not (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)):
            continue
        given = {k.arg: k.value for k in node.keywords if k.arg}
        name = given.get("name")
        if not (isinstance(name, ast.Constant) and isinstance(name.value, str)):
            continue
        flags = {}
        for flag in FLAGS:
            value = given.get(flag)
            harmless = isinstance(value, ast.Constant) and value.value is True
            empty = isinstance(value, ast.List) and not value.elts
            if value is not None and not harmless and not empty:
                flags[flag] = ast.unparse(value)
        rules.append(Rule(node.func.id, name.value, node.lineno, flags))
    return rules


def find_crates(root):
    """Each folder at or below root that has a crate's root file."""
    found = []
    for folder in sorted([root, *(p for p in root.rglob("*") if p.is_dir())]):
        parts = folder.relative_to(root).parts
        if SKIP & set(parts) or any(p.startswith("bazel-") and root.joinpath(*parts[: n + 1]).is_symlink() for n, p in enumerate(parts)):
            continue  # `bazel-NAME` links to a build's copy of everything
        if any((folder / "src" / f).is_file() for f in ("lib.rt", "main.rt", "lib.rs", "main.rs")):
            found.append(folder)
    return found


def read_crate(folder, base, shown_under=""):
    rules = build_rules(folder)
    main = next((r for r in rules if r.kind in ("rattle_library", "rattle_binary")), None)
    main = main or next((r for r in rules if "logic" not in r.kind and r.kind != "filegroup"), None)
    name = (main.name.split(".")[0] if main else folder.resolve().name).replace("-", "_")
    shown = shown_under + str(folder.relative_to(base))
    binary = any((folder / "src" / f).is_file() for f in ("main.rt", "main.rs"))
    crate = Crate(name, folder, shown, binary, rules)

    def label(path):
        return shown_under + str(path.relative_to(base))

    def read(path, parse):
        try:
            return parse(path.read_text())
        except (LexError, ValueError, OSError) as e:  # a UnicodeDecodeError is a ValueError
            crate.errors.append(f"{label(path)}: {e}")

    for top in ("src", "specs", "lemmas", "proofs"):
        for path in sorted([folder / top, *(folder / top).rglob("*")]):
            if path.is_symlink() and path.is_dir():
                crate.errors.append(f"{label(path)}: a link to a folder, which this tool doesn't follow")
    src = folder / "src"
    for path in sorted([*src.rglob("*.rt"), *src.rglob("*.rs")]):
        parts = path.relative_to(src).with_suffix("").parts
        if parts[-1] in ("lib", "main") and len(parts) == 1 or parts[-1] == "mod":
            parts = parts[:-1]
        got = read(path, lambda t: source.parse(t, label(path), parts, path.suffix == ".rt"))
        if got:
            crate.sources.append(got)
    for top in ("specs", "lemmas", "proofs"):
        for path in sorted((folder / top).rglob("*.antt")):
            parts = path.relative_to(folder / top).with_suffix("").parts
            if parts == ("Lib",):
                parts = ()
            prefix = {"specs": ("specs",), "lemmas": ("specs", "Lemmas"), "proofs": ("crate", "proofs")}[top]
            module = ".".join(("Rattle", name, *prefix, *parts))
            got = read(path, lambda t: antt.parse(t, module, label(path)))
            if got:
                crate.modules[module] = got
    return crate


@dataclass
class Entry:
    """One thing to read."""
    kind: str  # contract, definition, type, constant, trait, impl
    name: str
    file: str
    line: int
    text: str
    used_by: str
    of: object = None


class Review:
    """What the public contracts of a crate mean: they, and all that they cite."""

    def __init__(self, crate, crates, everything=False):
        self.crate, self.crates = crate, crates
        self.entries, self.seen = [], set()
        self.libraries = {}  # names that other libraries define -> who cites them first
        self.cited_by = {}  # each name -> the names that cite it
        self.unresolved = {}  # names that couldn't be found -> who cites them first
        self.everything = everything
        self.why = ""
        self.surface = self.find_surface()
        self.close()

    # Which functions are the crate's promises

    def module_open(self, modules, mods, exported, globbed):
        return all(
            mods.get(modules[: n + 1], True) or modules[n] in exported or modules[n] in globbed
            for n in range(len(modules))
        )

    def find_surface(self):
        crate = self.crate
        live = [f for f in crate.functions if not f.test]
        self.live = live
        mains = [f for f in live if crate.binary and f.name == "main" and not f.modules and not f.owner]
        if self.everything:
            return live
        if crate.binary:
            if any(f.of("ensures") or f.of("always") for f in mains):
                self.why = "a verdict on a program is about `main`"
                return mains
            self.why = "`main` promises nothing, so each function's contract may matter"
            return mains + [f for f in live if f.clauses and f not in mains]
        self.why = "a library promises what its public items say"
        mods, exported, globbed = {}, set(), set()
        for s in crate.sources:
            mods.update(s.mods)
            exported |= s.exported
            globbed |= s.globbed
        skip = {path for path, public in mods.items() if public is None}

        def visible(it, name):
            if any(it.modules[: n + 1] in skip for n in range(len(it.modules))):
                return False
            return it.public and (name in exported or self.module_open(it.modules, mods, exported, globbed))

        types = {i.name for i in crate.items if i.kind in ("struct", "enum", "trait") and not i.test and visible(i, i.name)}
        # A public function can also hand out a type of a private module.
        while True:
            surface = [
                f for f in live
                if not f.foreign and (f.owner in types and (f.public or f.trait or f.in_trait) if f.owner else visible(f, f.name))
            ]
            named = set().union(*(f.words for f in surface)) if surface else set()
            more = {i.name for i in crate.items if i.kind in ("struct", "enum", "trait") and i.public and not i.test and i.name in named}
            if more <= types:
                return surface
            types |= more

    # What they cite

    def close(self):
        self.queue = []
        for f in self.surface:
            scope = self.file_scope(f.file)
            if f.clauses or f.foreign:
                self.add(Entry("contract", f.path, f.file, f.line, contract_text(f), "", f))
            for c in f.clauses:
                self.cite(c.text, scope, f.path)
            for word in sorted(f.words):
                self.cite_item(word, f.path)
        while self.queue:
            self.queue.pop(0)()

    def add(self, entry):
        if entry.used_by:
            self.cited_by.setdefault(entry.name, set()).add(entry.used_by)
        key = (entry.file, entry.line, entry.name)
        if key in self.seen:
            return False
        self.seen.add(key)
        self.entries.append(entry)
        return True

    def affected(self, name):
        """The contracts that rest on a definition, by way of others or not."""
        seen, queue = set(), [name]  # a function may share the definition's name
        while queue:
            new = self.cited_by.get(queue.pop(), set()) - seen
            seen |= new
            queue += new
        return sorted({f.path for f in self.surface if f.path in seen})

    def file_scope(self, file):
        imports = next(([antt.parse_imports(t) for t in s.imports] for s in self.crate.sources if s.file == file), [])
        base = f"Rattle.{self.crate.name}"
        return Scope([i for group in imports for i in group], {}, {"specs": f"{base}.specs", "types": f"{base}.types"}, self.crate)

    def module_scope(self, module, crate):
        children = {name: f"{module.path}.{name}" for name in module.children}
        return Scope(module.imports, module.decls, children, crate)

    def cite(self, text, scope, who):
        for token in dict.fromkeys(antt.tokens(antt.blank_comments(text))):
            if token[0] != '"':
                self.resolve(token.strip("."), scope, who)

    def resolve(self, token, scope, who):
        parts = token.replace("«", "").replace("»", "").split(".")
        first = parts[0]
        operator = not re.match(r"[\w]", first)
        local = scope.local(first, operator)
        if local is None:
            return
        how, where = local
        if how == "decl":
            self.add_decl(where, scope.crate, None, who)
        else:
            path = ".".join([where, *parts[1:]])
            if not self.follow(path, who):
                self.unresolved.setdefault(path, who)

    def follow(self, path, who, seen=()):
        """Adds what a whole path names, through re-exports."""
        if path in seen:
            return True
        seen = (*seen, path)
        parts = path.split(".")
        if parts[0] != "Rattle" or len(parts) < 3:
            return self.outside(path, who)
        crate = self.crate if parts[1] == self.crate.name else self.crates.get(parts[1])
        if crate is None:
            return self.outside(path, who)
        if parts[2] == "types":
            return all([self.cite_type(name, who, crate) for name in parts[3:4]])
        for cut in range(len(parts), 2, -1):
            module = crate.modules.get(".".join(parts[:cut]))
            if module is None:
                continue
            rest = parts[cut:]
            if not rest:
                return True
            name, operator = rest[0], not re.match(r"\w", rest[0])
            scope = self.module_scope(module, crate)
            decl = scope.find_decl(name, operator)
            if decl:
                self.add_decl(decl, crate, module, who)
                return True
            for i in module.imports:
                target = i.names.get(name)
                if target is not None:
                    return self.follow(".".join(filter(None, [i.path, target, *rest[1:]])), who, seen)
            for i in module.imports:
                if "*" in i.names and self.follow(".".join([i.path, *rest]), who, seen):
                    return True
            return False
        return False if crate is self.crate else self.outside(path, who)

    def outside(self, path, who):
        if not path.startswith(("RattleGenerated.Prelude", "Prim.", "native.", "std.")) and path.count("."):
            self.libraries.setdefault(path, who)
        return True

    def add_decl(self, decl, crate, module, who):
        entry = Entry("definition", decl.name, decl.file, decl.line, decl.text, who, decl)
        if self.add(entry):
            module = module or next(m for m in crate.modules.values() if m.file == decl.file)
            self.queue.append(lambda: self.cite(decl.code, self.module_scope(module, crate), decl.name))

    def cite_type(self, name, who, crate):
        """`types.NAME`, where a module's name, an impl's or a part's is joined on by dashes."""
        known = {n for i in crate.items for n in (i.name, *i.names)}
        pieces = name.split("-")
        for piece in pieces:
            self.cite_item(piece, who, crate)
        return bool(known & set(pieces))

    def cite_item(self, name, who, crate=None):
        crate = crate or self.crate
        for it in crate.items:
            if it.test or not (it.name == name or name in it.names):
                continue
            # A plain type says nothing in a contract but its fields, which the signature's reader knows.
            if it.kind in ("struct", "enum", "trait", "impl") and not it.ghosts:
                continue
            kind = {"const": "constant", "static": "constant"}.get(it.kind, it.kind)
            text = it.text if not it.ghosts else ghost_text(it)
            if self.add(Entry(kind, it.path, it.file, it.line, text, who, it)):
                for g in it.ghosts:
                    self.queue.append(lambda g=g, it=it: self.cite_in(g.text, it, crate))

    def cite_in(self, text, item, crate):
        imports = [i for s in crate.sources if s.file == item.file for t in s.imports for i in antt.parse_imports(t)]
        base = f"Rattle.{crate.name}"
        scope = Scope(imports, {}, {"specs": f"{base}.specs", "types": f"{base}.types"}, crate)
        self.cite(text, scope, item.path)


class Scope:
    def __init__(self, imports, decls, paths, crate):
        self.imports, self.decls, self.paths, self.crate = imports, decls, paths, crate

    def find_decl(self, name, operator):
        if name in self.decls:
            return self.decls[name]
        if operator:
            for d in self.decls.values():
                if "◌" in d.name and name in d.name.split("◌"):
                    return d
        return next((d for d in self.decls.values() if name in d.constructors), None)

    def local(self, name, operator):
        decl = self.find_decl(name, operator)
        if decl:
            return "decl", decl
        for i in self.imports:
            for local, target in i.names.items():
                if local == name or (operator and "◌" in local and name in local.split("◌")):
                    return "path", ".".join(filter(None, [i.path, target]))
        if name in self.paths:
            return "path", self.paths[name]
        return None


def clause_text(c):
    head = c.word + ("*" if c.star else "") + (f" {c.name}" if c.name else "")
    if c.word == "ghost":
        head = f"ghost {c.name}" + (" =" if c.part == "value" else ":")
    return f"{head} {{ {' '.join(c.text.split())} }}"


def contract_text(f):
    return "\n".join([f.signature, *("    " + clause_text(c) for c in f.clauses)])


def ghost_text(it):
    head = it.text.split("{")[0].strip() if it.kind in ("struct", "enum") else it.text
    return "\n".join([head, *("    " + clause_text(g) for g in it.ghosts)])
