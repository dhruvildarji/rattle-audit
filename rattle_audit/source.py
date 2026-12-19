"""Items of a `.rt` or `.rs` file: functions with their contracts, types, constants."""
import re
from dataclasses import dataclass, field

from .lex import Tok, lex

PAIRS = {"(": ")", "[": "]", "{": "}"}
ITEM_STARTS = {None, ";", "}", "{", "]", "unsafe", "default", ")", "pub"}


@dataclass
class Param:
    name: str
    type: str
    mut_ref: bool


@dataclass
class Function:
    name: str
    path: str
    file: str
    line: int
    signature: str
    params: list
    result: str
    clauses: list
    attrs: list
    public: bool
    modules: tuple
    owner: str = ""  # the type of an impl, or the trait
    trait: str = ""  # the trait, in an impl of one
    in_trait: bool = False
    foreign: str = ""  # the ABI, if an `extern` block declares it
    safe: bool = False
    test: bool = False
    words: set = field(default_factory=set)
    header: str = ""  # an impl's header as proofs name it: `Clone-for-Vec-T`
    body: tuple = ()  # the positions of its braces, if it has a body
    source: str = ""  # its header from `fn` on, with its clauses, as written

    def of(self, word):
        return [c for c in self.clauses if c.word == word]


@dataclass
class Item:
    """A type, trait, constant or impl that has a meaning in contracts."""
    kind: str
    name: str
    path: str
    file: str
    line: int
    text: str
    public: bool
    modules: tuple
    ghosts: list = field(default_factory=list)
    names: set = field(default_factory=set)  # an enum's variants
    test: bool = False


@dataclass
class Source:
    file: str
    functions: list = field(default_factory=list)
    items: list = field(default_factory=list)
    imports: list = field(default_factory=list)  # AnTT text of `ghost { .. };`
    attrs: list = field(default_factory=list)  # inner attributes of the file
    mods: dict = field(default_factory=dict)  # module path -> is it `pub`
    exported: set = field(default_factory=set)  # names that a `pub use` gives
    globbed: set = field(default_factory=set)  # modules that a `pub use m::*` gives
    uses: set = field(default_factory=set)  # its `use` lines
    aliases: dict = field(default_factory=dict)  # `type NAME = ..;` outside impls -> its text
    macros: list = field(default_factory=list)  # (name, line) of macros that write contracts


def squeeze(text):
    return re.sub(r"\s+", " ", text).strip()


def line_of(src, pos):
    return src.count("\n", 0, pos) + 1


class Parser:
    def __init__(self, src, file, modules=(), contracts=True):
        self.src, self.file = src, file
        self.toks = lex(src, contracts)
        self.out = Source(file)
        self.modules = modules
        self.close = self.pair()

    def pair(self):
        close, stack = {}, []
        for i, t in enumerate(self.toks):
            if t.kind != "punct":
                continue
            if t.text in PAIRS:
                stack.append(i)
            elif t.text in PAIRS.values():
                # Macros' rules may hold unpaired text only inside a string, so a mismatch is our limit.
                if not stack or PAIRS[self.toks[stack[-1]].text] != t.text:
                    raise ValueError(f"line {line_of(self.src, t.pos)}: unpaired `{t.text}`")
                close[stack.pop()] = i
        if stack:
            raise ValueError(f"line {line_of(self.src, self.toks[stack[-1]].pos)}: unclosed bracket")
        return close

    def is_at(self, i, text):
        return 0 <= i < len(self.toks) and self.toks[i].kind in ("id", "punct") and self.toks[i].text == text

    def text(self, a, b):
        return squeeze(self.src[self.toks[a].pos : self.toks[b - 1].end]) if a < b else ""

    def parse(self):
        self.walk(0, len(self.toks), self.modules, {}, False)
        return self.out

    def header_end(self, i, end):
        """From i, the index of the first `{` or `;` outside brackets and generics."""
        angle = 0
        while i < end:
            t = self.toks[i]
            if t.kind == "punct":
                if t.text == "<":
                    angle += 1
                elif t.text == ">":
                    angle = max(0, angle - 1)
                elif t.text == ";" or (t.text == "{" and not angle):
                    return i
                elif t.text in PAIRS:
                    i = self.close[i]
            i += 1
        return end

    def walk(self, i, end, modules, scope, test):
        toks, start, attrs = self.toks, i, []
        while i < end:
            t = toks[i]
            before = toks[i - 1].text if i else None
            if t.kind == "punct" and t.text == "#" and (self.is_at(i + 1, "[") or self.is_at(i + 2, "[")):
                inner = self.is_at(i + 1, "!")
                a = i + 1 + inner
                text = self.text(a + 1, self.close[a]).replace(" ", "")
                (self.out.attrs if inner and not scope and modules == self.modules else attrs).append(text)
                i = start = self.close[a] + 1
                continue
            if t.kind == "clause":
                if t.word == "ghost" and t.part == "import":
                    self.out.imports.append(t.text)
                i += 1
                continue
            if t.kind != "id":
                if t.text in (";", "{", "}"):
                    start, attrs = i + 1, []
                i += 1
                continue

            prefix = [p.text for p in toks[start:i]]
            public = "pub" in prefix and prefix[prefix.index("pub") + 1 : prefix.index("pub") + 2] != ["("]
            named = i + 1 < end and toks[i + 1].kind == "id"
            is_test = test or any(a == "test" or a.startswith("cfg(test") for a in attrs)
            after = None

            if t.text == "fn" and named:
                after = self.function(i, end, start, attrs, public, modules, scope, is_test)
            elif t.text == "mod" and named and before in ITEM_STARTS:
                path = modules + (toks[i + 1].text,)
                self.out.mods[path] = public
                if self.is_at(i + 2, "{"):
                    self.walk(i + 3, self.close[i + 2], path, scope, is_test)
                    after = self.close[i + 2] + 1
                else:
                    if is_test:
                        self.out.mods[path] = None
                    after = i + 3
            elif t.text in ("struct", "enum", "trait") and named and before in ITEM_STARTS:
                after = self.type(i, end, start, public, modules, scope, is_test)
            elif t.text in ("const", "static") and before in ITEM_STARTS:
                name = i + 1 + self.is_at(i + 1, "mut")
                if name < end and self.is_at(name + 1, ":"):
                    stop = self.semicolon(name, end)
                    self.item(t.text, toks[name].text, i, stop, public, modules, scope, is_test)
                    after = stop + 1
            elif t.text == "impl" and before in ITEM_STARTS:
                after = self.impl(i, end, modules, is_test)
            elif t.text == "extern" and (self.is_at(i + 1, "{") or (i + 2 < end and toks[i + 1].kind == "str" and self.is_at(i + 2, "{"))):
                brace = i + 1 + (toks[i + 1].kind == "str")
                abi = toks[i + 1].text.strip('"') if brace == i + 2 else "C"
                self.walk(brace + 1, self.close[brace], modules, {"foreign": abi}, is_test)
                after = self.close[brace] + 1
            elif t.text == "macro_rules" and self.is_at(i + 1, "!"):
                brace = next(j for j in range(i + 2, end) if j in self.close)
                body = toks[brace : self.close[brace]]
                if any(b.kind == "clause" and b.word in ("requires", "ensures") for b in body) and not is_test:
                    self.out.macros.append((toks[i + 2].text, line_of(self.src, t.pos)))
                after = self.close[brace] + 1
            elif t.text == "type" and named and before in ITEM_STARTS and not scope:
                after = self.semicolon(i, end) + 1
                self.out.aliases[toks[i + 1].text] = self.text(i, after - 1)
            elif t.text == "use" and before in ITEM_STARTS:
                stop = self.semicolon(i, end)
                self.out.uses.add(self.text(i, stop))
                if public:
                    self.reexport(i + 1, stop)
                after = stop + 1

            if after is None:
                i += 1
            else:
                i = start = after
                attrs = []

    def semicolon(self, i, end):
        while i < end and not self.is_at(i, ";"):
            i = self.close.get(i, i) + 1
        return min(i, end)

    def reexport(self, i, end):
        for j in range(i, end):
            if self.toks[j].kind != "id":
                continue
            following = self.toks[j + 1].text if j + 1 < end else ";"
            if following in (";", ",", "}", "as"):
                self.out.exported.add(self.toks[j].text)
            elif following == "::" and self.is_at(j + 2, "*"):
                self.out.globbed.add(self.toks[j].text)

    def item(self, kind, name, i, stop, public, modules, scope, test, ghosts=(), names=(), text=None):
        owner = scope.get("owner", "")
        self.out.items.append(Item(
            kind, name, "::".join((*modules, *([owner] if owner else []), name)), self.file,
            line_of(self.src, self.toks[i].pos), text or self.text(i, stop), public, modules,
            list(ghosts), set(names), test))

    def type(self, i, end, start, public, modules, scope, test):
        stop = self.header_end(i, end)
        name = self.toks[i + 1].text
        if not self.is_at(stop, "{"):
            self.item(self.toks[i].text, name, i, stop, public, modules, scope, test)
            return stop + 1
        close, depth = self.close[stop], 0
        ghosts, names, j = [], [], stop + 1
        while j < close:
            t = self.toks[j]
            if t.kind == "clause" and t.word == "ghost":
                ghosts.append(t)
            elif self.toks[i].text == "enum" and t.kind == "id" and (
                self.toks[j - 1].text in ("{", ",", "]")
            ):
                names.append(t.text)
            j = self.close.get(j, j) + 1
        is_trait = self.toks[i].text == "trait"
        # A trait's body holds contracts of its own, so print only its header.
        text = self.text(i, stop) if is_trait else None
        self.item(self.toks[i].text, name, i, close + 1, public, modules, scope, test, ghosts, names, text)
        if is_trait:
            self.walk(stop + 1, close, modules, {"owner": name, "in_trait": True, "public": public}, test)
        return close + 1

    def impl(self, i, end, modules, test):
        stop = self.header_end(i, end)
        if not self.is_at(stop, "{"):
            return stop + 1
        first = i + 1
        if self.is_at(first, "<"):
            depth = 0
            while first < stop:
                depth += self.is_at(first, "<") - self.is_at(first, ">")
                first += 1
                if not depth:
                    break
        split, angle, where = None, 0, stop
        for j in range(first, stop):
            angle += self.is_at(j, "<") - self.is_at(j, ">")
            if angle <= 0 and self.is_at(j, "for") and not self.is_at(j + 1, "<"):
                split = j
            if angle <= 0 and self.is_at(j, "where"):
                where = j
                break
        trait = self.last_name(first, split) if split else ""
        owner = self.last_name(split + 1 if split else first, where)
        header = "-".join(t.text.lstrip("'") for t in self.toks[first:where]
                          if t.kind in ("id", "life", "num") and t.text not in ("_", "'_"))
        close = self.close[stop]
        ghosts, j = [], stop + 1
        while j < close:
            if self.toks[j].kind == "clause" and self.toks[j].word == "ghost":
                ghosts.append(self.toks[j])
            j = self.close.get(j, j) + 1
        if ghosts:
            self.item("impl", owner, i, stop, True, modules, {}, test, ghosts)
        self.walk(stop + 1, close, modules, {"owner": owner, "trait": trait, "header": header}, test)
        return close + 1

    def last_name(self, a, b):
        """The last name of a path, before its arguments: `Vec` in `alloc::Vec<T>`."""
        found = ""
        for j in range(a, b):
            t = self.toks[j]
            if t.kind == "id" and t.text not in ("mut", "dyn", "pin", "const", "r"):
                found = t.text
                if not self.is_at(j + 1, "::"):
                    break
        return found or self.text(a, b)

    def function(self, i, end, start, attrs, public, modules, scope, test):
        toks, name = self.toks, self.toks[i + 1].text
        stop = self.header_end(i + 2, end)
        opening, angle = i + 2, 0
        while opening < stop:
            angle += self.is_at(opening, "<") - self.is_at(opening, ">")
            if self.is_at(opening, "(") and not angle:
                break
            opening += 1
        clauses = [t for t in toks[i:stop] if t.kind == "clause"]
        sig_end = next((j for j in range(i, stop) if toks[j].kind == "clause"), stop)
        params, result = [], ""
        if opening < stop:
            params = self.params(opening + 1, self.close[opening])
            arrow = self.close[opening] + 1
            if self.is_at(arrow, "->"):
                where = next((j for j in range(arrow, sig_end) if self.is_at(j, "where")), sig_end)
                result = self.text(arrow + 1, where)
        owner = scope.get("owner", "")
        prefix = {p.text for p in toks[start:i]}
        function = Function(
            name, "::".join((*modules, *([owner] if owner else []), name)), self.file,
            line_of(self.src, toks[i].pos), self.text(start, sig_end), params, result, clauses, list(attrs),
            scope.get("public", public), modules, owner, scope.get("trait", ""),
            scope.get("in_trait", False), scope.get("foreign", ""), "safe" in prefix, test,
            {t.text for t in toks[i + 2 : sig_end] if t.kind == "id"},
            scope.get("header", ""), (toks[stop].pos, toks[self.close[stop]].pos) if self.is_at(stop, "{") else (),
            self.src[toks[i].pos : toks[stop].pos] if stop < len(toks) else "")
        self.out.functions.append(function)
        if self.is_at(stop, "{"):
            # Items inside a body are private to it.
            self.walk(stop + 1, self.close[stop], (*modules, name), {}, test)
            return self.close[stop] + 1
        return stop + 1

    def params(self, i, end):
        out, a, angle = [], i, 0
        j = i
        while j <= end:
            if j == end or (self.is_at(j, ",") and angle <= 0):
                if a < j:
                    out.append(self.param(a, j))
                a = j + 1
            elif self.toks[j].kind == "punct":
                angle += (self.toks[j].text == "<") - (self.toks[j].text == ">")
                j = self.close.get(j, j)
            j += 1
        return out

    def param(self, a, b):
        colon = next((j for j in range(a, b) if self.is_at(j, ":")), None)
        at = a if colon is None else colon + 1
        mut_ref = False
        if self.is_at(at, "&"):
            k = at + 1
            while k < b and (self.toks[k].kind == "life" or self.is_at(k, "pin")):
                k += 1
            mut_ref = self.is_at(k, "mut")
        last = b if colon is None else colon
        names = [t.text for t in self.toks[a:last] if t.kind == "id" and t.text not in ("mut", "ref", "pin")]
        return Param(names[0] if len(names) == 1 else self.text(a, last), self.text(at, b), mut_ref)


def parse(src, file, modules=(), contracts=True):
    return Parser(src, file, modules, contracts).parse()
