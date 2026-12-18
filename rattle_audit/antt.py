"""Definitions and imports of AnTT files, read as text. Nothing here elaborates."""
import re
from dataclasses import dataclass, field

from .lex import blank_comments

WORDS = r"(?:(?:pub|abbrev|unfoldable|instance|opaque|private|sealed)\s+)*"
HEAD = re.compile(
    rf"(?P<indent>[ ]*){WORDS}"
    r"(?:(?P<kind>data|record|axiom|ruleset|pattern|syntax)\s+" + WORDS + r"(?P<a>[^\s:{}(]+)"
    r"|(?P<b>[^\s:{}()\[\],;]+)(?:\s*\{[^{}]*\})?\s*:(?=\s))"
)
STOP = re.compile(r"[ ]*(?:pub\s+)?(?:from|use|mod|mutual|infix[lr]?|unfolding)\b")
IMPORT = re.compile(r"^[ ]*(?P<pub>pub\s+)?(?P<how>from|use)\s+(?P<rest>\S[^\n]*(?:\n[ ]+[^\n]+)*)", re.M)
MOD = re.compile(r"^[ ]*(?P<pub>pub\s+)?mod\s+(?P<name>[^\s⦃({]+)(?P<rest>[^\n]*)", re.M)
HOLE = re.compile(r"(?<![^\s(\[,])\?(?!\?)[\w'-]*(?=[\s)\],;]|$)|\{!")
TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|[^\s(){}\[\],;⦃⦄"]+|[(){}\[\],;⦃⦄]')


@dataclass
class Decl:
    name: str
    kind: str
    file: str
    line: int
    text: str
    code: str  # the text with comments blanked
    constructors: set = field(default_factory=set)


@dataclass
class Import:
    path: str
    names: dict  # local name -> name there. {"*": "*"} for a glob
    public: bool
    module: bool  # `use` brings the module itself


@dataclass
class Module:
    path: str
    file: str
    decls: dict = field(default_factory=dict)
    imports: list = field(default_factory=list)
    children: dict = field(default_factory=dict)  # name -> is it `pub`
    holes: list = field(default_factory=list)  # line numbers


def parse_imports(text):
    """The imports of an AnTT file, or of the inside of a `ghost { .. }`."""
    out = []
    for m in IMPORT.finditer(blank_comments(text)):
        rest = " ".join(m["rest"].split())
        public = bool(m["pub"])
        if m["how"] == "from":
            parts = re.match(r"(\S+) use (.+)$", rest)
            if not parts:
                continue
            names = {}
            for piece in parts[2].split(","):
                words = piece.split()
                if len(words) == 3 and words[1] == "as":
                    names[words[2]] = words[0]
                elif len(words) == 1:
                    names[words[0]] = words[0]
            out.append(Import(parts[1], names, public, False))
        else:
            words = rest.split()
            local = words[2] if len(words) >= 3 and words[1] == "as" else words[0].split(".")[-1]
            out.append(Import(words[0], {local: ""}, public, True))
    return out


def parse(src, path, file):
    module = Module(path, file, imports=parse_imports(src))
    code = blank_comments(src)
    for m in MOD.finditer(code):
        # `mod NAME ⦃..⦄ where` names the file itself, and `mod _` is a section.
        if "where" not in m["rest"] and m["name"] != "_":
            module.children[m["name"]] = bool(m["pub"])
    levels = {0}
    starts, pos = [], 0
    in_section = False
    for text in code.split("\n"):
        indent = len(text) - len(text.lstrip(" "))
        if text.strip():
            if in_section:
                levels.add(indent)
                in_section = False
            if re.match(r"[ ]*(?:pub\s+)?mod\s+_|[ ]*mutual\b", text):
                in_section = True
            if indent in levels:
                if STOP.match(text):
                    # `unfolding f` stands between a signature and its clauses.
                    if not text.lstrip().startswith("unfolding"):
                        starts.append((pos, None))
                elif m := HEAD.match(code, pos):
                    starts.append((pos, m))
        pos += len(text) + 1
    for (pos, m), (end, _) in zip(starts, starts[1:] + [(len(src), None)]):
        if m is None:
            continue
        # Leave out the comment of the next definition.
        end = pos + len(code[pos:end].rstrip())
        kind, name = m["kind"] or "def", m["a"] or m["b"]
        decl = Decl(name, kind, file, src.count("\n", 0, pos) + 1, src[pos:end], code[pos:end])
        if kind == "data":
            heads = re.findall(r"^[ ]+([^\s:(){}][^:(){}\n]*?)(?:\s*\{[^}]*\})?\s*:\s", decl.code, re.M)
            decl.constructors = {name for head in heads for name in head.split()}
        module.decls.setdefault(name, decl)
    module.holes = [code.count("\n", 0, h.start()) + 1 for h in HOLE.finditer(code)]
    return module


def tokens(code):
    """Names, operators and brackets. A λ's dot is cut off, and `a.b` stays whole."""
    out = []
    for t in TOKEN.findall(code):
        if t[0] != '"' and len(t) > 1 and t.endswith(".") and not t.startswith("."):
            t = t[:-1]
        out.append(t)
    return out


OPEN, CLOSE = set("([{⦃"), set(")]}⦄")


def patterns(code):
    """The patterns of each `elim`'s arms and `let`s in AnTT text, as (kind, token list)."""
    toks, out = tokens(code), []
    for i, t in enumerate(toks):
        if t == "↦":
            depth, j = 0, i - 1
            while j >= 0:
                if toks[j] in CLOSE:
                    depth += 1
                elif toks[j] in OPEN:
                    if not depth:
                        break
                    depth -= 1
                elif toks[j] == "|" and not depth:
                    break
                j -= 1
            out.append(("arm", toks[j + 1 : i]))
        elif t == "let":
            depth, j = 0, i + 1
            while j < len(toks) and not (toks[j] in ("=", ":") and not depth):
                depth += (toks[j] in OPEN) - (toks[j] in CLOSE)
                j += 1
            out.append(("let", toks[i + 1 : j]))
    return out
