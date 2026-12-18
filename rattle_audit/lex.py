"""Tokens of `.rt` files. The AnTT text of a contract clause becomes one token."""
import re
from dataclasses import dataclass


@dataclass
class Tok:
    kind: str  # id, life, num, str, punct, clause
    text: str  # for a clause, the AnTT between its braces
    pos: int
    end: int
    word: str = ""  # for a clause: requires, ensures, ghost, ...
    name: str = ""  # for a clause: its name, `io`, or a ghost's name
    star: bool = False
    part: str = ""  # for a ghost: "type", "value", or "import"


class LexError(Exception):
    def __init__(self, message, pos):
        super().__init__(message)
        self.pos = pos


IDENT = re.compile(r"(?:r#)?[^\W\d]\w*")
NUM = re.compile(r"\d[\w]*(?:\.\d[\w]*)?(?:(?<=[eE])[+-]\d+)?")
RAW = re.compile(r'(?:b|c)?r(#*)"')
QUOTE = re.compile(r'(?:b|c)?"')
CHAR = re.compile(r"b?'(?:\\(?:u\{[^}]*\}|x[0-9a-fA-F]{2}|.)|[^\\'])'", re.S)
LIFE = re.compile(r"'(?:r#)?[^\W\d]\w*")
NAME = r"[^\s{}():;=,*]+"
CLAUSE = re.compile(
    rf"(?P<w>requires|ensures)(?P<star>\*)?(?:\s+(?P<n>{NAME}))?\s*\{{"
    rf"|(?P<w2>always)\s+(?P<n2>{NAME})\s*\{{"
    rf"|(?P<w3>total_if|panics_only_if|canceled|spec|prove!)\s*\{{"
    rf"|(?P<w4>ghost)(?:\s+(?P<n4>{NAME})\s*(?P<op>[:=]))?\s*\{{"
)
GHOST_VALUE = re.compile(r"=\s*\{")
NAME_CHAR = re.compile(r"[\w'\-]")


def comment_end(src, i):
    """The end of a nested block comment whose `/*` or `{-` is at i."""
    opening, closing = ("/*", "*/") if src[i] == "/" else ("{-", "-}")
    depth, j = 1, i + 2
    while depth:
        if j >= len(src):
            raise LexError("unclosed comment", i)
        pair = src[j : j + 2]
        if pair == opening:
            depth, j = depth + 1, j + 2
        elif pair == closing:
            depth, j = depth - 1, j + 2
        else:
            j += 1
    return j


def string_end(src, i):
    """The end of a string whose opening quote is at i."""
    j = i + 1
    while j < len(src) and src[j] != '"':
        j += 2 if src[j] == "\\" else 1
    if j >= len(src):
        raise LexError("unclosed string", i)
    return j + 1


def antt_skip(src, i):
    """The end of an AnTT comment or string at i, or i if there is none."""
    if src.startswith("{-", i):
        return comment_end(src, i)
    if src.startswith("--", i) and (i == 0 or not NAME_CHAR.match(src[i - 1])):
        end = src.find("\n", i)
        return len(src) if end < 0 else end
    if src[i] == '"':
        return string_end(src, i)
    return i


def antt_end(src, i):
    """The position of the `}` that closes an AnTT block whose text starts at i."""
    depth, j = 1, i
    while j < len(src):
        after = antt_skip(src, j)
        if after != j:
            j = after
            continue
        if src[j] == "{":
            depth += 1
        elif src[j] == "}":
            depth -= 1
            if not depth:
                return j
        j += 1
    raise LexError("unclosed clause", i)


def blank_comments(text):
    """AnTT text with comments replaced by spaces, so that positions stay."""
    out, i = [], 0
    while i < len(text):
        end = antt_skip(text, i)
        if end == i:
            out.append(text[i])
            i += 1
        else:
            piece = text[i:end]
            out.append(piece if piece[0] == '"' else re.sub(r"[^\n]", " ", piece))
            i = end
    return "".join(out)


def lex(src, contracts=True):
    """The tokens of a file. `.rs` files can't hold contracts, so they pass False."""
    toks, i = [], 0
    while i < len(src):
        c = src[i]
        if c.isspace() or c == "\ufeff":
            i += 1
        elif src.startswith("//", i) or (
            src.startswith("#!", i) and src[i + 2 : i + 3] != "[" and not src[:i].strip("\ufeff")
        ):
            end = src.find("\n", i)
            i = len(src) if end < 0 else end
        elif src.startswith("/*", i):
            i = comment_end(src, i)
        elif m := RAW.match(src, i):
            close = src.find('"' + m[1], m.end())
            if close < 0:
                raise LexError("unclosed raw string", i)
            end = close + 1 + len(m[1])
            toks.append(Tok("str", src[i:end], i, end))
            i = end
        elif m := QUOTE.match(src, i):
            end = string_end(src, m.end() - 1)
            toks.append(Tok("str", src[i:end], i, end))
            i = end
        elif m := CHAR.match(src, i):
            toks.append(Tok("str", m[0], i, m.end()))
            i = m.end()
        elif m := LIFE.match(src, i):
            toks.append(Tok("life", m[0], i, m.end()))
            i = m.end()
        elif contracts and (m := CLAUSE.match(src, i)):
            end = antt_end(src, m.end())
            word = m["w"] or m["w2"] or m["w3"] or m["w4"]
            part = ""
            if word == "ghost":
                part = {":": "type", "=": "value", None: "import"}[m["op"]]
            name = m["n"] or m["n2"] or m["n4"] or ""
            toks.append(Tok("clause", src[m.end() : end], i, end + 1, word, name, bool(m["star"]), part))
            i = end + 1
        elif (
            contracts and toks and toks[-1].kind == "clause" and toks[-1].part == "type"
            and (m := GHOST_VALUE.match(src, i))
        ):
            end = antt_end(src, m.end())
            toks.append(Tok("clause", src[m.end() : end], i, end + 1, "ghost", toks[-1].name, False, "value"))
            i = end + 1
        elif m := IDENT.match(src, i):
            toks.append(Tok("id", m[0], i, m.end()))
            i = m.end()
        elif m := NUM.match(src, i):
            toks.append(Tok("num", m[0], i, m.end()))
            i = m.end()
        else:
            size = 2 if src[i : i + 2] in ("->", "=>", "::") else 1
            toks.append(Tok("punct", src[i : i + size], i, i + size))
            i += size
    return toks
