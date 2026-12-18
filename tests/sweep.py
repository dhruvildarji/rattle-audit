"""Parses every source file below a folder, and reports what the parser can't read.

It also compares the clauses found with a plain count of `requires`/`ensures` lines."""
import collections, re, sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parents[1]))
from rattle_audit import source, antt

root = Path(sys.argv[1])
count, errors, differ = collections.Counter(), [], []
began = time.time()
for p in sorted(root.rglob("*")):
    if p.suffix not in (".rt", ".rs", ".antt") or not p.is_file():
        continue
    try:
        text = p.read_text()
    except UnicodeDecodeError:
        count["not UTF-8"] += 1
        continue
    count[p.suffix] += 1
    try:
        if p.suffix == ".antt":
            m = antt.parse(text, "", str(p))
            count["decls"] += len(m.decls)
            continue
        parser = source.Parser(text, str(p), contracts=p.suffix == ".rt")
        s = parser.parse()
    except Exception as e:
        errors.append((str(p.relative_to(root)), f"{type(e).__name__}: {e}"))
        continue
    count["functions"] += len(s.functions)
    if p.suffix == ".rt":
        lexed = [t for t in parser.toks if t.kind == "clause" and t.word in ("requires", "ensures")]
        plain = len(re.findall(r"^\s*(?:requires|ensures)\*?(?: [\w-]+)? \{", text, re.M))
        starts = sum(1 for t in lexed if not text[text.rfind("\n", 0, t.pos) + 1 : t.pos].strip())
        kept = sum(len(f.of("requires")) + len(f.of("ensures")) for f in s.functions)
        count["plain"] += plain; count["lexed"] += starts; count["kept on functions"] += kept; count["lexed all"] += len(lexed)
        if plain != starts:
            differ.append((str(p.relative_to(root)), plain, starts))
print(dict(count), f"{time.time() - began:.0f} s")
print(len(errors), "errors"); [print(" ", *e) for e in errors[:40]]
print(len(differ), "files with other counts"); [print(" ", *d) for d in differ[:20]]
