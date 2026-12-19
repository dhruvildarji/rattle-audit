"""What a change does to the promises of a crate. It goes by text, and judges only what text can show."""
import contextlib
import io
import os
import subprocess
import tarfile
import tempfile
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path

from . import antt, checks, inclusion
from .lex import blank_comments
from .project import contract_text

WEAKER, CHANGED, STRONGER, REWORDED = "weaker", "changed", "stronger", "reworded"


class CompareError(Exception):
    pass


@dataclass
class Change:
    name: str
    file: str
    line: int
    verdict: str
    reasons: list  # (verdict, text)
    old: object = None
    new: object = None
    marks: dict = None  # the old function's
    proved: str = ""  # what Rattle says, if it was asked
    detail: str = ""


@dataclass
class Meaning:
    """A definition, constant, invariant or model whose text changed."""
    kind: str
    name: str
    file: str
    line: int
    before: str
    after: str
    affects: list


@dataclass
class Comparison:
    crate: str
    path: str
    status: str = "both"  # or "added", "removed"
    contracts: list = field(default_factory=list)
    meanings: list = field(default_factory=list)
    trust: list = field(default_factory=list)  # (what, where, detail)
    untrusted: list = field(default_factory=list)  # trust that is gone
    warnings: list = field(default_factory=list)  # findings that weren't there
    added: list = field(default_factory=list)
    removed: list = field(default_factory=list)
    cites: list = field(default_factory=list)  # names that contracts cite now, or no longer
    unreadable: list = field(default_factory=list)

    @property
    def needs_review(self):
        return bool(
            self.status != "both" or any(c.verdict not in (STRONGER, REWORDED) for c in self.contracts) or self.meanings or self.trust
            or self.removed or self.cites or self.unreadable or any(f.severity == checks.WARNING for f in self.warnings))


# The older version

@contextlib.contextmanager
def older(path, against):
    """A folder with the older version: `against` itself, or what git has of `path` at that commit."""
    if Path(against).is_dir():
        yield Path(against), []
        return

    def git(*args):
        done = subprocess.run(["git", "-C", str(path), *args], capture_output=True)
        if done.returncode:
            raise CompareError(done.stderr.decode(errors="replace").strip() or "git failed")
        return done.stdout

    try:
        commit = git("rev-parse", "--verify", "--quiet", "--end-of-options", against + "^{commit}").decode().strip()
    except CompareError:
        raise CompareError(f"`{against}` is neither a folder nor a commit of the git repository at {path}") from None
    top = git("rev-parse", "--show-toplevel").decode().rstrip("\n")
    prefix = git("rev-parse", "--show-prefix").decode().rstrip("\n")
    folder = git("rev-parse", "--absolute-git-dir").decode().rstrip("\n")
    if prefix and not git("-C", top, "ls-tree", commit, "--", prefix.rstrip("/")):
        raise CompareError(f"`{prefix}` isn't in commit {commit[:12]}")
    missed = []

    def fetch(d, where, wanted):
        """Unpacks `where`, and returns the links that it has. `wanted` skips what the audit doesn't read."""
        archive = git("-C", top, "--literal-pathspecs", "archive", "--format=tar", commit, *(["--", where] if where else []))
        links = []
        with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
            for member in tar:
                name = member.name.rsplit("/", 1)[-1]
                source = name.endswith((".rt", ".rs", ".antt")) or name in ("BUILD", "BUILD.bazel")
                if member.isdir() or not (source or wanted or member.issym()):
                    continue
                try:
                    tar.extract(member, d, filter="data")
                except (tarfile.FilterError, OSError, KeyError):
                    missed.append(f"{member.name}: a link out of the repository, so the older version lacks it")
                    continue
                if member.issym():
                    links.append(Path(d, member.name))
        return links

    def target(d, link):
        """What to fetch for a link to something that isn't unpacked: (path, whether it is a file), or None."""
        path = Path(os.path.realpath(link))
        if path.is_file() or not path.is_relative_to(d):
            return None
        parts = path.relative_to(d).parts
        for n in range(1, len(parts) + 1):
            part = "/".join(parts[:n])
            listed = git("-C", top, "--literal-pathspecs", "ls-tree", commit, "--", part).decode(errors="replace")
            if not listed:
                return None
            if listed.split()[1] != "tree":  # a file, or a link on the way
                return part, True
        return part, False

    # Beside the repository's own data, so that nothing is written elsewhere.
    with tempfile.TemporaryDirectory(prefix="rattle-audit-", dir=folder) as d:
        d = os.path.realpath(d)
        links, fetched = fetch(d, prefix, False), set()
        while links:
            link = links.pop()
            while (found := target(d, link)) and found not in fetched:
                fetched.add(found)
                links += fetch(d, *found)
        yield Path(d, prefix), missed


# One function

def squeeze(text):
    return " ".join(blank_comments(text).split())


def claims(text):
    """The parts of `A × B × C`, if that is all that the text is."""
    text = squeeze(text)
    depth, parts, at = 0, [], 0
    for i, c in enumerate(text):
        if c in antt.OPEN:
            depth += 1
        elif c in antt.CLOSE:
            depth -= 1
        elif depth:
            continue
        elif c in "→⊎λ↔" or text[i : i + 4] == "let ":
            return {strip(text)}
        elif c == "×" and text[i - 1 : i] == " " and text[i + 1 : i + 2] == " ":
            parts.append(text[at:i])
            at = i + 1
    parts = [p.strip() for p in [*parts, text[at:]]]
    if len(parts) > 1 and any(is_binder(p) for p in parts):
        return {text}  # the later parts speak of what it binds
    return set().union(*(claims(strip(p)) if strip(p) != p else {p} for p in parts)) - {"⊤", ""}


def is_binder(part):
    return part.startswith("(") and strip(part) != part and " : " in part


def strip(text):
    """The text without a pair of parentheses around all of it."""
    while text.startswith("(") and text.endswith(")"):
        depth = 0
        for i, c in enumerate(text):
            depth += (c == "(") - (c == ")")
            if not depth:
                break
        if i != len(text) - 1:
            break
        text = text[1:-1].strip()
    return text


def marks(f, crate):
    """How sure it is that the function ends, doesn't panic and does no other IO: 2 is always, 1 is under a condition."""
    own = {a.split("(")[0] for a in f.attrs}
    root = set(crate.attrs)
    total = "total" in own or ("total" in root and "partial" not in own)
    calm = total or "never_panics" in own or "never_panics" in root
    return {
        "always returns": 1 if f.of("total_if") else 2 * total,
        "never panics": 1 if f.of("panics_only_if") else 2 * calm,
        "does only the IO that it states": 2 * ("unconfined" not in own),
    }


def compare_function(old, old_crate, new, new_crate):
    reasons = []

    def pool(f, word, part):
        chosen = [c for c in f.of(word) if (("*" if c.star else "io" if c.name == "io" else "") == part)]
        return set().union(*(claims(c.text) for c in chosen)) if chosen else set()

    for word in ("requires", "ensures", "always", "canceled"):
        for part in ("", "io", "*"):
            a, b = pool(old, word, part), pool(new, word, part)
            shown = word + {"": "", "io": " io", "*": "*"}[part]
            gone, come = sorted(a - b), sorted(b - a)
            if part == "*" and (gone or come):
                # Raw memory that it takes and gives back: neither more nor less is plainly better.
                reasons.append((CHANGED, f"{shown}: {' × '.join(gone) or 'nothing'}  =>  {' × '.join(come) or 'nothing'}"))
            elif gone and come:
                reasons.append((CHANGED, f"{shown}: {' × '.join(gone)}  =>  {' × '.join(come)}"))
            elif gone:
                better = word == "requires"
                reasons.append((STRONGER if better else WEAKER, f"{'no longer needs' if better else 'no longer promises'} {shown} {{ {' × '.join(gone)} }}"))
            elif come:
                worse = word == "requires"
                reasons.append((WEAKER if worse else STRONGER, f"{'now needs' if worse else 'now promises'} {shown} {{ {' × '.join(come)} }}"))
    before, after = marks(old, old_crate), marks(new, new_crate)
    for what, level in before.items():
        if after[what] != level:
            now = {0: "no longer promises that it", 1: "promises only under a condition that it", 2: "now promises that it"}[after[what]]
            if level == 0 and after[what] == 1:
                now = "now promises under a condition that it"
            reasons.append((WEAKER if after[what] < level else STRONGER, f"{now} {what}"))
    for word in ("total_if", "panics_only_if", "spec", "ghost"):
        a, b = ([(c.name, squeeze(c.text)) for c in f.of(word)] for f in (old, new))
        if a != b and (word in ("spec", "ghost") or (a and b)):
            reasons.append((CHANGED, f"{word}: {'; '.join(t for _, t in a) or 'none'}  =>  {'; '.join(t for _, t in b) or 'none'}"))
    if old.signature != new.signature and (reasons or old.clauses or new.clauses):
        reasons.append((CHANGED, f"signature: {old.signature}  =>  {new.signature}"))
    if not reasons:
        return None
    kinds = {v for v, _ in reasons}
    verdict = WEAKER if WEAKER in kinds else CHANGED if CHANGED in kinds else STRONGER
    order = [WEAKER, CHANGED, STRONGER]
    return Change(new.path, new.file, new.line, verdict, sorted(reasons, key=lambda r: order.index(r[0])), old, new, before)


# A crate

def keyed(functions):
    """Functions by name. Those that share one, as two impls' methods can, go by their order."""
    out, count = {}, defaultdict(int)
    for f in functions:
        key = (f.path, f.trait, f.foreign)
        out[(*key, count[key])] = f
        count[key] += 1
    return out


def entry_code(e):
    return squeeze(e.of.code if e.kind == "definition" else e.text)


def compare_crate(old, new):
    (a_crate, a_review, a_found, a_trusted), (b_crate, b_review, b_found, b_trusted) = old, new
    out = Comparison(b_crate.name, b_crate.shown, unreadable=[f"older: {e}" for e in a_crate.errors] + list(b_crate.errors))
    a_live, b_live = keyed(a_review.live), keyed(b_review.live)
    a_public = {k for k, f in a_live.items() if any(f is s for s in a_review.surface)}
    b_public = {k for k, f in b_live.items() if any(f is s for s in b_review.surface)}
    for key in sorted(a_public | b_public):
        a, b = a_live.get(key), b_live.get(key)
        if a and b:
            if a.foreign:
                continue
            if change := compare_function(a, a_crate, b, b_crate):
                out.contracts.append(change)
            if key not in b_public and not b_crate.binary:
                out.removed.append((b.path, f"{b.file}:{b.line}", "no longer public"))
        elif a:
            if a.clauses or not a_crate.binary:
                out.removed.append((a.path, f"{a.file}:{a.line}", "gone, or renamed"))
        elif b.clauses or not b_crate.binary:
            out.added.append((b.path, f"{b.file}:{b.line}", "" if b.of("ensures") else "promises nothing about its result"))

    # What contracts mean, apart from their own text
    def meanings(review):
        got = defaultdict(list)
        for e in review.entries:
            if e.kind != "contract":
                got[(e.kind, e.name)].append(e)
        return got

    a_means, b_means = meanings(a_review), meanings(b_review)
    for key in sorted(a_means.keys() & b_means.keys()):
        before, after = ({entry_code(e): e for e in m[key]} for m in (a_means, b_means))
        if before.keys() == after.keys():
            continue
        lost = [e for t, e in before.items() if t not in after]
        come = [e for t, e in after.items() if t not in before]
        e = (come or list(after.values()))[0]
        out.meanings.append(Meaning(
            e.kind, e.name, e.file, e.line, "\n".join(x.text for x in lost), "\n".join(x.text for x in come), b_review.affected(e.name)))
    for sign, one, other in (("no longer cited", a_means, b_means), ("now cited", b_means, a_means)):
        for key in sorted(one.keys() - other.keys()):
            e = one[key][0]
            out.cites.append((f"{e.kind} {e.name}", f"{e.file}:{e.line}", sign))
    for sign, one, other in (("no longer cited", a_review, b_review), ("now cited", b_review, a_review)):
        names = (one.libraries | one.unresolved).keys() - (other.libraries | other.unresolved).keys()
        out.cites += [(n, "another library", sign) for n in sorted(names)]

    def trust(crate, trusted):
        got = {(what, detail): (what, where, detail) for what, where, detail in trusted}
        for f in crate.functions:
            if f.foreign and not f.test:
                # More text here means that more is assumed, so any change of it counts.
                key = (f.name, squeeze(contract_text(f)))
                got[key] = (f.name, f"{f.file}:{f.line}", f"assumed: {squeeze(contract_text(f))}")
                for k in [k for k in got if k[0] == f.name and k != key and k[1].startswith('extern "')]:
                    del got[k]
        return got

    a_trust, b_trust = trust(a_crate, a_trusted), trust(b_crate, b_trusted)
    out.trust = [v for k, v in b_trust.items() if k not in a_trust]
    out.untrusted = [v for k, v in a_trust.items() if k not in b_trust]
    known = {(f.check, f.name, f.detail) for f in a_found}
    out.warnings = [f for f in b_found if (f.check, f.name, f.detail) not in known]
    return out


def compare(old, new):
    """Pairs up crates by folder. Each side is a list of audits."""
    a, b = {r[0].shown: r for r in old}, {r[0].shown: r for r in new}
    out = []
    for path in sorted(a.keys() | b.keys()):
        if path in a and path in b:
            out.append(compare_crate(a[path], b[path]))
        else:
            crate = (a.get(path) or b.get(path))[0]
            out.append(Comparison(crate.name, path, "removed" if path in a else "added"))
    return out


def ask_rattle(found, old, new, bazel, limit):
    """Has Rattle prove, where it can, that a contract whose text changed still covers the old one."""
    before, after = inclusion.Meanings(old), inclusion.Meanings(new)
    reviews, crates = {r[0].shown: r[1] for r in old}, {r[0].shown: r[0] for r in new}
    for c in found:
        changes = [x for x in c.contracts if x.verdict in (WEAKER, CHANGED)]
        if c.status == "both" and changes:
            inclusion.prove(changes, crates[c.path], crates[c.path].root, reviews[c.path], before, after, bazel, limit)
        for x in changes:
            if x.proved == inclusion.COVERED:
                x.verdict = REWORDED


# Printing

def opinion(x):
    if x.proved == inclusion.OPEN:
        return "Rattle can't show that the old contract still holds" + (f". Its solver suggests {x.detail}" if x.detail else "")
    return f"not checked with Rattle: {x.detail}" if x.proved == inclusion.UNCHECKED else ""


def show(c):
    print(f"{c.crate} ({c.path})")
    if c.status != "both":
        print(f"\n  The crate was {c.status}, so there is nothing to compare." + (" Audit it without --against." if c.status == "added" else "") + "\n")
        return
    if c.unreadable:
        print("\n  COULD NOT READ, so this report is incomplete")
        for e in c.unreadable:
            print(f"    {e}")
    titles = {
        WEAKER: "WEAKER: these promise less than before",
        CHANGED: "CHANGED: text can't show whether these promise more or less",
        REWORDED: "REWORDED: Rattle shows that these still promise all that they did",
        STRONGER: "STRONGER",
    }
    for verdict, title in titles.items():
        some = [x for x in c.contracts if x.verdict == verdict]
        if some:
            print(f"\n  {title}")
        for x in some:
            print(f"    {x.name}  {x.file}:{x.line}")
            for v, text in x.reasons:
                print(f"        {text}" + (f"  ({v})" if v != verdict and verdict != REWORDED else ""))
            if said := opinion(x):
                print(f"        {said}")
    if c.meanings:
        print("\n  NEW MEANING: contracts rest on these, so they may say something else with no edit of their own")
    for m in c.meanings:
        print(f"    {m.kind} {m.name}  {m.file}:{m.line}")
        for sign, text in (("-", m.before), ("+", m.after)):
            for t in text.splitlines():
                print(f"        {sign} {t}")
        if m.affects:
            print(f"        affects: {', '.join(m.affects[:12])}" + (f" and {len(m.affects) - 12} more" if len(m.affects) > 12 else ""))
    for title, rows in (
        ("NEWLY TRUSTED WITHOUT PROOF", c.trust), ("No longer trusted without proof", c.untrusted),
        ("REMOVED from the public surface", c.removed), ("Added to the public surface", c.added),
        ("Other definitions that the contracts cite", c.cites),
    ):
        if rows:
            print(f"\n  {title}")
        for what, where, detail in rows:
            print(f"    {what}  {where}" + (f"  {detail}" if detail else ""))
    found = [f for f in c.warnings if f.severity == checks.WARNING]
    if found:
        print("\n  NEW WARNINGS")
    for f in found:
        print(f"    [{f.check}] {f.name}  {f.file}:{f.line}  {f.detail}\n        {checks.ABOUT[f.check][1]}")
    print()


def as_json(c):
    return {
        "crate": c.crate, "path": c.path, "status": c.status, "needs_review": c.needs_review,
        "contracts": [{"name": x.name, "file": x.file, "line": x.line, "verdict": x.verdict,
                       "proved": x.proved, "detail": x.detail,
                       "reasons": [{"verdict": v, "text": t} for v, t in x.reasons]} for x in c.contracts],
        "meanings": [vars(m) for m in c.meanings],
        **{key: [{"what": a, "where": b, "detail": d} for a, b, d in getattr(c, key)] for key in ("trust", "untrusted", "removed", "added", "cites")},
        "warnings": [{"check": f.check, "severity": f.severity, "name": f.name, "file": f.file, "line": f.line, "detail": f.detail} for f in c.warnings],
        "unreadable": c.unreadable,
    }


def is_quiet(c):
    return not (c.needs_review or c.contracts or c.added or c.untrusted)
