import argparse
import json
import sys
from pathlib import Path

from . import checks, compare
from .project import Review, find_crates, read_crate


def parse_args(argv):
    p = argparse.ArgumentParser(
        prog="rattle-audit",
        description="Lists what a person still has to read in a proved Rattle program, and flags contracts that may say less than they seem to.")
    p.add_argument("path", type=Path, help="a crate, or a folder of crates")
    p.add_argument("--deps", type=Path, action="append", default=[], metavar="DIR", help="follow definitions into the crates below this folder, such as rattle/library")
    p.add_argument("--against", metavar="OLD", help="compare with an older version: a git commit, branch or tag, or a folder")
    p.add_argument("--prove", action="store_true", help="with --against, ask Rattle whether a changed contract still covers the old one. This needs Bazel and a built Rattle compiler")
    p.add_argument("--bazel", default="bazel", help="the bazel to run for --prove")
    p.add_argument("--timeout", type=float, default=300, metavar="SECONDS", help="for each contract with --prove (default: 300)")
    p.add_argument("--full", action="store_true", help="print the whole text of each item to review")
    p.add_argument("--all", action="store_true", help="review every function, and not only the public surface")
    p.add_argument("--notes", action="store_true", help="also list each note, and not only their number")
    p.add_argument("--ignore", action="append", default=[], metavar="CHECK", choices=sorted(checks.ABOUT), help="leave out a check")
    p.add_argument("--strict", action="store_true", help="exit with 1 if there is a warning or an unreadable file or, with --against, a change that a person should look at")
    p.add_argument("--json", action="store_true", help="print JSON")
    args = p.parse_args(argv)
    if args.prove and args.against is None:
        p.error("--prove needs --against")
    return args


def audit(path, args):
    roots = find_crates(path)
    crates = [read_crate(r, path) for r in roots]
    known = {r.resolve() for r in roots}
    others = [
        read_crate(r, folder, f"{folder}/")
        for folder in args.deps for r in find_crates(folder) if r.resolve() not in known
    ]
    by_name = {}
    for c in crates + others:
        by_name[c.name] = None if c.name in by_name else c  # two crates of one name are ambiguous
    by_name = {n: c for n, c in by_name.items() if c}
    for c in crates:
        review = Review(c, by_name, args.all)
        found = [f for f in checks.check(c, review) if f.check not in args.ignore]
        yield c, review, found, checks.trusted(c)


def as_json(crate, review, found, trusted):
    return {
        "crate": crate.name, "path": crate.shown, "kind": "program" if crate.binary else "library",
        "surface": review.why,
        "review": [{"kind": e.kind, "name": e.name, "file": e.file, "line": e.line, "used_by": e.used_by, "text": e.text} for e in review.entries],
        "libraries": [{"name": n, "used_by": w} for n, w in review.libraries.items()],
        "unresolved": [{"name": n, "used_by": w} for n, w in review.unresolved.items()],
        "findings": [{"check": f.check, "severity": f.severity, "name": f.name, "file": f.file, "line": f.line, "detail": f.detail} for f in found],
        "trusted": [{"what": a, "where": b, "detail": c} for a, b, c in trusted],
        "unreadable": crate.errors,
        "skipped_contracts": skipped(crate, review),
    }


def skipped(crate, review):
    kept = {id(f) for f in review.surface}
    return sum(1 for f in crate.functions if f.clauses and not f.test and id(f) not in kept)


def show(crate, review, found, trusted, args):
    kind = "program" if crate.binary else "library"
    print(f"{crate.name} ({kind}, {crate.shown})")
    if crate.errors:
        print("\n  COULD NOT READ, so this report is incomplete")
        for e in crate.errors:
            print(f"    {e}")
    lines = sum(len(e.text.splitlines()) for e in review.entries)
    print(f"\n  REVIEW: {len(review.entries)} items, {lines} lines" + (f" ({review.why})" if review.why else ""))
    for e in review.entries:
        by = f"  <- {e.used_by}" if e.used_by else ""
        print(f"    {e.kind:<10} {e.name}  {e.file}:{e.line}{by}")
        if args.full:
            print("".join(f"        {t}\n" for t in e.text.splitlines()))
    if review.libraries:
        print(f"    and {len(review.libraries)} names that other libraries define:")
        for name, who in review.libraries.items():
            print(f"      {name}  <- {who}")
    if review.unresolved:
        print(f"    and {len(review.unresolved)} names that this tool COULD NOT FIND, so look them up yourself:")
        for name, who in review.unresolved.items():
            print(f"      {name}  <- {who}")
    if n := skipped(crate, review):
        print(f"    Left out: {n} internal contracts, which the proofs check against their callers (--all shows them)")

    print("\n  TRUSTED WITHOUT PROOF" + ("" if trusted else ": nothing found in this crate"))
    for what, where, detail in trusted:
        print(f"    {what}  {where}\n        {detail}")

    for severity in (checks.WARNING, checks.NOTE):
        some = [f for f in found if f.severity == severity]
        print(f"\n  {severity.upper()}S: {len(some)}")
        for check, (_, about) in checks.ABOUT.items():
            group = [f for f in some if f.check == check]
            if not group:
                continue
            print(f"    [{check}] {about}")
            if severity == checks.NOTE and not args.notes:
                print(f"        {len(group)} (--notes lists them)")
                continue
            for f in group:
                print(f"        {f.name}  {f.file}:{f.line}" + (f"  {f.detail}" if f.detail else ""))
    print()


def against(results, args):
    try:
        with compare.older(args.path, args.against) as (folder, missed):
            old = list(audit(folder, args))
            if not old and not results:
                print("rattle-audit: neither version has a crate", file=sys.stderr)
                return 2
            found = compare.compare(old, results)
            if args.prove:
                compare.ask_rattle(found, old, results, args.bazel, args.timeout)
    except compare.CompareError as e:
        print(f"rattle-audit: {e}", file=sys.stderr)
        return 2
    for m in missed:
        print(f"rattle-audit: {m}", file=sys.stderr)
    if args.json:
        print(json.dumps([compare.as_json(c) for c in found], indent=2, ensure_ascii=False))
    else:
        loud = [c for c in found if not compare.is_quiet(c)]
        for c in loud:
            compare.show(c)
        if len(found) > len(loud):
            print(f"No contract changed in {len(found) - len(loud)} of {len(found)} crates.")
    return 1 if args.strict and (missed or any(c.needs_review for c in found)) else 0


def main(argv=None):
    args = parse_args(argv)
    for folder in [args.path, *args.deps]:
        if not folder.is_dir():
            print(f"rattle-audit: {folder} is not a folder", file=sys.stderr)
            return 2
    results = list(audit(args.path, args))
    if args.against is not None:
        return against(results, args)
    if not results:
        print(f"rattle-audit: no crate at or below {args.path} (looked for src/main.rt and src/lib.rt)", file=sys.stderr)
        return 2
    if args.json:
        print(json.dumps([as_json(*r) for r in results], indent=2, ensure_ascii=False))
    else:
        for r in results:
            show(*r, args)
    bad = any(c.errors or any(f.severity == checks.WARNING for f in found) for c, _, found, _ in results)
    return 1 if args.strict and bad else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except BrokenPipeError:
        sys.stderr.close()
