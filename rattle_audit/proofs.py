"""Proofs for a body that replaces a function's own: without the old body's, and with lemmas by induction.

Rattle checks all that this writes, so a mistake here can only leave a body refused.
"""
import re

from . import antt

GENERATED = re.compile(r"Rattle\.\S+\.crate\.(?:needs|given|goals|contracts|types)")
MODULE = "rattle-mutate-lemmas"
TYPES = {"ℕ", "Bool", "List ℕ"}
# The cases of an induction on the length, and the fact for the rest.
CASES = {
    1: ("zero", "(suc n)"),
    2: ("zero", "(suc zero)", "(suc (suc n))"),
}


def without(src, name):
    """A file of proofs/ without the answers and invariants for the function that the prover calls `name`."""
    gone = set()

    def prune(m):
        rest = re.match(r"(\S+)\s+use\s+(.+)$", m["rest"], re.S)
        if m["how"] != "from" or not rest or not GENERATED.fullmatch(rest[1]):
            return m[0]
        kept = []
        for piece in rest[2].split(","):
            words = piece.split()
            if words and words[0].startswith(name + "-"):
                gone.add(words[-1])  # after `as`, if there is one
            elif words:
                kept.append(" ".join(words))
        return f"from {rest[1]} use {', '.join(kept)}" if kept else ""

    decls = antt.parse(src, "", "").decls.values()
    out = antt.IMPORT.sub(prune, src)
    left = [d for d in decls if d.kind != "ruleset"]
    while found := [d for d in left if gone & set(antt.tokens(d.code))]:
        for d in found:
            left.remove(d)
            out = out.replace(d.text, "", 1)
            gone.add(d.name)
    return out


def signature(decl):
    """The types of a definition's arguments, and its result."""
    lines = decl.code.split("\n")
    end = next((i for i, text in enumerate(lines) if i and text[:1].strip()), len(lines))
    found = re.search(r":\s(.*)", " ".join(lines[:end]))
    parts = [" ".join(p.split()).strip("()") for p in found[1].split("→")] if found else [""]
    return parts[:-1], parts[-1]


def candidates(crate):
    """Guesses that a spec holds of a list of zeros: (spec, lemma's name, imports, text)."""
    out = []
    for path, module in crate.modules.items():
        if not path.startswith(f"Rattle.{crate.name}.specs"):
            continue
        for spec in module.decls.values():
            takes, gives = signature(spec)
            if spec.kind != "def" or gives not in ("Type", "Type 0", "Bool") or takes.count("List ℕ") != 1 or set(takes) - TYPES:
                continue
            args = [f"a{i}" for i in range(len(takes))]
            at = takes.index("List ℕ")
            others = [a for a in args if a != args[at]]
            binders = " ".join(f"({a} : {t})" for a, t in zip(args, takes) if a != args[at])
            used = [d.name for d in module.decls.values() if d is spec or (d.kind == "def" and d.name in antt.tokens(spec.code))]
            claim = " ".join(["spec-it", *(f"(replicate n 0)" if i == at else a for i, a in enumerate(args))])
            for depth, cases in CASES.items():
                for style in ("grind ({})", "(grind, {})"):
                    name = f"zeros-{len(out)}"
                    rest = " ".join([name, *others, "n" if depth == 1 else "(suc n)"])
                    text = [f"pub {name} : {binders} (n : ℕ) → {claim}{' ≡ true' if gives == 'Bool' else ''}".replace(":  (", ": ("),
                            "unfolding replicate " + " ".join("spec-it" if u == spec.name else u for u in used)]
                    for i, case in enumerate(cases):
                        last = i == len(cases) - 1
                        text.append(" ".join([name, *others, case]) + " = " + (style.format(rest) if last else "grind"))
                    names = [f"{u} as spec-it" if u == spec.name else u for u in used]
                    out.append(((path, spec.name), name, f"from {path} use {', '.join(names)}", "\n".join(text)))
    return out


def lemma_file(lemma, name):
    _, _, imports, text = lemma
    return f"""from RattleGenerated.Prelude use ThisTarget
mod {name} ⦃this_target : ThisTarget⦄ where

from Prim.Native.Nat use suc, zero
from RattleGenerated.Prelude use Bool, List, true, ℕ, ◌≡◌
from native.List use replicate
{imports}

{text}
"""


def with_lemmas(src, crate, lemmas):
    """proofs/Lib.antt with more in its `default_tactic`. `lemmas` has (module's name, lemma's name)."""
    for module, name in lemmas:
        src = add_import(src, f"pub mod {module}\nfrom Rattle.{crate.name}.crate.proofs.{module} use {name}")
    names = ", ".join(name for _, name in lemmas)
    if not names:
        return src
    found = re.search(r"^pub ruleset default_tactic\s*=\s*", src, re.M)
    if not found:
        if not re.search(r"\bauto\b", src):
            src = add_import(src, "from Rattle.core.specs.Lemmas.Auto use auto")
        return f"{src.rstrip()}\n\npub ruleset default_tactic = (auto, {names})\n"
    at = found.end()
    if src[at] == "(":
        return f"{src[:at]}({names}, {src[at + 1:]}"
    end = src.find("\n", at) % (len(src) + 1)
    return f"{src[:at]}({src[at:end].strip()}, {names}){src[end:]}"


HEADER = "from RattleGenerated.Prelude use ThisTarget\nmod proofs ⦃this_target : ThisTarget⦄ where\n"


def add_import(src, text):
    """Adds a line below the `mod .. where` that names the file."""
    src = src or HEADER
    found = re.search(r"^mod\s[^\n]*\bwhere[^\n]*\n", src, re.M)
    at = found.end() if found else 0
    return f"{src[:at]}{text}\n{src[at:]}"
