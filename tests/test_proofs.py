import sys, tempfile, unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parents[1]))
from rattle_audit import mutate, proofs
from rattle_audit.project import read_crate

LIB = """from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where

from Rattle.core.specs.Lemmas.Auto use auto
from Rattle.c.crate.needs use f-loop-goal,
    f-returns-goal as wanted, fit-returns-goal
from std.List use append_assoc

pub ruleset default_tactic = (auto, append_assoc)

-- Kept: it speaks of no goal.
pub f-lemma : ℕ → ℕ
f-lemma n = n

pub f-loop {𝓁} : f-loop-goal {𝓁}
f-loop known =
  grind (f-lemma)

pub f-returns {𝓁} : wanted {𝓁}
f-returns known = grind

pub rests-on-it : ℕ
rests-on-it = f-returns

pub fit-returns {𝓁} : fit-returns-goal {𝓁}
fit-returns known = grind
"""


class Proofs(unittest.TestCase):
    def test_without(self):
        out = proofs.without(LIB, "f")
        for gone in ("f-loop", "wanted", "f-returns", "rests-on-it"):
            self.assertNotIn(gone, out)
        for kept in ("needs use fit-returns-goal\n", "f-lemma n = n", "pub fit-returns {𝓁}", "default_tactic = (auto, append_assoc)"):
            self.assertIn(kept, out)
        self.assertEqual(proofs.without(LIB, "other"), LIB.replace("f-loop-goal,\n    f-returns-goal", "f-loop-goal, f-returns-goal"))

    def crate(self, specs, code=""):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        for name, text in {"src/lib.rt": code, "specs/Lib.antt": specs, "BUILD.bazel": 'rattle_library(name = "c")\n'}.items():
            path = Path(d.name, name)
            path.parent.mkdir(exist_ok=True)
            path.write_text(text)
        return read_crate(Path(d.name), Path(d.name))

    def test_candidates(self):
        crate = self.crate(
            "abbrev pub Sorted : List ℕ → Type 0\nSorted [] = ⊤\n\npub below : (ℕ) → List ℕ → Bool\nbelow _ _ = true\n\n"
            "pub total : List ℕ → ℕ\ntotal _ = 0\n\npub same : List ℕ → List ℕ → Type 0\nsame _ _ = ⊤\n")
        found = proofs.candidates(crate)
        self.assertEqual({spec for (_, spec), *_ in found}, {"Sorted", "below"})
        self.assertIn("pub zeros-0 : (n : ℕ) → spec-it (replicate n 0)\n", found[0][3])
        self.assertIn("pub zeros-4 : (a0 : ℕ) (n : ℕ) → spec-it a0 (replicate n 0) ≡ true\n", found[4][3])
        self.assertIn("zeros-4 a0 (suc n) = grind (zeros-4 a0 n)", found[4][3])

    def test_with_lemmas(self):
        crate = self.crate("")
        more = lambda src: proofs.with_lemmas(src, crate, [("m", "x")])
        self.assertIn("default_tactic = (x, auto, append_assoc)", more(LIB))
        self.assertIn("where\npub mod m\nfrom Rattle.c.crate.proofs.m use x\n", more(LIB))
        self.assertIn("default_tactic = (auto, x)\n", more("mod p where\npub ruleset default_tactic = auto\n"))
        self.assertIn("default_tactic = (auto, x)", more("mod p where\npub ruleset default_tactic = auto"))
        empty = more("")
        self.assertTrue(empty.startswith(proofs.HEADER))
        self.assertIn("Auto use auto", empty)

    def test_cheats(self):
        crate = self.crate("", "pub fn a(x: &[u8]) -> Vec<u8> {} pub fn b(x: &[u8]) -> Option<Vec<u8>> {} pub fn c(x: &'a mut Vec<u32>, n: u8) {}"
                               "pub fn d(n: u8, m: u32) -> u8 {} pub fn e(x: &[String]) -> Vec<String> {}")
        self.assertEqual([mutate.cheats(f) for f in crate.functions], [
            ["Vec::new()", "x.to_vec()", "vec![0; x.len()]"],
            ["None", "Some(x.to_vec())", "Some(vec![0; x.len()])"],
            ["", "x.fill(0);", "x.clear();"], ["0", "1", "n"], ["Vec::new()"]])


if __name__ == "__main__":
    unittest.main()
