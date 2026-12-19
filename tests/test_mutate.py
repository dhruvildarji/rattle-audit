import contextlib, io, json, os, sys, tempfile, unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parents[1]))
from rattle_audit import mutate
from rattle_audit.project import read_crate

# Stands in for Bazel. Its trial refuses a body without `keep`, and calls one with `0` a type error.
BAZEL = """#!/bin/sh
case "$1" in
  build) exit 0;;
  info) echo {root}/out;;
  cquery) echo x.dev;;
esac
"""
TRIAL = """#!/bin/sh
case "$*" in *unready*) echo 'error: no such function'; exit 1;; esac
if grep -q 'hang' c/src/lib.rt; then sleep 60; fi
if ! grep -q keep c/src/lib.rt; then echo 'error: `f` has goals that its tactic does not prove'; exit 1; fi
if grep -q '!=' c/src/lib.rt; then echo 'error: mismatched types'; exit 1; fi
echo 'c passes its trial.'
"""


class Mutate(unittest.TestCase):
    def crate(self, d, text, name="src/lib.rt"):
        path = Path(d, "c", name)
        path.parent.mkdir(parents=True)
        path.write_text(text)
        Path(d, "c", "BUILD.bazel").write_text('rattle_library(name = "c")\n')
        return Path(d, "c")

    def edits(self, text):
        with tempfile.TemporaryDirectory() as d:
            root = self.crate(d, text)
            found = mutate.mutants(read_crate(root, root))
            return {m.what: m.apply(text) for _, m in found}

    def test_operators_literals_and_tests(self):
        got = self.edits("fn f(a: u8) -> u64 ensures { result ≡ 1 } { if a < 10 { x + a } else { y } }")
        self.assertEqual(set(got), {
            "the whole body is 0", "the whole body is 1", "`<` is `<=`", "`10` is `11`", "`10` is `9`", "`+` is `-`", "`if a < 10` is negated"})
        self.assertIn("if !(a < 10) {", got["`if a < 10` is negated"])

    def test_statements(self):
        got = self.edits("fn f(v: &mut V) ensures { v.new ≡ a } { let n = g(); v.push(n); while h() { v.pop(); } if c() { k(); } else { l(); } }")
        self.assertEqual({w for w in got if w.startswith("without")}, {
            "without `v.push(n);`", "without `while h() { v.pop(); }`", "without `v.pop();`",
            "without `if c() { k(); } else { l(); }`", "without `k();`", "without `l();`"})

    def test_what_is_no_operator_stays(self):
        got = self.edits("fn f(p: &P) -> T ensures { result ≡ a } { let g: Vec<u8> = h(|x| *x, &y, -z, p.0); prove! { 1 < 2 }; match p { _ if q => 'a', w => r(w) } }")
        self.assertEqual(got, {})

    def test_the_last_value_is_not_deleted(self):
        got = self.edits("fn f(a: T) -> T ensures { result ≡ a } { if let Some(b) = a { b } else { c } }")
        self.assertEqual(got, {})

    def test_only_functions_with_an_ensures(self):
        self.assertEqual(self.edits("fn f() -> bool { true } #[test] fn g() -> bool ensures { ⊤ } { true }"), {})

    def test_inner_functions_are_their_own(self):
        got = self.edits("fn f() -> T ensures { ⊤ } { fn g() -> T { a + b } g() }")
        self.assertEqual(got, {})

    def test_names(self):
        with tempfile.TemporaryDirectory() as d:
            root = self.crate(d, "impl<T> Set<T> { fn add(&mut self) ensures { ⊤ } { g(); } }", "src/m.rt")
            (root / "src/lib.rt").write_text("mod m;")
            self.assertEqual({m.name for _, m in mutate.mutants(read_crate(root, root))}, {"m-impl-Set-T-add"})
            (root / "src/lib.rt").write_text("impl<'a, T: Eq> Show for &'a mut Set<T, 4> where T: Ord { fn f() ensures { ⊤ } { g(); } }")
            (root / "src/m.rt").unlink()
            self.assertEqual({m.name for _, m in mutate.mutants(read_crate(root, root))}, {"impl-Show-for-a-mut-Set-T-4-f"})

    def test_public_functions_are_marked(self):
        text = "pub fn f() -> bool ensures { ⊤ } { g() } fn g() -> bool ensures { ⊤ } { h() }"
        with tempfile.TemporaryDirectory() as d:
            root = self.crate(d, text)
            got = {(m.function, m.public) for _, m in mutate.mutants(read_crate(root, root))}
        self.assertEqual(got, {("f", True), ("g", False)})

    def run_with(self, text, *flags, linked=False):
        with tempfile.TemporaryDirectory() as d:
            root = self.crate(d, text)
            if linked:
                (root / "src/lib.rt").rename(Path(d, "shared.rt"))
                (root / "src/lib.rt").symlink_to(Path(d, "shared.rt"))
            Path(d, "MODULE.bazel").touch()
            files = Path(d, "out/x.dev.runfiles/_main/c/src")
            files.mkdir(parents=True)
            (files / "lib.rt").symlink_to(root / "src/lib.rt")
            for path, script in (Path(d, "bazel"), BAZEL.format(root=d)), (Path(d, "out/x.dev"), TRIAL):
                path.write_text(script)
                path.chmod(0o755)
            out = io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
                self.status = mutate.main([str(root), "--bazel", str(Path(d, "bazel")), "--json", *flags])
            self.assertEqual((root / "src/lib.rt").read_text(), text)
            return json.loads(out.getvalue())

    def test_statuses(self):
        got = self.run_with("fn f() ensures { ⊤ } { keep(); drop(a == b); other(); }", "--strict")
        self.assertEqual({m["what"]: m["status"] for m in got["mutants"]}, {
            "the whole body is empty": "refused", "without `keep();`": "refused", "without `drop(a == b);`": "survived",
            "`==` is `!=`": "broken", "without `other();`": "survived"})
        self.assertEqual(self.status, 1)

    def test_source_that_is_a_link(self):
        got = self.run_with("fn f() ensures { ⊤ } { keep(); other(); }", linked=True)
        self.assertEqual([m["status"] for m in got["mutants"]], ["refused", "refused", "survived"])

    def test_function_that_does_not_prove_is_skipped(self):
        got = self.run_with("fn unready() ensures { ⊤ } { keep(); }")
        self.assertEqual((got["mutants"], list(got["unproved"]), self.status), ([], ["unready"], 2))

    def test_timeout(self):
        got = self.run_with("fn f() ensures { ⊤ } { keep(); if a { hang(); } }", "--timeout", "0.5")
        self.assertEqual(got["mutants"], [])
        self.assertEqual(list(got["unproved"].values()), ["timeout"])

    def test_a_stale_proof_does_not_refuse_a_whole_body(self):
        """This trial refuses the new body as long as the old one's answer is there, and needs a lemma for zeros."""
        trial = """#!/bin/sh
if grep -q old_body c/src/lib.rt; then echo 'c passes its trial.'; exit; fi
if grep -q f-loop c/proofs/Lib.antt; then echo ' --> c/proofs/Lib.antt:1:1'; exit 1; fi
if grep -q to_vec c/src/lib.rt; then echo 'c passes its trial.'; exit; fi
if grep -q zeros- c/proofs/Lib.antt && grep -q 'vec!' c/src/lib.rt; then echo 'c passes its trial.'; exit; fi
echo 'error: `f` has goals that its tactic does not prove'; exit 1
"""
        with tempfile.TemporaryDirectory() as d:
            files = {
                "MODULE.bazel": "", "c/BUILD.bazel": 'rattle_library(name = "c")\n',
                "c/src/lib.rt": "pub fn f(x: &[u8]) -> Vec<u8> ensures { specs.P result } { old_body(x) }",
                "c/specs/Lib.antt": "pub P : List ℕ → Type 0\nP _ = ⊤\n",
                "c/proofs/Lib.antt": "mod proofs where\nfrom Rattle.c.crate.needs use f-loop-goal\npub f-loop : f-loop-goal\nf-loop = grind\n"}
            for name, text in files.items():
                Path(d, name).parent.mkdir(parents=True, exist_ok=True)
                Path(d, name).write_text(text)
            for name, text in {"bazel": BAZEL.replace("{root}", d), "out/x.dev": trial}.items():
                Path(d, name).parent.mkdir(exist_ok=True)
                Path(d, name).write_text(text)
                Path(d, name).chmod(0o755)
            for name in files:
                if name.startswith("c/"):
                    place = Path(d, "out/x.dev.runfiles/_main", name)
                    place.parent.mkdir(parents=True, exist_ok=True)
                    place.symlink_to(Path(d, name))
            out = io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
                mutate.main([str(Path(d, "c")), "--bazel", str(Path(d, "bazel")), "--json"])
            got = {m["what"].split("body is ")[1]: (m["status"], m["proof"]) for m in json.loads(out.getvalue())["mutants"]}
            self.assertEqual(got, {
                "Vec::new()": ("refused", ""), "x.to_vec()": ("survived", "without the old body's proofs"),
                "vec![0; x.len()]": ("survived", "with a lemma by induction")})
            for name, text in files.items():
                self.assertEqual(Path(d, name).read_text(), text)


if __name__ == "__main__":
    unittest.main()
