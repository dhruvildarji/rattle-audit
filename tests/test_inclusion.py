import contextlib, io, json, sys, tempfile, unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parents[1]))
from rattle_audit import inclusion, source
from rattle_audit.__main__ import main
from rattle_audit.compare import marks
from rattle_audit.project import Crate

BAZEL = """#!/bin/sh
case "$1" in
  info) echo {root}/out;;
  cquery) echo x.dev;;
esac
"""
# Stands in for Rattle's trial. It refuses a twin whose file says `loss`, and knows no function `odd`.
TRIAL = """#!/bin/sh
case "$*" in
  *rattle_old_odd*) echo 'error: mismatched types'; exit 1;;
  *rattle_old_*) grep -q 'fn rattle_old_' c/src/lib.rt || exit 1
    if grep -q loss c/src/lib.rt; then
      echo 'error: `rattle_old_f` has goals that its tactic does not prove'
      echo '  -- the goal fails, at `known.args.n` = `1`, `known.f.result` = `7`'; exit 1; fi;;
  *) if grep -q unready c/src/lib.rt; then echo 'error: no'; exit 1; fi;;
esac
echo 'c passes its trial.'
"""


class Inclusion(unittest.TestCase):
    def ask(self, old, new, specs=("", "")):
        with tempfile.TemporaryDirectory() as d:
            files = {"MODULE.bazel": "", "bazel": BAZEL.replace("{root}", d), "out/x.dev": TRIAL}
            for at, text, spec in (("was/c", old, specs[0]), ("c", new, specs[1])):
                files |= {f"{at}/BUILD.bazel": 'rattle_library(name = "c")\n', f"{at}/src/lib.rt": text, f"{at}/specs/Lib.antt": spec}
            files["out/x.dev.runfiles/_main/c/src/lib.rt"] = new
            for name, text in files.items():
                Path(d, name).parent.mkdir(parents=True, exist_ok=True)
                Path(d, name).write_text(text)
            for name in ("bazel", "out/x.dev"):
                Path(d, name).chmod(0o755)
            out = io.StringIO()
            args = [str(Path(d, "c")), "--against", str(Path(d, "was/c")), "--prove", "--strict", "--bazel", str(Path(d, "bazel"))]
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
                self.status = main([*args, "--json"])
                found = json.loads(out.getvalue())[0]["contracts"][0]
                main(args)  # printing works too
            self.assertEqual(Path(d, "c/src/lib.rt").read_text(), new)
            return found["verdict"], found["proved"], found["detail"]

    def test_covered(self):
        self.assertEqual(self.ask("pub fn f(n: u8) ensures { A } {}", "pub fn f(n: u8) ensures { B } {}"), ("reworded", "covered", ""))
        self.assertEqual(self.status, 0)

    def test_open(self):
        self.assertEqual(self.ask("pub fn f(n: u8) ensures { A } {}", "pub fn f(n: u8) ensures { B } { loss }"), ("changed", "open", "n = 1"))
        self.assertEqual(self.status, 1)

    def test_unchecked(self):
        for old, new, why in (
            ("pub fn odd(n: u8) ensures { A } {}", "pub fn odd(n: u8) ensures { B } {}", "mismatched types"),
            ("pub fn f() ensures { A } {}", "pub fn f() ensures { B } { unready }", "doesn't prove as it is"),
            ("pub fn f((a, b): (u8, u8)) ensures { A } {}", "pub fn f((a, b): (u8, u8)) ensures { B } {}", "patterns"),
            ("pub fn f() ensures { A } canceled { C } {}", "pub fn f() ensures { B } canceled { C } {}", "more than"),
        ):
            verdict, proved, detail = self.ask(old, new)
            self.assertEqual((verdict, proved, self.status), ("changed", "unchecked", 1))
            self.assertIn(why, detail)

    def test_a_changed_meaning_is_never_covered(self):
        code = "pub fn f(n: u8) ensures { %s } {}"
        small = "abbrev pub Small : ℕ → Type 0\nSmall n = Less n\n\nabbrev pub Less : ℕ → Type 0\nLess n = n < %d\n"
        old, new = code % "specs.Small n", code % "specs.Small n × A"
        self.assertEqual(self.ask(code % "specs.Small n × A", code % "specs.Small n", (small % 3, small % 3))[0], "reworded")
        for specs in ((small % 3, small % 4), (small % 3, "")):
            verdict, proved, detail = self.ask(code % "specs.Small n × A", code % "specs.Small n", specs)
            self.assertEqual((verdict, proved), ("weaker", "unchecked"), detail)
        # The name of the function may be the definition's, and an import may bring another one.
        self.assertEqual(self.ask(code.replace("fn f", "fn Less") % "specs.Small n × A", code.replace("fn f", "fn Less") % "A", (small % 3, small % 4))[1], "unchecked")
        ghost = "ghost { from %s use P };\n" + code
        self.assertEqual(self.ask(ghost % ("a.A", "P n × A"), ghost % ("b.B", "P n"))[1], "unchecked")
        use = "use crate::%s::S;\npub fn f(s: S) ensures { %s } {}"
        self.assertEqual(self.ask(use % ("a", "A"), use % ("b", "B"))[1], "unchecked")
        types = "pub struct S { a: T } type T = u%d;\npub fn f(s: S) ensures { %s } {}"
        self.assertEqual(self.ask(types % (8, "s.a ≡ 1"), types % (8, "1 ≡ s.a"))[1], "covered")
        self.assertEqual(self.ask(types % (8, "s.a ≡ 1"), types % (16, "1 ≡ s.a"))[1], "unchecked")

    def test_wrapper(self):
        def twin(text, root=()):
            f = source.parse(text, "").functions[0]
            return inclusion.wrapper(f, f, set(root), marks(f, Crate("", Path(), "", False, [])))[0]

        self.assertEqual(twin("#[total] pub fn f<T>(v: &mut [T], n: u8) -> u8 where T: Copy requires { A } ensures b { B } { 1 }"),
                         "#[total]\nfn rattle_old_f<T>(v: &mut [T], n: u8) -> u8 where T: Copy requires { A } ensures b { B }\n{\n    f(v, n)\n}")
        self.assertIn("{\n    self.g(n)\n}", twin("impl S { fn g(&mut self, n: u8) ensures { A } {} }"))
        self.assertIn("{\n    Self::g(n)\n}", twin("impl S { fn g(n: u8) ensures { A } {} }"))
        self.assertIn("unsafe fn rattle_old_f() ensures { A }\n{\n    unsafe { f() }", twin("unsafe fn f() ensures { A } {}"))
        self.assertTrue(twin("fn f() ensures { A } {}", ["total"]).startswith("#[partial]\n"))
        self.assertIsNone(twin("impl T for S { fn g(&self) ensures { A } {} }"))


if __name__ == "__main__":
    unittest.main()
