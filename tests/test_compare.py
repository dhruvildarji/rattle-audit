import contextlib, io, json, subprocess, sys, tempfile, unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parents[1]))
from rattle_audit.__main__ import main
from rattle_audit.compare import claims

BUILD = {"BUILD.bazel": 'rattle_library(name = "demo")\n'}


def write(folder, files):
    for name, text in files.items():
        path = Path(folder, name)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)


def run(*args):
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        status = main([str(a) for a in args])
    return status, out.getvalue(), err.getvalue()


class Compare(unittest.TestCase):
    def both(self, old, new, *flags):
        old, new = ({"src/lib.rt": v} if isinstance(v, str) else v for v in (old, new))
        with tempfile.TemporaryDirectory() as d:
            write(Path(d, "old"), {**BUILD, **old})
            write(Path(d, "new"), {**BUILD, **new})
            self.status, out, _ = run(Path(d, "new"), "--against", Path(d, "old"), "--json", "--strict", *flags)
            self.assertIn("\n", run(Path(d, "new"), "--against", Path(d, "old"))[1])  # printing works too
        return json.loads(out)[0]

    def verdict(self, old, new):
        c = self.both(old, new)
        return c["contracts"][0]["verdict"] if c["contracts"] else None

    def clause(self, old, new):
        f = "#[total]\npub fn f(v: &mut Vec<u8>, n: u8) -> u8 %s { 1 }"
        return self.verdict(f % old, f % new)

    def test_claims(self):
        self.assertEqual(claims("(a ≡ b) × Sorted  c × ⊤ -- why"), {"a ≡ b", "Sorted c"})
        self.assertEqual(claims("((a × b) × c)"), {"a", "b", "c"})
        for whole in ("a → b × c", "a × b ⊎ c", "(n : ℕ) × (n < 3)", "let x = a in x × b"):
            self.assertEqual(len(claims(whole)), 1, whole)

    def test_ensures(self):
        self.assertEqual(self.clause("ensures { A × B }", "ensures { A }"), "weaker")
        self.assertEqual(self.clause("ensures { A }", "ensures { A } ensures more { B }"), "stronger")
        self.assertEqual(self.clause("ensures { A }", "ensures { B }"), "changed")
        self.assertEqual(self.clause("ensures { A }", "ensures { ⊤ }"), "weaker")
        self.assertEqual(self.clause("ensures { A → B }", "ensures { C → B }"), "changed")

    def test_requires_goes_the_other_way(self):
        self.assertEqual(self.clause("requires { A }", "requires { A × B }"), "weaker")
        self.assertEqual(self.clause("requires { A } ensures { C }", "ensures { C }"), "stronger")

    def test_a_loss_outweighs_a_gain(self):
        self.assertEqual(self.clause("ensures { A }", "requires { R } ensures { A × B }"), "weaker")

    def test_layout_names_order_and_comments_are_no_change(self):
        c = self.both("pub fn f() ensures { A × B } {}", "// moved\n\npub fn f()\n    ensures b { B -- note\n }\n    ensures a { (A) }\n{ go() }")
        self.assertEqual((c["contracts"], c["needs_review"], self.status), ([], False, 0))

    def test_marks(self):
        f = "pub fn f() -> u8 ensures { result ≡ 1 } { 1 }"
        self.assertEqual(self.verdict("#[total]\n" + f, f), "weaker")
        self.assertEqual(self.verdict("#[total]\n" + f, "#[never_panics]\n" + f), "weaker")
        self.assertEqual(self.verdict("#[total]\n" + f, "#![total]\n" + f), None)
        self.assertEqual(self.verdict("#![total]\n" + f, "#![total]\n#[partial]\n" + f), "weaker")
        self.assertEqual(self.verdict(f, "#[unconfined]\n" + f), "weaker")
        self.assertEqual(self.verdict(f, "#[total]\n" + f), "stronger")

    def test_a_definition_that_changes_under_a_contract(self):
        files = lambda body: {"src/lib.rt": "pub fn f() -> u8 ensures { specs.A result } { 1 }\npub fn g() ensures { 1 ≡ 1 } {}",
                              "specs/Lib.antt": f"abbrev pub B : ℕ → Type 0\nB n = {body}\n\nabbrev pub A : ℕ → Type 0\nA n = B n\n"}
        c = self.both(files("n ≡ 1"), files("⊤"))
        self.assertEqual([(m["name"], m["affects"]) for m in c["meanings"]], [("B", ["f"])])
        self.assertEqual((c["contracts"], self.status), ([], 1))
        self.assertFalse(self.both(files("n ≡ 1"), files("n  ≡ 1 -- one"))["needs_review"])

    def test_a_constant_or_invariant_that_changes(self):
        text = "const MAX: u8 = %s;\npub struct S { n: u8, ghost ok: { %s } }\npub fn f(s: S) -> u8 ensures { result ≤ types.MAX } { 1 }"
        c = self.both(text % (3, "n < 3"), text % (9, "⊤"))
        self.assertEqual([m["name"] for m in c["meanings"]], ["MAX", "S"])

    def test_an_import_that_now_means_another_definition(self):
        files = lambda name: {"src/lib.rt": "ghost { from Rattle.demo.specs use %s as Good };\npub fn f() -> u8 ensures { Good result } { 1 }" % name,
                              "specs/Lib.antt": "abbrev pub A : ℕ → Type 0\nA n = n ≡ 1\n\nabbrev pub B : ℕ → Type 0\nB n = ⊤\n"}
        c = self.both(files("A"), files("B"))
        self.assertEqual([x["what"] for x in c["cites"]], ["definition A", "definition B"])
        self.assertTrue(c["needs_review"])

    def test_trust(self):
        lib = 'unsafe extern "C" { safe fn now() -> u64 %s; }'
        c = self.both(lib % "", {"src/lib.rt": lib % "ensures { result < 5 }", "BUILD.bazel": 'rattle_library(name = "demo", proved = False)'})
        self.assertEqual([t["what"] for t in c["trust"]], ["proved = False", "now"])
        self.assertFalse(self.both(lib % "", "\n\n" + lib % "")["needs_review"])

    def test_surface(self):
        c = self.both("pub fn f() ensures { A } {}\npub fn g() ensures { A } {}", "fn f() ensures { A } {}\npub fn h() ensures { A } {}")
        self.assertEqual([x["what"] for x in c["removed"]], ["f", "g"])
        self.assertEqual([x["what"] for x in c["added"]], ["h"])

    def test_main_that_stops_promising(self):
        c = self.both({"src/main.rt": "fn main() -> u8 ensures { result ≡ 0 } { 0 }"}, {"src/main.rt": "fn main() -> u8 { 0 }"})
        self.assertEqual(c["contracts"][0]["verdict"], "weaker")
        self.assertEqual([w["check"] for w in c["warnings"]], ["main-promises-nothing"])

    def test_unreadable(self):
        c = self.both("pub fn f() ensures { A } {}", "pub fn f() ensures { A ")
        self.assertEqual((len(c["unreadable"]), self.status), (1, 1))

    def test_git(self):
        with tempfile.TemporaryDirectory() as d:
            def git(*a):
                subprocess.run(["git", "-C", d, "-c", "user.name=t", "-c", "user.email=t@example.invalid", *a], check=True, capture_output=True)
            git("init", "-q")
            write(d, {"c/BUILD.bazel": BUILD["BUILD.bazel"], "c/src/lib.rt": "pub fn f() ensures { A × B } {}"})
            git("add", "."); git("commit", "-qm", "one")
            write(d, {"c/src/lib.rt": "pub fn f() ensures { A } {}"})
            for path in (d, Path(d, "c")):
                status, out, err = run(path, "--against", "HEAD", "--strict", "--json")
                self.assertEqual((status, json.loads(out)[0]["contracts"][0]["verdict"]), (1, "weaker"), err)
            self.assertEqual(list(Path(d, ".git").glob("rattle-audit-*")), [])
            for bad in ("nope", "--output=x"):
                status, _, err = run(path, f"--against={bad}")
                self.assertEqual(status, 2)
                self.assertIn("neither a folder nor a commit", err)


if __name__ == "__main__":
    unittest.main()
