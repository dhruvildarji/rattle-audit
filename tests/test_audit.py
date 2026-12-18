import contextlib, io, json, sys, tempfile, unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parents[1]))
from rattle_audit.__main__ import main

LIB = 'rattle_library(name = "demo", deps = ["@rattle//library/std"])\n'


class Audit(unittest.TestCase):
    def audit(self, files, *flags, sub="."):
        with tempfile.TemporaryDirectory() as d:
            files = {"BUILD.bazel": LIB, **files} if sub == "." else files
            for name, text in files.items():
                path = Path(d, name)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                self.status = main([str(Path(d, sub)), "--json", *[f.replace("ROOT", d) for f in flags]])
            return json.loads(out.getvalue())

    def lib(self, text, specs="", **more):
        files = {"src/lib.rt": text, **more}
        if specs:
            files["specs/Lib.antt"] = specs
        return self.audit(files)[0]

    def checks(self, crate, severity="warning"):
        return [(f["check"], f["name"]) for f in crate["findings"] if f["severity"] == severity]

    def names(self, crate):
        return [e["name"] for e in crate["review"]]

    # Weak contracts

    def test_sort_that_may_lose_the_items(self):
        c = self.lib("#[total]\npub fn sort(v: &mut [u32]) ensures { specs.Sorted v.new } {}")
        self.assertEqual(self.checks(c), [("old-forgotten", "sort")])

    def test_sort_that_keeps_the_items(self):
        c = self.lib("#[total]\npub fn sort(v: &mut [u32]) ensures { specs.Sorted v.new × Perm v.old v.new } {}")
        self.assertEqual(self.checks(c), [])

    def test_whole_reference_covers_old_and_new(self):
        c = self.lib("#[total]\npub fn sort(v: &mut [u32]) ensures { specs.Sorts v } {}")
        self.assertEqual(self.checks(c), [])

    def test_an_equation_for_new_needs_no_old(self):
        c = self.lib("#[total]\npub fn clear(v: &mut Vec<u8>) ensures { v.new ≡ [] } {}")
        self.assertEqual(self.checks(c), [])

    def test_change_that_is_not_described(self):
        c = self.lib("#[total]\npub fn f<'a>(&'a mut self_: T, v: &'a mut Vec<u8>) -> u8 ensures { result ≡ 1 } { 1 }")
        self.assertIn(("change-free", "f"), self.checks(c))

    def test_result_that_is_not_described(self):
        c = self.lib("#[total]\npub fn f(n: u8) -> bool requires { n < 3 } ensures { n < 4 } { true }")
        self.assertEqual(self.checks(c), [("result-free", "f")])

    def test_constant_in_a_pattern(self):
        c = self.lib("const LIMIT: u8 = 9;\n#[total]\npub fn f() -> Option<u8>\n"
                     "    ensures { elim result [ Some LIMIT ↦ ⊤ | _ ↦ ⊥ ] } { None }")
        self.assertEqual(self.checks(c), [("pattern-binds", "f")])

    def test_named_constant_outside_a_pattern_is_fine(self):
        c = self.lib("const LIMIT: u8 = 9;\n#[total]\npub fn f() -> Option<u8> ensures { result ≡ Some types.LIMIT } { None }")
        self.assertEqual(self.checks(c), [])
        self.assertIn("LIMIT", self.names(c))

    def test_other_patterns_that_bind(self):
        for pattern in ("Some n", "Some 1u8", "Some -1", "Some 'a'", "x∷[]", "Some Color::Red"):
            c = self.lib("#[total]\npub fn f(n: u8) -> Option<u8> ensures { elim result [ %s ↦ ⊤ | _ ↦ ⊥ ] } { None }" % pattern)
            self.assertEqual(self.checks(c), [("pattern-binds", "f")], pattern)
        for pattern in ("Some m", "Some 1", "x ∷ []", "Color::Red", "None"):
            c = self.lib("#[total]\npub fn f(n: u8) -> Option<u8> ensures { elim result [ %s ↦ ⊤ | _ ↦ ⊥ ] } { None }" % pattern)
            self.assertEqual(self.checks(c), [], pattern)

    def test_constant_in_a_pattern_of_a_spec(self):
        c = self.lib("const LIMIT: u8 = 9;\n#[total]\npub fn f() -> Option<u8> ensures { specs.Ok_ result } { None }",
                     "abbrev pub Ok_ : Option ℕ → Type 0\nOk_ r = elim r [ Some LIMIT ↦ ⊤ | None ↦ ⊥ ]\n")
        self.assertEqual(self.checks(c), [("pattern-binds", "Ok_")])

    def test_trivial_and_empty(self):
        c = self.lib("#[total]\npub fn f(a: u8) -> u8 ensures { result ≡ result } { a }\n"
                     "#[total]\npub fn g() requires { ⊥ } {}\n"
                     "#[total]\npub fn h(v: &mut u8) requires { v.new < 3 } ensures { v.new ≡ 1 } {}")
        self.assertEqual(self.checks(c), [("trivial", "f"), ("trivial", "g"), ("new-in-requires", "h")])

    def test_io_without_always(self):
        c = self.lib("pub fn f() -> u8 ensures io { result ≡ 1 } { 1 }")
        self.assertEqual(self.checks(c), [("io-without-always", "f")])

    def test_may_not_return(self):
        text = "pub fn f() -> u8 ensures { result ≡ 1 } { loop {} }"
        self.assertEqual(self.checks(self.lib(text), "note"), [("may-not-return", "f")])
        self.assertEqual(self.checks(self.lib("#![total]\n" + text), "note"), [])
        self.assertEqual(self.checks(self.lib("#![total]\n#[partial]\n" + text), "note"), [("may-not-return", "f")])

    # What to review

    def test_definitions_are_followed_and_the_rest_left_out(self):
        c = self.lib("pub fn f() -> u8 ensures { specs.A result } { 1 }\nfn inner() ensures { specs.Z 1 } {}",
                     "pub mod More\npub from Rattle.demo.specs.More use A\nabbrev pub Z : ℕ → Type 0\nZ _ = ⊤\n",
                     **{"specs/More.antt": "-- About B: {\nabbrev pub B : ℕ → Type 0\nB n = n ≡ 1\n\n-- A is B\nabbrev pub A : ℕ → Type 0\nA n = B n\n"})
        self.assertEqual(self.names(c), ["f", "A", "B"])
        self.assertEqual(c["review"][1]["used_by"], "f")
        self.assertNotIn("A is B", c["review"][2]["text"])
        self.assertEqual(c["skipped_contracts"], 1)

    def test_a_name_that_is_not_found_is_reported(self):
        c = self.lib("pub fn f() -> u8 ensures { specs.Gone result × types.LOST ≡ 1 } { 1 }", "abbrev pub A : ℕ\nA = 1\n")
        self.assertEqual([u["name"] for u in c["unresolved"]], ["Rattle.demo.specs.Gone", "Rattle.demo.types.LOST"])

    def test_imports_in_ghost_blocks_and_operators(self):
        c = self.lib("ghost { from Rattle.demo.specs use A as B, ◌≼◌ };\npub fn f() -> u8 ensures { B result × (result ≼ 2) } { 1 }",
                     "abbrev pub A : ℕ → Type 0\nA n = ⊤\npub ◌≼◌ : ℕ → ℕ → Type 0\na ≼ b = ⊤\n")
        self.assertEqual(self.names(c), ["f", "A", "◌≼◌"])

    def test_mutual_blocks_shared_lines_and_operators_with_an_equals_sign(self):
        c = self.lib("pub fn f() -> u8 ensures { specs.Even result × specs.two ≡ specs.P.◌>>=◌ } { 1 }",
                     "mutual\n  pub Even : ℕ → Type 0\n  Even n = Odd n\n\n  pub Odd : ℕ → Type 0\n  Odd n = ⊤\n\n"
                     "pub data N : Type 0 where\n  one two : N\n  more : N → N\n\npub mod P\n",
                     **{"specs/P.antt": "infixl 1 ◌>>=◌\npub ◌>>=◌ : ℕ\na >>= b = 1\n"})
        self.assertEqual((self.names(c), c["unresolved"]), (["f", "Even", "N", "◌>>=◌", "Odd"], []))

    def test_public_surface(self):
        c = self.lib("mod hidden;\nmod shown;\npub use shown::g;\npub(crate) fn k() requires { ⊤ } {}\n"
                     "impl S { pub fn m(&self) requires { ⊤ } {} fn p(&self) requires { ⊤ } {} }\npub struct S;\n"
                     "#[cfg(test)]\nmod tests { pub fn t() requires { ⊤ } {} }",
                     **{"src/hidden.rt": "pub fn h() requires { ⊤ } {}", "src/shown.rt": "pub fn g() requires { ⊤ } {}"})
        self.assertEqual(self.names(c), ["S::m", "shown::g"])

    def test_a_model_and_an_invariant_are_part_of_the_meaning(self):
        c = self.lib("pub struct Even { n: u8, ghost even: { n % 2 ≡ types.ZERO } }\nconst ZERO: u8 = 0;\n"
                     "impl Model for Even { ghost Value = { ℕ }; ghost Even = { λ n. n }; }\n"
                     "#[total]\npub fn new() -> Even ensures { result ≡ 0 } { Even { n: 0 } }")
        self.assertEqual([e["kind"] for e in c["review"]], ["contract", "struct", "impl", "constant"])

    def test_program_is_about_main(self):
        files = {"src/main.rt": "fn f() ensures { ⊤ } {}\nfn main() -> u8 ensures { result ≡ 0 } { 0 }"}
        self.assertEqual(self.names(self.audit(files)[0]), ["main"])
        files = {"src/main.rt": "fn f() -> u8 ensures { result ≡ 1 } {1}\nfn main() {}"}
        c = self.audit(files)[0]
        self.assertEqual(self.names(c), ["f"])
        self.assertEqual(self.checks(c), [("main-promises-nothing", "main")])

    def test_deps(self):
        files = {
            "a/BUILD.bazel": 'rattle_library(name = "a")', "a/src/lib.rt": "pub fn f() ensures { G 1 } {}\nghost { from Rattle.b.specs use G };",
            "b/BUILD.bazel": 'rattle_library(name = "b")', "b/src/lib.rt": "", "b/specs/Lib.antt": "abbrev pub G : ℕ → Type 0\nG _ = ⊤\n"}
        c = self.audit(files, sub="a")[0]
        self.assertEqual((self.names(c), [l["name"] for l in c["libraries"]]), (["f"], ["Rattle.b.specs.G"]))
        c, = self.audit(files, "--deps", "ROOT", sub="a")
        self.assertEqual((self.names(c), c["libraries"]), (["f", "G"], []))

    # What is trusted

    def test_trusted(self):
        c = self.audit({
            "BUILD.bazel": 'rattle_binary(name = "p", proved = False, axioms = ["Prim.Axiom.lem"], unproved = [])\nours(name = "q")',
            "src/main.rt": 'unsafe extern "C" { safe fn now() -> u64; fn put(n: u8) requires { n < 3 }; }\nfn main() {}',
            "proofs/Lib.antt": "axiom cheat : ⊥\n\npub x : ℕ\nx = ?later\n"})[0]
        self.assertEqual([t["what"] for t in c["trusted"]],
                         ["proved = False", "axioms = ['Prim.Axiom.lem']", "ours(..)", "now", "put", "cheat", "hole"])

    def test_no_build_file_is_said(self):
        c = self.audit({"a/src/lib.rt": ""}, sub="a")[0]
        self.assertEqual(c["trusted"][0]["what"], "unknown build")

    # Reading

    def test_text_that_looks_like_code(self):
        c = self.lib('// fn a() ensures { x }\n/* /* fn b() */ requires { */\npub fn f<\'a>(c: &\'a str) -> char\n'
                     '    ensures said { result ≡ 1 -- } not the end\n    }\n{ let _ = ("fn g() requires {", r#"}"#, \'{\', b\'}\'); \'x\' }\n'
                     "pub fn after() requires { ⊤ } {}")
        self.assertEqual(self.names(c), ["f", "after"])

    def test_generics_and_function_types(self):
        c = self.lib("#[total]\npub fn f<F: Fn(u8) -> Option<u8>, const N: usize>(g: F, a: [u8; { N }], v: &mut Vec<(u8, u8)>) -> Result<u8, E>\n"
                     "where F: Copy ensures { (result ≡ 1) × (v.new ≡ v.old) } {}")
        self.assertEqual((self.names(c), self.checks(c)), (["f"], []))

    def test_unreadable_file_is_reported(self):
        c, = self.audit({"src/lib.rt": "pub fn f() ensures { x "}, "--strict")
        self.assertEqual((len(c["unreadable"]), self.status), (1, 1))

    def test_strict_and_ignore(self):
        files = {"src/lib.rt": "pub fn f() -> u8 ensures io { result ≡ 1 } { 1 }"}
        self.audit(files); self.assertEqual(self.status, 0)
        self.audit(files, "--strict"); self.assertEqual(self.status, 1)
        self.audit(files, "--strict", "--ignore", "io-without-always"); self.assertEqual(self.status, 0)


if __name__ == "__main__":
    unittest.main()
