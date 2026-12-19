# rattle-audit

A proof shows that [Rattle](https://github.com/anthropics/rattle) code meets its contract. It can't show that the contract asks for the right thing. `rattle-audit` lists what a person still has to read, and flags contracts that may say less than they seem to. `rattle-mutate` breaks the code on purpose, and shows which wrong versions the contract still allows.

Unofficial, and not affiliated with Anthropic. Written against Rattle's commit `3237c1496`.

```sh
./rattle-audit demo                                  # a crate, or a folder of crates
./rattle-audit CRATE --deps RATTLE/rattle/library    # follow definitions into the standard library too
./rattle-audit CRATE --full                          # print the text to read, and not only where it is
./rattle-audit CRATE --strict                        # for CI: exit with 1 on a warning
./rattle-audit CRATE --against main                  # what a change does to the promises
./rattle-audit CRATE --against main --prove          # and have Rattle judge the reworded ones
```

`--all` adds internal functions, `--notes` lists the notes, `--ignore CHECK` leaves out a check, and `--json` is for programs. It needs Python 3.10 or later and nothing else. Without `--prove` it only reads files, and needs no Rattle compiler, unlike [`rattle-mutate`](#breaking-code-on-purpose).

## What it prints

- **Review**: the public contracts and every definition, constant, invariant and model that they cite. For a program whose `main` has a contract, that is `main`'s alone. Internal contracts are left out, since the proofs check them against their callers.
- **Trusted without proof**: foreign functions, axioms, `proved = False`, `unproved` modules, and build macros that it can't see into.
- **Warnings and notes**: run `./rattle-audit demo` to see some. Several come from the list of misleading contracts in Rattle's `docs/THREAT_MODEL_DETAILS.md`, which the compiler accepts with no warning.

## Comparing two versions

`--against OLD` compares the files on disk with a git commit, branch or tag, or with another folder. It reports

- **weaker** contracts: a claim that an `ensures` lost, a `requires` that asks for more, a lost `#[total]`
- **changed** ones, where text can't show the direction
- **new meaning**: a definition, constant, invariant or model that changed beneath contracts whose own text didn't, and the contracts that rest on it
- what is newly trusted without proof, and new warnings

Moving code, renaming a clause, reordering claims and editing comments or bodies are no change. With `--strict` it exits with 1 if a person should look, and contracts that only got stronger pass. It sees a change in another crate's definitions only if that crate is in the folder that it compares, since `--deps` gives both sides the same files.

### Asking Rattle about a reworded contract

Text can't tell whether `2 * n` promises as much as `n + n`. With `--prove`, Rattle can. A caller is proved from the contract of what it calls, and never from its body. So the tool writes a function that has the old contract and only calls the new function, as here for `f`:

```rattle
fn rattle_old_f(n: u8) -> u32 ensures { result ≡ 2 * n } { f(n) }
```

| It says | That means |
|---|---|
| **reworded** | Rattle proves it. The new contract covers the old one, and `--strict` lets it pass. |
| **can't show that the old contract still holds** | Something may be lost, or only a proof is missing. If the solver suggests values, try them, since it may lack a fact. |
| **not checked** | There was no question to ask, and it says why. |

- It needs Bazel, a built Rattle compiler and new code that proves. Like `rattle-mutate`, it works on a copy and runs the trial, which is no verdict.
- It doesn't ask if a definition, type or import that the old contract rests on changed too, since the old text may mean something else now. It can't see such a change in a library that it doesn't compare.
- It skips methods of trait impls.
- A claim that follows only by induction gets "can't show", as when Base64's `length` is dropped but its exact spec stays.

### On GitHub

This checks each pull request, and fails if a person should look at a change to a promise. It needs no Rattle compiler.

```yaml
on: pull_request
permissions:
  contents: read
jobs:
  contracts:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v5
        with:
          fetch-depth: 0
      - uses: dhruvildarji/rattle-audit@main
        with:
          path: .           # a crate, or a folder of crates
          strict: "true"    # "false" only reports
```

The report is in the job's summary. A pull request's author can change the workflow itself, so protect that file too.

## Breaking code on purpose

`rattle-mutate` changes one thing at a time in each function that has an `ensures`: it swaps an operator, changes a number, negates an `if`, or deletes a statement. It also tries whole bodies that do no work, which return a constant, give an argument back, or fill a list with zeros. Then it asks Rattle to prove the result. If that works, the contract allows the wrong code too.

```sh
./rattle-mutate CRATE                    # a crate in a Bazel module that uses Rattle
./rattle-mutate CRATE --list             # only list the changes, which needs no Bazel
./rattle-mutate CRATE --function m::f    # only functions whose path starts so
```

It needs Bazel and a built Rattle compiler. On `demo` it takes seconds, and finds that `sort` may fill the slice with zeros:

```
SURVIVED: the contract allows each of these bodies too
    sort  src/lib.rt:14  the whole body is items.fill(0);  (with a lemma by induction)
    cap  src/lib.rt:21  the whole body is Some(n)
    cap  src/lib.rt:22  `if n < LIMIT` is negated
    cap  src/lib.rt:22  `<` is `<=`
    contains  src/lib.rt:28  the whole body is true
    contains  src/lib.rt:28  the whole body is false
```

- **A survivor isn't always a problem.** The change may make no difference, as with `<=` in `cap`, or the contract may leave that choice open on purpose. Survivors in internal functions come last, since the proofs check whether their contracts are enough for their callers.
- **It writes some proofs itself.** The crate's proofs speak of the old body, so they can refuse a new one that meets the contract. For a whole new body, it tries again without the function's own answers and invariants. For zeros, it also tries to prove by induction that each spec holds of a list of zeros. Rattle checks all of this, so a wrong guess can't make a body survive. `(...)` after a survivor says what it needed.
- **A refused change still doesn't show that the contract is strong.** It may need a proof that the tool doesn't think of, above all if it has a loop.
- It tries a change with the crate's own proofs and `NAME.dev`, which is a trial and no verdict. To be sure of a survivor, build it, with the same changes to the proofs.
- It skips functions without an `ensures` of their own, such as an impl's methods that get theirs from the trait, and those that don't prove to begin with.
- It works on a copy, and never edits your files.

[SURVEY.md](SURVEY.md) has what it found in Rattle's own examples, such as a proved compressor that no longer compresses.

## What `rattle-audit` can't do

- **It doesn't prove or build anything,** except with `--prove`. A clean report doesn't mean that the proofs pass.
- **A warning is a hint.** `old-forgotten` is wrong for a function that only fills an output buffer, for example.
- **No warning doesn't mean that a contract is right.** It covers a few of the documented traps.
- **"Stronger" and "weaker" go by text.** It splits `A × B` into claims and doesn't know what they mean, so a claim that is stated another way is `changed`, unless `--prove` settles it.
- **It reads text, and doesn't resolve names as the compiler does.** It doesn't expand macros, evaluate `cfg`, or read build macros. It says which names it couldn't find.
- **It isn't for hostile code,** which can hide things from it.

## Tests

```sh
python3 -m unittest discover tests
python3 tests/sweep.py RATTLE/rattle    # parses each file there, and compares the number of clauses with a plain count
```
