# rattle-audit

A proof shows that [Rattle](https://github.com/anthropics/rattle) code meets its contract. It can't show that the contract asks for the right thing. This tool lists what a person still has to read, and flags contracts that may say less than they seem to.

Unofficial, and not affiliated with Anthropic. Written against Rattle's commit `3237c1496`.

```sh
./rattle-audit demo                                  # a crate, or a folder of crates
./rattle-audit CRATE --deps RATTLE/rattle/library    # follow definitions into the standard library too
./rattle-audit CRATE --full                          # print the text to read, and not only where it is
./rattle-audit CRATE --strict                        # for CI: exit with 1 on a warning
./rattle-audit CRATE --against main                  # what a change does to the promises
```

`--all` adds internal functions, `--notes` lists the notes, `--ignore CHECK` leaves out a check, and `--json` is for programs. It needs Python 3.10 or later and nothing else. It only reads files, and needs no Rattle compiler.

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

## What it can't do

- **It doesn't prove or build anything.** A clean report doesn't mean that the proofs pass.
- **A warning is a hint.** `old-forgotten` is wrong for a function that only fills an output buffer, for example.
- **No warning doesn't mean that a contract is right.** It covers a few of the documented traps.
- **"Stronger" and "weaker" go by text.** It splits `A × B` into claims and doesn't know what they mean, so a claim that is stated another way is `changed`.
- **It reads text, and doesn't resolve names as the compiler does.** It doesn't expand macros, evaluate `cfg`, or read build macros. It says which names it couldn't find.
- **It isn't for hostile code,** which can hide things from it.

## Tests

```sh
python3 -m unittest discover tests
python3 tests/sweep.py RATTLE/rattle    # parses each file there, and compares the number of clauses with a plain count
```
