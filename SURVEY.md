# What Rattle's own examples leave open

On 18 December 2026, we ran `rattle-mutate` on the programs in `rattle/examples`, `rattle/tests/programs` and `rattle/tests/first_programs`, at Rattle's commit `3237c1496`. It made 7,680 small changes to 127 crates, and asked Rattle to prove each one.

| | Crates | Refused | Survived | of those, in public contracts | Didn't compile |
|---|---|---|---|---|---|
| `zlib` | 14 | 3,105 | 959 | 81 | 30 |
| `ray_tracer` | 8 | 1,550 | 159 | 21 | 45 |
| `exprc` | 1 | 183 | 6 | 0 | 8 |
| Other examples | 2 | 28 | 0 | 0 | 0 |
| Small test programs | 102 | 1,042 | 500 | 439 | 65 |
| **All** | **127** | **5,908** | **1,624** | **541** | **148** |

**We found no bug in Rattle or in these programs.** A survivor is wrong or different code that the contract allows. We read only some of them, and those that we read were harmless, or left open on purpose or by a stated assumption. A high count isn't a bad grade: many small programs are tests, whose numbers are arbitrary.

We confirmed the two results below with a full `bazel build`. The others passed only the prover's trial.

## A proved compressor doesn't have to compress

Most of `zlib`'s survivors are in the search for repeated text. The contract of `compress` says that its output decodes to the input and stays below a bound. The bound is the size of storing the data as it is, so nothing says that the output is smaller.

So we deleted the compression from `deflate`, which leaves this body:

```rattle
store(data, out)
```

Rattle proves the whole program. We ran it on the numbers from 1 to 200,000, one on each line:

| | Bytes |
|---|---|
| Input | 1,288,895 |
| Output of the original | 357,726 |
| Output without compression | 1,289,001 |

Both outputs decompress to the input, with the proved `decompress` and with Python's `zlib`. The contract is right about correctness. How well it compresses is a matter for benchmarks, which that example has.

## An error path that no theorem covers

The programs that `exprc` generates exit with 1 if a write fails. If we change that to 0, which reports success, the proof still passes. The example's README says why: the theorem assumes that writes to standard output never fail.

## Promises in one direction

Many helpers promise only what their callers need. In the ray tracer, `is_inside` promises that if it returns `false`, the point is outside. Always returning `true` meets that. It's harmless inside a crate, since the callers are proved from the same contract, but it's worth a look in a public function.

## Limits

- A refused change doesn't show that a contract is strong. Its proof may only be missing.
- The numbers are from commit `a50eec6` of this tool. It has since learned to try more bodies that do no work, and to write some missing proofs, so it would find more survivors now.
- Three crates are left out: `assuming` and `quadratic/solve`, whose `.dev` target didn't build, and `reports`, which has no one rule to pick. So are functions without an `ensures` of their own.
- "Public" is `rattle-audit`'s reading of which contracts a person has to read. For a program whose `main` has a contract, that is `main` alone.
