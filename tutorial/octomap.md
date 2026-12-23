# Tutorial 2: Combining automatic and handwritten proofs with OctoMap

In [Tutorial 1](gstreamer.md), we asked an AI coding agent to optimize GStreamer and prove the rewrite with NoCompiler. Sometimes a correct optimization involves a mathematical identity that the automatic checker cannot establish on its own. In this tutorial, we will ask an AI agent to supply that missing proof in Lean 4 and combine it with NoCompiler's automatic proof.

Our example is OctoMap, a library used in robotics to represent three-dimensional space. Its map divides space into cubes, each of which can have up to eight smaller cubes (children). A colored map needs to calculate the average color of those children. We will optimize the AArch64 function `ColorOcTreeNode::getAverageChildColor` that performs this calculation.

You can follow the exercise without knowing Lean or assembly beforehand. We will use the assembly extracted from the real library, which is included in the benchmark.

## 1. Prepare the tools and example

If you have already completed Tutorial 1, you can use the same NoCompiler installation and repository. Otherwise, install it using the official installer:

```sh
curl -fsSL https://nocompiler.dev/install.sh | sh
```

Follow any PATH instructions from the installer. You also need Git, Clang with AArch64 assembly support, `ld.lld`, and an AI coding agent that can run terminal commands.

Clone the repository (if you already have it, enter that directory instead):

```sh
git clone https://github.com/nocompiler-dev/NoCompiler.git
cd NoCompiler
```

Run the following commands from the repository root:

```sh
export OCTO_BENCH="$PWD/benchmarks/optimization/octomap"
nocompiler --version
ls "$OCTO_BENCH/orig/getAverageChildColor.s"
```

The `.s` file contains the compiler-generated assembly for the function. Building OctoMap is optional for this exercise.

## 2. Ask the AI to optimize average color calculation

Each color has three components (red, green and blue), each between 0 and 255. OctoMap adds these components across the children whose colors are set, then divides each sum by the number of such children, `c`. For example, averaging `(10, 20, 30)`, `(20, 30, 40)` and `(30, 40, 50)` gives `(20, 30, 40)`.

The original assembly uses three integer division instructions. These can be relatively expensive for a CPU, and all three have the same divisor. Can the AI find a way to share the calculation?

Start your AI agent in the repository directory, for example with `codex` if you have installed Codex, and paste this prompt:

> Use NoCompiler to optimize `benchmarks/optimization/octomap/orig/getAverageChildColor.s` for AArch64. Look for ways to reduce the cost of computing the average RGB color, preserving the original function's behavior, including when no child has a color. Write your own assembly candidate and prepare its relational certificate (a description of how the two executions correspond), using automatic inference or writing it yourself. Use `nocompiler equiv prove` to prove equivalence. If the checker leaves an undecided mathematical condition, export the goal, explain it in plain language, write a Lean 4 proof of it, and supply that proof with `--lemmas`. Keep the original file intact, introduce no additional input preconditions, and report the final proof status, scope, assumptions, and estimated performance if available. Refer to `docs/reference/cli.md` and `docs/implementation/relational-checker.md` for the workflow.

The agent can prepare the assembly, certificate and Lean proof files, run NoCompiler and revise its work. In the following sections we will reproduce a candidate from the existing OctoMap benchmark, so you can compare it with what your agent discovers.

## 3. Understand the proposed optimization

The benchmark's [original assembly](../benchmarks/optimization/octomap/orig/getAverageChildColor.s) ends the calculation with three divisions. `w9`, `w8` and `w10` contain the red, green and blue sums, and `w11` contains the count `c`. A register is a small storage location inside the CPU.

```asm
udiv w9, w9, w11
udiv w12, w8, w11
udiv w8, w10, w11
```

`udiv` performs unsigned integer division, discarding the fractional part. The [optimized candidate](../benchmarks/optimization/octomap/candidates/getAverageChildColor_v5.s) computes a shared multiplier `m` once, then uses multiplication and a bit shift to calculate each average.

```text
m = floor((65535 + c) / c)
red   = floor((r * m) / 65536)
green = floor((g * m) / 65536)
blue  = floor((b * m) / 65536)
```

For example, with `c = 3` and `r = 61`, ordinary integer division gives 20. The multiplier is 21846, and `floor(61 * 21846 / 65536)` is also 20. In assembly, `lsr #16` divides a nonnegative integer by 65536 and discards the remainder.

```asm
mov w14, #65535
add w14, w14, w11
udiv w14, w14, w11
mul w9, w9, w14
mul w12, w8, w14
mul w8, w10, w14
lsr w9, w9, #16
lsr w12, w12, #16
lsr w8, w8, #16
```

The new calculation uses one division instead of three. It is exact for the range used in the candidate: `1 <= c <= 8` and each unsigned sum is below 8192. In normal use a sum is at most `8 * 255 = 2040`. The candidate explicitly checks the range before using the new calculation and falls back to the three original divisions otherwise. The case with no colored children has its own return path. These checks allow the proof to proceed without adding input preconditions. The complete candidate also simplifies the child checks and fits in the same 608-byte function region.

## 4. Find the condition that needs a handwritten proof

NoCompiler uses a relational certificate to describe which values should agree at corresponding points in both functions. The benchmark includes [the certificate](../benchmarks/optimization/octomap/certs/getAverageChildColor_v5.cert); it relates the running sums and child count at points between the child checks.

Try proving the optimized candidate with that certificate and without supplying a Lean lemma yet:

```sh
nocompiler equiv prove \
  "$OCTO_BENCH/orig/getAverageChildColor.s" \
  "$OCTO_BENCH/candidates/getAverageChildColor_v5.s" \
  --target aarch64 --strategy path --infer rust \
  --cert "$OCTO_BENCH/certs/getAverageChildColor_v5.cert" \
  --goal-secs 60 --goal-rounds 1 --keep octomap-open-proof
```

`--goal-secs` sets how long the checker tries to decide a condition before reporting it for a handwritten proof. `--goal-rounds` allows checking to continue under a provisional assumption of such a condition, and `--keep` saves the generated artifacts. In the recorded benchmark, one condition remained undecided. Look for the generated `goals.lem` (you can locate it with `find octomap-open-proof -name goals.lem`). Depending on the NoCompiler version and proof search, the automatic checker may resolve more conditions.

An undecided condition is a mathematical claim that still needs a proof. The claim here is that, when the candidate takes its fast path, the two functions return the same packed RGB value. The essential mathematical identity is:

```text
floor(x / c) = floor(x * floor((65535 + c) / c) / 65536)
```

for `1 <= c <= 8` and `0 <= x < 8192`. The actual goal also accounts for machine arithmetic and the way the three results are packed into a return value. An undecided goal does not establish equivalence. The final theorem requires that goal to be proved.

## 5. Ask the AI to write a Lean proof

Lean 4 is a language and system for mathematical proofs. A handwritten proof is an explicitly supplied proof of a particular claim, and an AI agent can write it for us. For this example, ask the agent:

> Read the undecided goal from `octomap-open-proof` and explain it. Write a Lean 4 theorem proving the exact generated goal. Use the fast-path guard to derive that the divisor is one of 1 through 8, then split into those eight cases. Try Lean's `bv_decide` tactic to prove each fixed-width integer case. Create a `.lem` file referencing your theorem, without using `sorry` or adding assumptions, and rerun the equivalence proof with `--lemmas` until the theorem is established or report the precise blocker.

The existing benchmark contains a completed proof in [ColorDivNormalized.lean](../benchmarks/optimization/octomap/lean/ColorDivNormalized.lean). Its theorem is named `colour_div`. It first extracts the bounds from the candidate's actual branch conditions, then splits into eight possible divisors. The proof ends with a Lean tactic called `bv_decide`, which establishes finite-width bit-vector identities. A bit vector models a CPU integer register, including its fixed width and overflow behavior.

The `.lem` file [colour_v5_normalized.lem](../benchmarks/optimization/octomap/lean/colour_v5_normalized.lem) contains the exact generated condition and tells NoCompiler which Lean theorem proves it:

```text
(proof lean ColorDivNormalized.lean colour_div)
```

The `.rel`/`.cert` certificate describes the correspondence between executions. The `.lem` file connects an undecided proof obligation to an explicitly supplied Lean proof. NoCompiler checks that the theorem proves that obligation before using it in the final proof.

## 6. Combine the proofs

You can reproduce the benchmark proof using the prepared certificate and Lean lemma:

```sh
nocompiler equiv prove \
  "$OCTO_BENCH/orig/getAverageChildColor.s" \
  "$OCTO_BENCH/candidates/getAverageChildColor_v5.s" \
  --target aarch64 --strategy path --infer rust \
  --cert "$OCTO_BENCH/certs/getAverageChildColor_v5.cert" \
  --lemmas "$OCTO_BENCH/lean/colour_v5_normalized.lem" \
  --keep octomap-complete-proof
```

A successful run reports `proved`, and `echo $?` immediately after the command prints `0`. This assembly proof was reproduced using NoCompiler 0.1.6 with the normalized goal above, in about 17 seconds. The older benchmark lemma uses an equivalent expression with additional bit masks. If a newer checker emits a different symbolic form, ask the agent to adapt the theorem statement to the generated goal and try the original proof script first. The function-level equivalence theorem compares the observed results and memory of terminating runs without extra input preconditions. The default native proof mode includes the reported `native_decide` and `bv_decide` auxiliary axioms; see the [trust model](../docs/trust.md) to understand these.

## 7. Evaluate the result

The benchmark reports the following estimates from LLVM 23's `llvm-mca` for Cortex-A78AE. They estimate clock cycles per function call.

| Colored children in scenario | Original | Optimized |
| --- | ---: | ---: |
| 8 | 61 | 29 |
| 4 | 57 | 25 |

The candidate also matched the original in 300,000 differential test cases. The patched and original OctoMap builds both passed 16 of 17 tests; the same `test_mapcollection` failed in both. The benchmark additionally records an L2 proof binding the verified function to the original and patched ELF library images at their link-time addresses, subject to the loading assumptions. See the [OctoMap benchmark report](../benchmarks/optimization/octomap/README.md#getaveragechildcolor) for the actual library proof and build details.

You have now seen how an AI can supply an explicit mathematical proof for the part that NoCompiler's automatic checker leaves open, while NoCompiler verifies the rest and combines the results into one equivalence theorem.

## Further reading

- [Tutorial 1: GStreamer](gstreamer.md)
- [OctoMap benchmark](../benchmarks/optimization/octomap/README.md)
- [Relational checker](../docs/implementation/relational-checker.md)
- [Equivalence CLI options](../docs/reference/cli.md#8-equivalence-equiv-prove-options)
