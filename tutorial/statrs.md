# Tutorial 3: Optimizing with a guaranteed error bound

In [Tutorial 1](gstreamer.md) and [Tutorial 2](octomap.md), our goal was to preserve the original computation exactly. For numerical applications, a small difference in the result can sometimes be acceptable if it makes the computation faster. NoCompiler can prove that an optimized floating-point function stays within a specified error bound.

We will ask an AI agent to optimize a polynomial evaluation from `statrs`, a Rust statistics library, and verify the approximation against the compiler-generated AArch64 machine code.

## 1. Decide how much error is acceptable

Suppose your application computes a polynomial with 16 coefficients:

```text
P(x) = a0 + a1*x + a2*x^2 + ... + a15*x^15
```

For small `x`, the higher powers become very small. For example, when `x = 0.1`, `x^7 = 0.0000001`. If the higher coefficients are also small, omitting those terms may make the computation faster while barely changing the result.

We will use this input and output contract (the conditions that the application must satisfy and the guarantee it needs):

| Item | Requirement |
| --- | --- |
| Input `x` | Between -0.125 and 0.125 |
| Each of the 16 coefficients | Between -1 and 1 |
| Absolute error in the returned value | At most `5.45e-7` (0.000000545) |

All inputs must be finite numbers, and the coefficient array must be readable in the original and candidate executions. If your application needs more accuracy or uses inputs outside these ranges, it needs a proof for that different contract.

## 2. Install NoCompiler and build the original library

If you already completed the earlier tutorials, use the same NoCompiler installation and repository. Otherwise:

```sh
curl -fsSL https://nocompiler.dev/install.sh | sh
git clone https://github.com/nocompiler-dev/NoCompiler.git
cd NoCompiler
```

Follow the installer's PATH instructions. For this example you also need Rust with Cargo and rustup, Clang, LLD, Python 3 and the LLVM tools `llvm-nm`, `llvm-objdump`, `llvm-objcopy` and `llvm-readelf`. The following build commands target AArch64 Linux (64-bit Arm), including when your development machine is x86-64 Linux. The cross-build helper downloads the required Linux target libraries and verifies their checksums. It needs `curl`, `ar`, `tar`, and `sha256sum`.

Run from the repository root in Bash:

```sh
export FP_BENCH="$PWD/benchmarks/optimization/rust-crates"
export WORK="$HOME/work/nc-statrs-tutorial"
export NOCOMPILER="$(command -v nocompiler)"
rustup target add aarch64-unknown-linux-gnu
source "$FP_BENCH/cross-env.sh"
bash "$FP_BENCH/build.sh" statrs
```

This builds only the pinned `statrs` benchmark (with release optimization). The benchmark's [Rust wrapper](../benchmarks/optimization/rust-crates/statrs/src/lib.rs) exposes a function named `poly16` in the shared library `$WORK/statrs/original.so`. The wrapper calls the actual `statrs` polynomial API. The library contains the machine instructions that we will verify.

Inspect the original instructions using NoCompiler:

```sh
nocompiler analyze disasm "$WORK/statrs/original.so" poly16
```

## 3. Ask an AI agent to find an approximation

Start your AI coding agent from the NoCompiler repository in the configured terminal (for example, run `codex` if installed). Paste this prompt:

> Use NoCompiler to optimize the `poly16` function in `$WORK/statrs/original.so` (the statrs Rust benchmark). The application guarantees finite f64 inputs, `|x| <= 0.125` and `|a_i| <= 1` for all 16 coefficients. The absolute difference in the returned result must be at most `5.45e-7`. Inspect the compiled AArch64 instructions, write your own candidate assembly, and use the benchmark's patch helper to produce a separate shared library. Use `nocompiler equiv prove --approx` to prove the error bound against the original binary. Keep the original intact, preserve the stated input ranges and tolerance, and report the proof status, assumptions and instruction counts. See `benchmarks/optimization/rust-crates/README.md` and `docs/reference/cli.md` for the verification options.

The agent can inspect the code, propose the approximation, assemble it, and run the proof. The next sections reproduce the existing benchmark candidate, which provides a reference for the algorithm and the proof command.

## 4. Review the proposed approximation

The benchmark's [candidate assembly](../benchmarks/optimization/rust-crates/statrs/poly16.S) evaluates only the first seven terms of the polynomial:

```text
Q(x) = a0 + a1*x + ... + a6*x^6
```

It uses Horner's method, which rewrites the computation as nested multiplications and additions:

```text
Q(x) = a0 + x*(a1 + x*(a2 + ... + x*a6))
```

The AArch64 instruction `fmadd` performs a floating-point multiply and add with a single rounding step. The candidate uses six of these steps. The original evaluates all 16 coefficients, with 15 Horner steps.

The important question is how much error this introduces. For real arithmetic, since every coefficient has magnitude at most 1 and `|x| <= 1/8`, the sum of the omitted terms is bounded by a geometric series:

```text
(1/8)^7 + (1/8)^8 + ... <= (1/8)^7 / (1 - 1/8)
                         < 0.000000545
```

This explains why the approximation is promising. The CPU actually uses finite-precision floating-point arithmetic, which rounds results. NoCompiler accounts for the rounding errors of both the original and the candidate in addition to the omitted terms.

## 5. Verify the approximation with NoCompiler

Create a copy of the shared library containing the benchmark's proposed assembly:

```sh
python3 "$FP_BENCH/patch.py" \
  "$WORK/statrs/original.so" "$WORK/statrs/optimized.so" \
  "poly16=$FP_BENCH/statrs/poly16.S"
```

Run the proof using the benchmark's helper:

```sh
EPS=5.45e-7 bash "$FP_BENCH/prove.sh" statrs optimized poly16
```

The helper passes the original and candidate ELF files and the following key options to `nocompiler equiv prove`:

| Option | Meaning |
| --- | --- |
| `--approx 5.45e-7` | Maximum permitted absolute difference in the result |
| `--fp-in d0:0.125` | Input `x`, stored in floating-point register `d0`, has magnitude at most 0.125 |
| `--fp-in '[x0+0]:1'` through `--fp-in '[x0+120]:1'` | All 16 coefficients in memory have magnitude at most 1 (each f64 value uses eight bytes) |
| `--fp-out d0` | Compare the floating-point return value of the two functions |
| `--outs ''` | Use no general-purpose integer return registers as extra outputs |

The proof helper also requests an inferred error bound using `--approx-bound` and saves the proof artifacts. The supplied tolerance still governs the actual theorem. NoCompiler generates a proof in Lean 4. Check for `proved` in the report and exit code 0 with `echo $?` immediately after the command. A replay with NoCompiler 0.1.6 and the locally available benchmark binaries returned `proved` in about 14 seconds, with a reported bound of approximately `5.449567485e-7`.

The theorem states that, for the same inputs satisfying the ranges above, if both executions finish, the absolute difference between their returned floating-point values is at most `5.45e-7`. Memory outside the declared output bytes also agrees. This is a function-level partial equivalence guarantee under the reported machine and loading assumptions; termination and whole-program behavior are separate properties. The default native mode uses the reported Lean native-evaluation axioms. See the [trust model](../docs/trust.md).

If the proof does not establish your requested error bound, ask the agent to keep more polynomial terms or improve the numerical algorithm and run the proof again. The tolerance should come from the application's accuracy needs.

## 6. Compare performance and accuracy

The benchmark recorded the following results:

| Metric | Original | Optimized |
| --- | ---: | ---: |
| Coefficients evaluated | 16 | 7 |
| Executed machine instructions | 39 | 11 |
| QEMU time per call | 160.4 ns | 81.1 ns |

The accepted absolute error bound is `5.45e-7`. The recorded timing comes from AArch64 emulation under QEMU on an x86-64 host, so actual execution time on Arm hardware may differ.

We have now asked an AI to trade a specified amount of numerical accuracy for less computation and used NoCompiler to verify the error guarantee against compiled code.

## Further reading

- [Rust floating-point optimization benchmark](../benchmarks/optimization/rust-crates/README.md)
- [Equivalence CLI options](../docs/reference/cli.md#8-equivalence-equiv-prove-options)
- [Equivalence specification](../docs/specification/equivalence.md)
