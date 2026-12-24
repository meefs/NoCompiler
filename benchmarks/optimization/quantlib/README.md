# QuantLib on AArch64

Six fixed-size rewrites of Clang 15.0.7 `-O3` code from QuantLib
[`c7690e5a`](https://github.com/lballabio/QuantLib/tree/c7690e5a88017fce0ce806832256fcab92e676c3).
GCC 15.2.1 `-O3` supplies a second performance baseline. Both compilers
built the original C++ translation units for `aarch64-none-elf` with
Boost 1.74 headers and the default QuantLib configuration.

## Linux libraries

The [Linux package](linux/README.md) builds a full AArch64 QuantLib
shared library and PIC archive from one CMake build. It applies all six
edits together and checks the entire symbols in both artifacts. The
inverse CDF is an additional entry point with a separate PIC instruction
schedule. The estimates below are for the bare-metal experiment.
See the [QEMU pricing measurements](linux/pricing.md) for end-to-end results.
The [perf profile](linux/hotspots.md) compares guest code with native x86-64 hotspots.
The [Thomas factor reuse experiment](linux/factors/README.md) measures a separate source-level optimization.
The [stateless bit-exact AArch64 optimizations](exact/README.md) replace both with
7 formally verified (`lake build QuantLibExact`, zero `sorry`) stateless binary kernels
delivering **1.64× end-to-end Heston FDM speedup** on native AArch64 hardware.

## Estimated cycles per isolated block

LLVM 15.0.7 `llvm-mca -iterations=1`, including padding NOPs and
excluding the proof harness return. Each cell gives **GCC / Clang / edited Clang**.
The GCC blocks perform comparable work with different register allocations
and loop control. Only the two Clang versions are compared in Lean.

| Block | Cortex-A55 | Cortex-A53 | Cortex-A78 |
| --- | --- | --- | --- |
| Sobol direction row | 11 / 11 / 8 | 11 / 12 / 10 | 11 / 13 / 11 |
| Three-band grid point | 22 / 22 / 20 | 40 / 40 / 39 | 28 / 28 / 28 |

These estimates include pipeline fill and drain. No pricing workload was
profiled and these numbers are not hardware measurements.

### Repeated loop bodies

Each entry below is the total cycle estimate for
**1 / 1000** iterations, in that order. The loop-closing branch is excluded
on both compilers. Repetition here is an llvm-mca experiment. It does not
simulate cache misses, actual trip counts or a whole pricing workload.

| Loop | Version | Cortex-A55 | Cortex-A53 | Cortex-A78 |
| --- | --- | ---: | ---: | ---: |
| TripleBandLinearOp back substitution | GCC | 12 / 11001 | 20 / 19001 | 19 / 9010 |
| | Clang | 15 / 14001 | 25 / 22003 | 21 / 3018 |
| | Edited Clang | 14 / 13001 | 24 / 20004 | 21 / 3018 |
| MT19937 first loop | GCC | 29 / 26003 | 55 / 51004 | 41 / 8036 |
| | Clang | 21 / 19002 | 24 / 20004 | 21 / 9015 |
| | Edited Clang | 21 / 19002 | 24 / 20004 | 19 / 9013 |
| TridiagonalOperator back substitution | GCC | 12 / 11001 | 20 / 19001 | 19 / 9010 |
| | Clang | 12 / 10002 | 23 / 20003 | 20 / 9011 |
| | Edited Clang | 12 / 10002 | 22 / 19003 | 20 / 9011 |

### TridiagonalOperator::solveFor(rhs, result)

The [caller-supplied output overload](https://github.com/lballabio/QuantLib/blob/c7690e5a88017fce0ce806832256fcab92e676c3/ql/methods/finitedifferences/tridiagonaloperator.cpp)
has its own Thomas solver. [The edit](tri.opt.s) uses the loop index
directly in a shifted add before decrementing it. This lets the processor
form the temporary and result addresses independently. On A53 it saves
5.0% over 1000 repetitions compared with Clang and essentially matches
GCC. The A55 and A78 estimates are unchanged.

### InverseCumulativeNormal::standard_value

[The wrapper](inverse.cpp) exposes the inline [QuantLib implementation](https://github.com/lballabio/QuantLib/blob/c7690e5a88017fce0ce806832256fcab92e676c3/ql/math/distributions/normaldistribution.hpp)
as a symbol. Both builds use `-O3 -fno-optimize-sibling-calls` so that
`tail_value` uses an ordinary call. The coefficients still come from
external symbols. [The edit](inverse.opt.s) moves the load of 1.0 past an
independent denominator FMA. It preserves the order of arithmetic and
the accumulated FPSR bits for every input. No approximation is introduced.

| Block | Version | Cortex-A55 | Cortex-A53 | Cortex-A78 |
| --- | --- | ---: | ---: | ---: |
| Final arithmetic | GCC | 31 / 30001 | 54 / 49005 | 53 / 46007 |
| | Clang | 32 / 26006 | 58 / 53005 | 54 / 37017 |
| | Edited Clang | 31 / 26005 | 55 / 50005 | 53 / 37016 |
| Central computation | GCC | 62 / 58004 | 114 / 107007 | 98 / 92006 |
| | Clang | 59 / 55004 | 120 / 113007 | 98 / 92006 |
| | Edited Clang | 59 / 55004 | 120 / 113007 | 98 / 92006 |

The same 1 / 1000 convention applies. The 38-instruction central computation
runs from centering the input through the division, including coefficient
loads and excluding the range test and return. Only the isolated final
arithmetic improves. On the full central computation the model shows
**no speedup**. These repetitions reuse registers across copies of a
straight-line block and do not simulate independent calls or tail inputs.

### TripleBandLinearOp::solve_splitting

The [Thomas solver](https://github.com/lballabio/QuantLib/blob/c7690e5a88017fce0ce806832256fcab92e676c3/ql/methods/finitedifferences/operators/triplebandlinearop.cpp)
uses contiguous storage for direction zero. [The rewrite](solve.opt.s)
forms both addresses from the old index with shifted adds, then decrements
the index. A NOP keeps the loop size fixed. The FP operations and the
load/store order are unchanged. The model estimates 7.1% fewer cycles on
A55 and 9.1% fewer on A53 over 1000 repetitions. GCC still leads on
both cores. GCC carries a result in a register while Clang reloads it,
so the A78 repeated-body model misses a memory dependency when assuming
no aliasing. The indirect-index path and forward sweep are unchanged.

### MersenneTwisterUniformRng::twist

The [first MT19937 loop](https://github.com/lballabio/QuantLib/blob/c7690e5a88017fce0ce806832256fcab92e676c3/ql/math/randomnumbers/mt19937uniformrng.cpp)
updates two words per compiled loop iteration. [The edit](twist.opt.s)
issues both indexed loads from `mag01` earlier, overlapping them with the
mask and merge operations. On A78 the two-cycle latency reduction for one
body remains just two cycles over 1000 repetitions. There is no meaningful
estimated throughput improvement. The second loop and final word are unchanged.

### SobolRsg::nextInt32Sequence

In the [Gray-code path](https://github.com/lballabio/QuantLib/blob/c7690e5a88017fce0ce806832256fcab92e676c3/ql/math/randomnumbers/sobolrsg.cpp),
after the bit search and nonempty dimension check, Clang computes the
byte offset of a row of direction numbers as `24*j`.
[The edit](sobol.opt.s) issues the table load first, forms `3*j` with
a shifted add and folds the factor of eight into the indexed load.
The comparison feeding the next branch is preserved. A NOP keeps the
window at 24 bytes. The bit search and XOR loop are outside this block.

### TripleBandLinearOp::apply

[The stencil](https://github.com/lballabio/QuantLib/blob/c7690e5a88017fce0ce806832256fcab92e676c3/ql/methods/finitedifferences/operators/triplebandlinearop.cpp)
loads two neighbor indices, three grid values and three coefficients.
[The edit](apply.opt.s) uses scaled addressing on the first three indexed
loads so they can issue independently of the explicit shift. It schedules
the counter increment later and preserves the operands and order of the
double-precision multiply and both fused multiply-adds. The window ends
with the result store. The loop test is outside it.

## Replay

From the repository root with the project's Lean toolchain, Clang, LLD
and llvm-mca on PATH, use a fresh output directory.

```sh
cargo build --release -p nocompiler-cli
bench=benchmarks/optimization/quantlib
work=$(mktemp -d)
bash "$bench/run.sh" "$work/replay"
```

The checked-in assembly suffices for this run. To also check all twelve
baseline byte ranges, measure the central computation with llvm-objdump
and llvm-mca, and prove equivalence of all six Clang functions,
install Python's `pyelftools` and set `BOOST_INCLUDE` to the parent of
`boost/` and `XPACK_ROOT` to the xPack AArch64 bare-metal GCC 15.2.1-1.1
directory containing `bin/`.

```sh
git clone https://github.com/lballabio/QuantLib.git "$work/QuantLib"
git -C "$work/QuantLib" checkout --detach c7690e5a88017fce0ce806832256fcab92e676c3
bash "$bench/build.sh" "$work/QuantLib" "$BOOST_INCLUDE" "$XPACK_ROOT" "$work/objects"
bash "$bench/run.sh" "$work/bound" "$work/objects"
```

| Function | Clang offset and length | GCC offset and length |
| --- | --- | --- |
| Sobol | +0x150, 24 bytes | +0x4c, 28 bytes |
| Apply | +0xb8, 60 bytes | +0x1c4, 64 bytes |
| Solve | +0x460, 32 bytes | +0xa1c, 20 bytes |
| Twist | +0x10, 88 bytes | +0x28, 72 bytes |
| Inverse | +0xb0, 24 bytes | +0xa4, 20 bytes |
| Tri | +0x110, 32 bytes | +0x100, 20 bytes |

Offsets are relative to the named function. Keep the compiler versions
fixed. Different builds can change instruction selection and layout.

## Whole-function equivalence

With `OBJECT_DIR` (the second invocation above), the script writes patched
objects and checks the generated `$work/bound/QuantLib.lean` using Lean.
The six theorems cover **normal returns** in the benchmark's AArch64
function model. The timing scopes are listed separately above.

| Theorem | Complete Clang symbol | Composition window (instructions) |
| --- | ---: | ---: |
| `QuantLib.sobol.whole` | 262 instructions (1048 bytes) | 6 |
| `QuantLib.apply.whole` | 223 instructions (892 bytes) | 15 |
| `QuantLib.solve.whole` | 724 instructions (2896 bytes) | 4 |
| `QuantLib.twist.whole` | 65 instructions (260 bytes) | 6 |
| `QuantLib.inverse.whole` | 52 instructions (208 bytes) | 3 |
| `QuantLib.tri.whole` | 367 instructions (1468 bytes) | 3 |

Solve and Apply share a translation unit. Each is verified independently
against the original. Their outputs are `triplebandlinearop-solve-patched.o`
and `triplebandlinearop-patched.o` respectively. For Solve the edit starts
at the first instruction of the timed body. For Twist it starts ten
instructions into the timed body.

For every common initial state, environment and execution budget, the
original and patched symbols return the same `Option Arm64.State`.
A normal return includes the complete state after `ret`, including memory,
the return PC, NZCV, SIMD bits and FPSR. The budget counts one step per
ordinary instruction, one per call including the callee, and one per
execution of the entire straight-line edit. Quantification over all
budgets covers arbitrary finite loop counts. A missing result can mean
budget exhaustion, a fault or a non-returning call.

[Whole.lean](Whole.lean) uses NoCompiler's AArch64 `exec` and Arm64
decoder in a benchmark-specific runner. The CLI's direct object proof
rejects unresolved call relocations in these functions. The whole-function
proof proceeds as follows.

1. [whole.py](whole.py) reads the two complete symbol ranges from the
   original and patched objects and rejects changes elsewhere in each
   file. ELF extraction and relocation inspection are trusted Python steps.
2. Lean checks the decoded edit against each instruction list, along with
   identical words before and after the edit. Separate checks cover
   decoding, branch targets, absence of indirect jumps and absence of
   jumps into the middle of the edit. No synthetic return is used here.
3. The individual block proofs establish equality of the state passed to
   the continuation, including the memory permission checks. Substitution
   into the common runner covers each visit, including repeated stencil
   iterations. The proofs use `bv_decide` and `native_decide`.
4. [Smoke.lean.in](Smoke.lean.in) also executes both versions on concrete
   inputs. A two-dimensional draw checks the updated counter and XORs.
   A two-point stencil checks allocation, both stores and the return PC.
   A four-point upper bidiagonal system checks two back-substitution
   iterations and all four outputs. A full MT refresh checks the first
   two generated words and the reset index. The second solver uses the same
   four equations with caller-owned storage. The inverse tests use the
   pinned QuantLib coefficients for the median and 75th percentile and a
   sentinel to check external tail dispatch at 0.01 and 0.99. The sentinel
   tests leave the numerical implementation of `tail_value` outside the proof.

The environment supplies the same base address, immediate fixups for
ADRP, ADD, BL and 64-bit integer or double-precision LDR, and deterministic external call behavior on each side.
A returning callee resumes at the next instruction. Calls can model memory
changes such as allocation. The proof assumes ordinary control flow from
the symbol entry without asynchronous or external entry into the edit.
It excludes exception unwinding, comparisons of fault states, termination,
linker correctness, and the correctness of external callees or option prices.
There is no equivalence claim between this runner and the CLI's deployment
semantics.

## Isolated block proofs

Each block gets a common trailing `ret` in a standalone ELF.
`nocompiler equiv prove --full-observations` checks partial equivalence
under the AArch64 model's common entry conditions for finished runs.
The observations cover all general registers, NZCV, every SIMD bit and
every memory byte. The proof uses Lean's `native_decide` and is retained
under `*.proof/`. No tolerance or floating-point input bounds are used.

The translation units contain unresolved relocations. The separate
[byte check](bind.py) matches each baseline, checks for relocation
offsets inside the slice and copies just the replacement bytes without
the harness return into `*-patched.o`. This step is outside Lean.
The standalone CLI proofs cover only the isolated blocks. The whole-symbol
proofs above run separately when the objects are supplied.

The assembly excerpts and adaptations are covered by the
[QuantLib license](LICENSE.QuantLib).
