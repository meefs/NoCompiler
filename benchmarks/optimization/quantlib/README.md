# QuantLib on AArch64

Two fixed-size rewrites of Clang 15.0.7 `-O3` code from QuantLib
[`c7690e5a`](https://github.com/lballabio/QuantLib/tree/c7690e5a88017fce0ce806832256fcab92e676c3).
GCC 15.2.1 `-O3` supplies a second performance baseline. Both compilers
built the original C++ translation units for `aarch64-none-elf` with
Boost 1.74 headers and the default QuantLib configuration.

## Estimated cycles per isolated block

LLVM 15.0.7 `llvm-mca -iterations=1`, including the padding NOP and
excluding the proof harness return. Each cell gives **GCC / Clang / edited Clang**.
The GCC blocks perform comparable work with different register allocations
and loop control. Only the two Clang versions are compared in Lean.

| Block | Cortex-A55 | Cortex-A53 | Cortex-A78 |
| --- | --- | --- | --- |
| Sobol direction row | 11 / 11 / 8 | 11 / 12 / 10 | 11 / 13 / 11 |
| Three-band grid point | 22 / 22 / 20 | 40 / 40 / 39 | 28 / 28 / 28 |

These estimates include pipeline fill and drain. They do not measure
steady-state loop throughput, cache behavior, or application speedup.
No pricing workload was profiled.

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

The checked-in assembly suffices for this run. To also check the four
baseline byte ranges against QuantLib and write patched Clang objects,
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

Offsets are relative to the named function. Keep the compiler versions
fixed. Different builds can change instruction selection and layout.

## Proof boundary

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
The theorem does not cover alternate entries into the middle of a
slice, linking, faults, termination, either entire C++ function, or
the accuracy of a resulting option price.

The assembly excerpts and adaptations are covered by the
[QuantLib license](LICENSE.QuantLib).
