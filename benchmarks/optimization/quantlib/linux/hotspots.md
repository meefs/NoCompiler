# Pricing hotspots from Linux perf

Profile of the original Clang 15 shared library and the same three
[pricing tests](pricing.md) used for the end-to-end comparison.
The [sample counts](hotspots.csv) are flat user-mode CPU-clock samples.
Each sample belongs to the instruction being executed, so callers do not
include the cost of callees.

| Test and function | Native x86-64 | AArch64 guest samples | Guest samples in previous edit |
| --- | ---: | ---: | ---: |
| Heston · TripleBandLinearOp::solve_splitting | 43.84% | 14.02% | 0.41% |
| Heston · TripleBandLinearOp::apply | 15.50% | 25.12% | 12.78% |
| Heston · NinePointLinearOp::apply | 10.35% | 17.92% | — |
| MC · InverseCumulativeRsg::nextSequence | 23.45% | 20.71% | — |
| MC · MersenneTwisterUniformRng::twist | 1.38% | 0.65% | 0.09% |
| QMC · InverseCumulativeRsg::nextSequence | 20.76% | 14.52% | — |
| QMC · SobolRsg::nextInt32Sequence | 2.48% | 5.62% | 1.18% |

Each percentage uses the whole test's sample pool for that column.
The last column counts PCs inside the original instruction windows from
the package manifest. These counts describe coverage, not expected speedup.

## Where to optimize

1. In [the Thomas solver](https://github.com/lballabio/QuantLib/blob/c7690e5a88017fce0ce806832256fcab92e676c3/ql/methods/finitedifferences/operators/triplebandlinearop.cpp#L287-L303),
   native line attribution places 6,155 of 21,214 Heston samples (29.0%)
   in forward elimination at lines 287–298 and 2,683 (12.6%) in the
   backward loop at lines 301–302. The previous edit changes four
   instructions in one backward path. Profile the two index modes separately
   before changing the forward recurrence. Preserve the division and rounding
   order when testing exact rewrites.
2. In [the inline inverse normal CDF](https://github.com/lballabio/QuantLib/blob/c7690e5a88017fce0ce806832256fcab92e676c3/ql/math/distributions/normaldistribution.hpp#L134-L143),
   the central rational expression at lines 141–142 accounts for 1,849
   of 10,970 native MC samples (16.9%) and 1,546 of 10,156 QMC samples
   (15.2%). Both specializations of nextSequence reside in the **test
   executable**. Changing the standalone wrapper in the library leaves
   this path unchanged. Target the instantiated consumer code or rebuild
   the consumer with a verified header change.
3. NinePointLinearOp::apply is an untouched stencil worth measuring on Arm.
   Native libm also accounts for 21.8% of MC and 24.0% of QMC across all
   symbols. Most of these samples have no symbol in this build. A caller
   profile would be needed to attribute them to particular pricing paths.

## Scope and replay

Measured on AMD EPYC 9R14 with perf 6.1 and QEMU 11, using
`perf record -e cpu-clock:u -F 3999`. No hardware cycle counts or Arm
hardware results are implied. Sampling can skid and optimized instructions
can correspond to several source expressions. The initial capture ran
separate tests on separate pinned cores. Native code used the same source,
Boost headers and optimization levels with line tables. The native runner
repeats each registered test in process (50 FDM, 10 MC, 100 QMC) to
amortize startup. All assertions passed.

QEMU ran each test three times in fresh processes. `-perfmap` plus perf
mapping events associate translated code with guest PCs. Only 5,079 of
16,125 FDM, 25,071 of 88,555 MC and 3,147 of 11,151 QMC samples carried
guest PCs. Emulator code, including helpers, is excluded from the guest
denominator. This limits comparisons across platforms. The CSV includes
host shares, the top fifteen entries and both RNG targets when sampled.

After the [Linux build](README.md), use a separate native build directory.
Set BOOST_INCLUDE to the directory containing boost/ for the host. Install
Linux perf, c++filt and LLVM tools. User-mode profiling must be enabled.
The script runs cases sequentially and writes perf data and text reports
in OUT/profile and NATIVE_BUILD. Keep the matching binaries for analysis.

```sh
bench=benchmarks/optimization/quantlib/linux
bash "$bench/profile.sh" "$QUANTLIB" "$SYSROOT" "$OUT" "$BOOST_INCLUDE" "$NATIVE_BUILD"
python3 "$bench/hotspots.py" "$OUT/profile" "$NATIVE_BUILD" "$OUT/hotspots.csv"
```
