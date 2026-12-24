# End-to-end QuantLib pricing under QEMU

The comparison uses the Linux shared libraries from the [package build](README.md).
Both variants load into the same AArch64 test executable. Clang 15.0.7 built the
library with `-O3` and the Boost.Test driver with `-O2`. The original includes
the same inverse wrapper as the optimized build. Only the six instruction
windows differ. The host was an AMD EPYC 9R14 running QEMU user mode 11.0.0.

| Upstream case | Work per test | Edited code observed |
| --- | --- | --- |
| testFdmHestonAmerican | American put, 200 × 100 grid, 50 rollback steps and interpolation | TripleBandLinearOp::apply and solve_splitting |
| testMcEngines | 108 European option scenarios, 40,000 samples each, seed 42 | MersenneTwisterUniformRng::twist |
| testQmcEngines | Same scenarios, 4,095 Sobol samples each | SobolRsg::nextInt32Sequence |

In separate untimed runs, QEMU `-d in_asm` translated blocks containing
the complete edited byte sequences above. The Monte Carlo engines use
QuantLib's inline inverse CDF. Neither the added C wrapper nor the
TridiagonalOperator edit appeared in these traces.

## Measurement

Each sample is the Boost.Test case wall time in microseconds, including
setup, pricing, checks and, for European options, analytic reference pricing.
Starting the emulator and loading the program are outside the timer. Each
case starts in a fresh QEMU process, so translation during the case counts.
Case streams ran concurrently on separate pinned CPUs with other host work
possible. Within a stream the two variants ran sequentially in alternating
order. Pair zero warms the host caches and is excluded. All other samples
are retained, including outliers. The additional QMC run used CPU 2.

The [raw measurements](pricing.csv) include the warmups. The summary reports
the two median times and the median of the 12 within-pair ratios
(original time divided by optimized time). These statistics can differ from
the ratio of the medians. Values above 1 favor the optimized library.
The brackets are the third and tenth ordered ratios. Under independent
continuous sampling with a common median these give a 96.1% nonparametric
interval for that median. Host load and execution order may correlate
samples, so treat the intervals as indicative.

## Results

| Case | Original ms | Optimized ms | Paired speedup | Interval | Faster pairs |
| --- | ---: | ---: | ---: | ---: | ---: |
| Heston FDM | 1248.09 | 1247.72 | 0.9996× | 0.9831–1.0195 | 6/12 |
| European MC | 7431.63 | 7435.08 | 1.0003× | 0.9820–1.0071 | 6/12 |
| European QMC | 783.01 | 798.85 | 0.9851× | 0.9727–1.0020 | 3/12 |
| European QMC repeat | 809.97 | 821.50 | 0.9870× | 0.9557–1.0247 | 5/12 |

All 104 invocations passed, including the eight warmups. No consistent
speedup was observed. Both QMC medians suggest a small slowdown, though
all four intervals include parity.

QEMU translates AArch64 code to host instructions. It does not model
AArch64 pipeline timing. Repeat on native AArch64 before making deployment
decisions based on performance.

## Reproduce

Use the same source, sysroot and output directory as the completed
[Linux build](README.md). Choose three available CPU IDs. Run from the
NoCompiler repository root. The first command only summarizes saved data.

```sh
bench=benchmarks/optimization/quantlib/linux
python3 "$bench/pricing.py" "$bench/pricing.csv"
python3 "$bench/pricing.py" "$OUT/pricing.csv" --run "$QUANTLIB" "$SYSROOT" "$OUT" --cpus 4 6 8
python3 "$bench/pricing.py" "$OUT/repeat.csv" --run "$QUANTLIB" "$SYSROOT" "$OUT" --cpus 4 6 2 --only testQmcEngines
```
