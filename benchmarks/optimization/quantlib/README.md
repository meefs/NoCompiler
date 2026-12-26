# QuantLib on native AArch64

Seven [machine-code rewrites](patch.py) target six functions in
[QuantLib 1.45-dev](https://github.com/lballabio/QuantLib/tree/c7690e5a88017fce0ce806832256fcab92e676c3).
The same Boost.Test executable loads either the original or the patched
shared library.

## Measurements

On Qualcomm Oryon, median time for **Heston Express ×50** fell from **107.14 to 56.73 ms
per call** (1.89×). Single-run QMC slowed down (0.87×), with a 95% interval
that includes 1. Speedups are specific to each workload.

| Boost.Test workload | Pairs | Original ms | Patched ms | Median speedup | 95% interval |
| --- | ---: | ---: | ---: | ---: | ---: |
| Heston American | 12 | 147.83 | 91.15 | 1.63× | 1.57–1.71 |
| Heston Barrier | 12 | 144.29 | 82.38 | 1.72× | 1.69–1.86 |
| Heston Express | 12 | 133.20 | 78.91 | 1.59× | 1.50–1.82 |
| QMC engines | 12 | 38.25 | 40.91 | 0.87× | 0.79–1.16 |
| MC engines | 12 | 279.48 | 270.22 | 1.04× | 1.01–1.07 |
| Heston Express ×50 | 6 | 107.14 | 56.73 | 1.89× | 1.81–1.99 |
| QMC engines ×100 | 6 | 23.11 | 22.26 | 1.04× | 1.02–1.05 |
| MC engines ×10 | 6 | 265.47 | 258.52 | 1.03× | 1.02–1.03 |

Times are medians in ms per call, including process startup amortized over
each batch. Speedups are median paired ratios with 95% bootstrap intervals.
Runs alternated order on CPU 0 of one WSL2 host with concurrent Lean jobs.

[Raw pairs](raw_runs.csv) · [Summary and win counts](results.csv) ·
[Per-kernel ablations](ablation.csv) · [Method](REPRODUCING.md#measure-performance)

## Proof scope

The [seven Lean proofs](lean/QuantLib/All.lean) cover Sobol, cache lookup,
TripleBand mult and apply, NinePoint apply, and the direct and indirect
Thomas solver paths. TripleBand mult combines the AArch64 path checker
with a [hand-written loop invariant](lean/QuantLib/TbMultLoop.lean).

**Entry-to-return refinement is conditional.** Given a covered original
run and the stated memory and safety conditions, the patched function
returns with matching observable results. Floating-point results are
compared bit for bit. The FP kernels exclude FPSR. The proofs do not
cover arbitrary inputs, C++ unwinding or the dynamic loader.

Both libraries passed **51/51 selected Boost.Test cases** and produced
byte-identical output in the [adversarial tests](tests/adversarial_check.cpp).

[Region contracts](VERIFICATION.md#proof-scope) ·
[Function paths and ELF binding](VERIFICATION.md#function-entry-to-return) ·
[Trust model](VERIFICATION.md#trust-model)

## Reproduce

Run the Lean checks from the repository root with the pinned toolchain.

```sh
(cd lean && lake build QuantLib.BoundRegions)
```

See the [reproduction guide](REPRODUCING.md) for the optional audit, pinned
Ubuntu arm64 build, ELF checks, tests and measurements.
