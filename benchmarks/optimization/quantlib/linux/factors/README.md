# Reusing Thomas factors in QuantLib

This is a separate source-level experiment on the original Clang 15
QuantLib build. It changes one translation unit and leaves the public class
layout intact. The six NoCompiler binary rewrites and their ELF proofs
remain in the [separate Linux package](../README.md). The experiment uses
the original headers for each architecture.

## Heston American end-to-end results

| Execution | Original ms | Cached ms | Paired speedup | Faster pairs |
| --- | ---: | ---: | ---: | ---: |
| [AMD EPYC 9R14, 50 cases per process](native.csv) | 128.20 | 111.64 | 1.155× | 12/12 |
| [Same host, one case per process](single.csv) | 144.48 | 121.96 | 1.176× | 12/12 |
| [AArch64 under QEMU 11, one case per process](arm.csv) | 1256.71 | 1279.94 | 0.983× | 4/12 |

The shared library was switched using LD_LIBRARY_PATH. Each row uses
the same executable for both variants, a warmup pair (pair zero), then
12 alternating pairs pinned to one CPU. Times are median Boost.Test wall
times per case. Speedup is the median of paired original/cached ratios.
The third and tenth sorted ratios were 1.134–1.169, 1.089–1.199 and
0.977–1.027 respectively. Some runs shared the host with other builds.
No native Arm result is available. QEMU showed no reliable benefit.

## Implementation and scope

Each Hundsdorfer step solves twice in each direction with changing
right-hand sides. The reciprocal pivots and scratch multipliers depend on
the coefficients, traversal, a, b and floating-point environment. The
first successful solve records them. A hit replays the right-hand-side
recurrence and restores the scratch multipliers for the unmodified backward
loop. Both the direct and indexed paths compare all three coefficient
arrays byte for byte. The indexed path also compares the permutation.
An unsuccessful fill leaves the entry invalid. Only ordinary masked,
round-to-nearest controls with matching sticky flags qualify for hits.

The size policy of 512 through 65,536 elements is experimental. Two
thread-local entries (one per traversal type) trade memory and comparison
work for skipped recurrence steps. At 20,000 points the stored arrays use
about 1.68 MiB per thread, excluding vector spare capacity. Less repetitive
workloads can lose performance. This variant assumes standard QuantLib
double precision, valid initialized coefficients, an ordinary non-reentrant
allocator and the pinned Clang build. No fast-math flags are used.

[Thomas.lean](Thomas.lean) proves that a successful sweep on any previous
right-hand side permits exact reuse for an arbitrary new right-hand side,
including every solution word and scratch multiplier after back substitution.
It models rows in traversal order and uses deterministic functions on
64-bit words for the numerical steps. The proof assumes the same coefficient
rows, traversal and operations, including rounding and FMA choices. It
does not verify the cache implementation, floating-point status flags,
allocation, compiler or machine code.

[check.sh](check.sh) compares 11,549,440 bytes per platform across both
directions, changed right-hand sides and coefficients, sizes around the
threshold, signed zeros, changed rounding and recovery after a zero pivot.
It also compares all 20,000 grid values and the final Heston price against
the original for each architecture separately. Both comparisons matched
bit for bit. The 19 upstream FdmLinearOpTests passed on each platform.

## Reproduce

Use the pinned clean QuantLib checkout, the completed [Linux build](../README.md)
and both build directories from [profiling](../hotspots.md). EXP must name
a new directory. Use available CPU numbers in the last three commands.

```sh
f=benchmarks/optimization/quantlib/linux/factors
(cd lean && lake env lean "../$f/Thomas.lean")
python3 "$f/build.py" "$QUANTLIB" "$OUT" "$NATIVE_BUILD" "$EXP"
bash "$f/check.sh" "$QUANTLIB" "$SYSROOT" "$OUT" "$BOOST_INCLUDE" "$NATIVE_BUILD" "$EXP"
python3 "$f/measure.py" native "$SYSROOT" "$OUT" "$NATIVE_BUILD" "$EXP" 4
python3 "$f/measure.py" single "$SYSROOT" "$OUT" "$NATIVE_BUILD" "$EXP" 4
python3 "$f/measure.py" arm "$SYSROOT" "$OUT" "$NATIVE_BUILD" "$EXP" 8
```

The native and arm subdirectories contain separate libQuantLib.so builds.
The arm directory also contains a PIC libQuantLib.a. Use the experiment
only with the matching platform's headers and runtime libraries.
