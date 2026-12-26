# Reproducing the QuantLib benchmark

[Benchmark results](README.md) · [Proof contracts](VERIFICATION.md) ·
[Native build](#reproduce-the-native-build) · [Timing](#measure-performance)

## Reproduce the Lean checks

Run the QuantLib proofs locally from the repository root with elan and the
pinned Lean toolchain. The optional library audit also requires Cargo.

```sh
(cd lean && lake build QuantLib.BoundRegions)
# Optional local audit
benchmarks/optimization/quantlib/audit.sh
```

These checks use the committed Lean inputs. See the [trust model](VERIFICATION.md#trust-model)
for the audit policy and native dependencies.

## Reproduce the native build

The measured host ran Ubuntu 24.04 aarch64 on WSL2, Linux
`6.6.87.2-microsoft-standard-WSL2`, with 10 visible Qualcomm Oryon CPUs
(implementer 0x51, part 0x001, variant 1, revision 1).
The build used Ubuntu Clang 15.0.7, libstdc++ 13.3, GNU ld 2.42 for the shared
library, LLD 15.0.7 for the new segment, CMake 3.28.3 and Ninja 1.11.1.
QuantLib uses Release `-O3 -DNDEBUG`. The driver and checker use `-O2 -std=c++17`.

Clang links the shared library with GCC's `crtbeginS.o` and `crtendS.o`.
The Ubuntu GCC update from `13.3.0-6ubuntu2~24.04.1` to `~24.04.2` changed
the GCC version string and GNU build ID in the resulting ELF. To reproduce
the measured image, `build.sh` downloads the original arm64 `libgcc-13-dev`
package from the Ubuntu snapshot, verifies its SHA-256 and selects only
these two objects with `-B`. The package is cached in the work directory.
The host toolchain stays installed and the full ELF digest check still applies.

Start in this directory with a fresh `/tmp/ql-work`. Absolute source and
Boost header paths appear in the ELF. Preserve these paths and package versions
to reproduce the digest. The packages below are for Ubuntu Noble arm64.

```sh
sudo apt-get install ca-certificates curl git cmake ninja-build clang-15 llvm-15 lld-15 g++-13 python3 util-linux
work=/tmp/ql-work
mkdir -p "$work"
(
  cd "$work"
  apt-get download libboost1.83-dev=1.83.0-2.1ubuntu3.3
  dpkg-deb -x libboost1.83-dev_*.deb boost-root
)
CMAKE_BUILD_PARALLEL_LEVEL=6 ./build.sh "$work"
python3 bind.py "$work/install-orig/lib/libQuantLib.so.1.45.0" "$work/opt"
git diff --exit-code -- lean/QuantLib/Code.lean lean/QuantLib/ContextCode.lean
```

[build.sh](build.sh) checks out the pinned commit, builds the library and driver,
runs the [differential checker](tests/adversarial_check.cpp) and compares binary
outputs with `cmp`. It runs the 51 tests in the FDM and European option suites
on both libraries. The three extra profiling cases run separately in
`measure.py`. The checker exercises odd sizes, aliasing of the right-hand side
with scratch space, signed zero, infinity, quiet and signaling NaNs, zero pivots
and all 65,536 one-dimensional and 4,096 twelve-dimensional Sobol draws.
Both builds passed 51 of 51 selected tests (128 assertions each). Both checker
outputs were 4,077,768 bytes with SHA-256
`6f12fcca3524d1a0559dbb9aad4bd10eec82e97ce68d159f970ed6ba6cd045a0`.

[patch.py](patch.py) requires the exact original SHA-256. A mismatch requires
checking the build inputs and code layout before changing any addresses.
It installs six branches, two Sobol edits and a 5,200-byte executable segment
at `0x1f00000`. [bind.py](bind.py) checks the manifest digests, audits byte
differences and regenerates [Code.lean](lean/QuantLib/Code.lean) and
[ContextCode.lean](lean/QuantLib/ContextCode.lean). Of 39,211,512
original file bytes, 57 changed, all within the converted program header and
the declared edit sites. The appended segment is audited separately through its
code words. These file checks run in Python.

| ELF | SHA-256 |
| --- | --- |
| Original | `093b12753fdbe1eccf10145d30585ce6853e3e298ffc61401ad9709d62230bd8` |
| Patched | `00de30c0f395acd3c4b3c3ea9a5af9aa22390ec9515caa258db082d477be1470` |

## Check the rebuilt images in Lean

After the native build and the generated-file comparison above, return to
the repository root and run the [ELF checker](check_elf.lean).

```sh
(cd lean && lake env lean --run ../benchmarks/optimization/quantlib/check_elf.lean \
  /tmp/ql-work/install-orig/lib/libQuantLib.so.1.45.0 /tmp/ql-work/opt/libQuantLib.so.1.45.0)
```

## Measure performance

From `benchmarks/optimization/quantlib`, run the following commands to
regenerate the timing and ablation CSVs.

```sh
python3 measure.py
python3 ablation.py
```

[measure.py](measure.py) times whole processes with `perf_counter`, including startup,
pins each to CPU 0 and warms up each side once per workload. It alternates AB and BA.
A is the original. Repeated workloads divide elapsed time by the repetition count.
Times are medians. Speedup is the median of within-pair A/B ratios.
Intervals use the 2.5th and 97.5th percentiles of 5,000 bootstrap resamples
of those ratios (seed 42). [Raw pairs](raw_runs.csv) and [summary](results.csv)
cover one machine. Other work, including Lean checks, ran on the host during
measurement. The single-run QMC median regressed and its interval crosses 1.
Short runs are sensitive to process startup and scheduling.

[ablation.py](ablation.py) restores one original hook at a time in the patched
ELF, or both in-place edits for Sobol. It keeps the extra segment and the other
six optimizations. Each [ablation result](ablation.csv) compares 12 alternating
pairs after warmup. A ratio above 1 means the full build was faster.
Removing the direct and indirect solvers individually increased Heston Express
time by about 25% each. These effects can interact and should not be added.
The cache and Sobol comparisons use MC and QMC respectively.
