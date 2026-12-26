# QuantLib on native AArch64

Seven machine-code rewrites target QuantLib [commit c7690e5a](https://github.com/lballabio/QuantLib/tree/c7690e5a88017fce0ce806832256fcab92e676c3).
This snapshot identifies itself as `1.45-dev` and builds `libQuantLib.so.1.45.0`.
The same Boost.Test executable loads either the original or the patched shared library.
On the machine below, a batch of 50 Heston Express runs took **107.14 ms per call
before patching and 56.73 ms after patching** (median paired speedup 1.89×).

## Measurements

| Boost.Test workload | Pairs | Original ms | Patched ms | Median speedup | 95% interval | Patched wins |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Heston American | 12 | 147.83 | 91.15 | 1.63× | 1.57–1.71 | 12 |
| Heston Barrier | 12 | 144.29 | 82.38 | 1.72× | 1.69–1.86 | 12 |
| Heston Express | 12 | 133.20 | 78.91 | 1.59× | 1.50–1.82 | 11 |
| QMC engines | 12 | 38.25 | 40.91 | 0.87× | 0.79–1.16 | 5 |
| MC engines | 12 | 279.48 | 270.22 | 1.04× | 1.01–1.07 | 9 |
| Heston Express ×50 | 6 | 107.14 | 56.73 | 1.89× | 1.81–1.99 | 6 |
| QMC engines ×100 | 6 | 23.11 | 22.26 | 1.04× | 1.02–1.05 | 6 |
| MC engines ×10 | 6 | 265.47 | 258.52 | 1.03× | 1.02–1.03 | 6 |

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

## Proof scope

[QuantLib.All](lean/QuantLib/All.lean) imports the seven proofs. Each exposes
`Core.RelSim`, `Core.RegionRefines`, `Core.PartialEquiv` and
`Core.CondTotalRefine` for its region. The statements relate runs under the
module's entry conditions. Conditional termination depends on an original run.
They do not establish whole-library equivalence, loader correctness or pricing accuracy.

| Region | Original entry | Observation and boundaries |
| --- | --- | --- |
| [Sobol trailing ones](lean/QuantLib/SobolEquiv.lean) | `0x9fe69c` | At `0x9fe7a4`, x9, all GPRs except x8/x10, memory, SP, vector registers, PSTATE and FPSR agree. |
| [PathIndependentCache get](lean/QuantLib/CacheEquiv.lean) | `0xd2d598` | Fast return preserves x0, x18–x30 and SP, excluding the 64 bytes of saved registers in `InFrame` and the code zone. Cold paths match at their transfer points. |
| [TripleBand mult](lean/QuantLib/TbMultEquiv.lean) | `0xa3af70` | Loop exit, SP, x18–x30 and memory outside the excluded zone. |
| [TripleBand apply](lean/QuantLib/TbApplyEquiv.lean) | `0xa3b4b0` | Normal exit excludes dead x26. Two null-pointer assertion transfers have separate exit observations. |
| [NinePoint apply](lean/QuantLib/NpApplyEquiv.lean) | `0xa35b3c` | Exit, SP, memory and x0, x19, x22, x24–x27, x29 and x30. |
| [Direct Thomas](lean/QuantLib/ThomasDirectEquiv.lean) | `0xa3bc84` | Normal exit at `0xa3bd74`, SP, x19–x30, d8/d9 and memory including scratch. |
| [Indirect Thomas](lean/QuantLib/ThomasIndirectEquiv.lean) | `0xa3b968` | Same normal exit with x20–x30. The following epilogue overwrites x19 before use. |

Sobol uses the AArch64 `Step` relation with the two code slices and `Perm.top`.
The six hooks use [HwStep with noSyscalls](lean/QuantLib/Steps.lean) and
`Code.LoadedA` hypotheses. The linked modules specify register, memory access,
permission, separation and termination assumptions. `MemZ Z` compares bytes
outside the excluded code zone Z. The function theorems use `Binding.zone L` for Z. The apply proofs require non-faulting
original exits. The Thomas proofs restrict original exits to normal returns.
They cover guard failure and recomputation after scratch writes, including
the indirect transpose check. See `orig_direct_overwrites_scratch` and
`orig_indirect_overwrites_scratch`. A zero-pivot throw is tested empirically.
C++ exception propagation and unwinding are outside the region proofs.

Floating-point equality concerns the observed bit patterns under the modeled
AArch64 operations. The floating-point kernels exclude FPSR from their exit
observations. Code that reads cumulative flags, enables traps or depends on
other floating-point environments needs additional analysis.

### Function entry to return

Each `*_totalRefineFunction` theorem uses `Core.RegionRefines.totalRefineFunction`
to prove `Core.TotalRefine` for hardware execution up to the incoming link
register. This is directional refinement for the indicated paths. It proves
candidate termination and matching observations given the original trace and
the stated safety conditions. It does not prove termination on arbitrary
inputs or coverage of every path through the six C++ functions.

| Function and symbol entry | Covered path and return observation |
| --- | --- |
| [Sobol](lean/QuantLib/SobolFunction.lean) `0x9fe65c` | Pure bit search with positive dimension. Three shared instructions overwrite x8 and x10. The remainder returns with `AgreeExcept` including x0 and memory outside Z. |
| [Cache](lean/QuantLib/CacheFunction.lean) `0xd2d598` | Normal return of the search. Compares x0, x18–x30, original SP and memory outside Z and the 64-byte save area. The separate conversion to standard `Obs.Eq` for empty Z allows the full 560-byte frame. |
| [TripleBand mult and apply, NinePoint apply](lean/QuantLib/Functions.lean) `0xa3af10`, `0xa3b418`, `0xa35aa0` | Normal computational paths through the respective cuts. Compares SP, x19–x30 and all bytes outside Z, including indirect result storage. |
| [TripleBand solve_splitting](lean/QuantLib/Functions.lean) `0xa3b8d4` | Separate direct and indirect paths with the same observation as the stencils. The shared epilogue includes the final result store. |

[Path](lean/QuantLib/Function.lean) specifies the original prefix, normal
region exit, saved return address, code loading and stack access conditions.
[UnchangedStep](../../../lean/NoCompiler/ISA/AArch64/Model/Unchanged.lean)
requires a successful lowered trace on the original, including any calls
through the PLT. Fetches and reads on that trace must miss Z. Agreement
requires identical memory metadata, including permissions inside Z.
The proof constructs the other trace by lowering congruence. The arithmetic,
aliasing and data-access facts at the cut remain premises. Some involve all
reachable original accesses or require safety for any candidate run.
[Epilogue](lean/QuantLib/Epilogue.lean) checks the shared instructions and
propagates live GPR requirements backwards. The stencil and solver return
observations omit vector registers, caller-saved registers and FPSR.

[Binding](lean/QuantLib/Binding.lean) checks parsed AArch64 images using
`sameOutsideZFast` and per-slice `rvBind`. Z includes the converted program
header, overwritten instruction words and the new segment with padding.
[BoundRegions](lean/QuantLib/BoundRegions.lean) derives loaded code and
byte agreement from image mappings and equal non-executable data outside Z.
The proofs use link-time addresses with zero load bias. Dynamic relocation,
the allocator and the operating system are outside this verification.

## Reproduce the Lean checks

From the repository root with elan and Cargo installed, use the pinned Lean toolchain.

```sh
(cd lean && ../scripts/ci/lake.sh build QuantLib.BoundRegions)
benchmarks/optimization/quantlib/audit.sh
# After the native build below
(cd lean && lake env lean --run ../benchmarks/optimization/quantlib/check_elf.lean \
  /tmp/ql-work/install-orig/lib/libQuantLib.so.1.45.0 /tmp/ql-work/opt/libQuantLib.so.1.45.0)
```

The [workflow](../../../.github/workflows/quantlib.yaml) rebuilds both ELFs
on AArch64, checks regenerated code and replays the image checks and proofs.
The [library audit](../../../crates/nocompiler-proof/examples/audit_library.rs)
uses NoCompiler's native policy, replays native equations and checks dependencies
of 44 public results. It trusts the machine model and its imports. Contracts
are reviewed in source, with no independently supplied expected statement.
Dependencies include `propext`, `Classical.choice`, `Quot.sound` and generated
`_native.bv_decide.ax_*` equations. This requires native evaluation.

[probe.py](probe.py) runs exploratory `equiv check --strategy path` on the
linked ranges with `--infer rust` or `--infer lean`. The default CLI observation
and contiguous ranges omit some hooks and disjoint paths. These runs use the
release build of this branch. On upstream `07ea1b546` the six placed ranges
are rejected before inference because they lie outside `.text`.

The Rust sampler now skips the unreachable Sobol call and accepts lifted FP
operations. Sobol has one loop on the left and none on the right. Indirect
Thomas has two and six, respectively. Direct Thomas exceeds the 256-instruction
sampling limit. Cache, mult and both apply regions produced no complete matching
sample pairs. NinePoint took about 186 seconds for 220 cut choices in Rust,
including 2,402 solver queries. A sample that jumps out of the selected range
cannot stand in for a return to the caller.

Lean reported the first out-of-domain PC on the original side for Cache
(`0xd2d798`), TripleBand apply (`0xa3b514`), direct Thomas (`0xa3bdb0`) and
indirect Thomas (`0xa3ba80`). Sobol, mult and NinePoint reached the 120-second
process timeout. These probes do not establish a counterexample or replace the
proofs above.

## TbMult with the AArch64 path checker

### Arbitrary fast-path lengths and array addresses

[TbMultLoop.lean](lean/QuantLib/TbMultLoop.lean) covers every
`2 ≤ n < 2^32` satisfying the kernel's 15 separation checks. Each of the
seven arrays has its own base. Input arrays may overlap one another.
The path checker explores one iteration of each loop on the ELF words
in `QuantLib.Code`, retaining each load's position in the sequence of
stores. This lets the proof reuse `Stencils.tbMult_full_equiv` for
separation and store reordering without repeated alias queries.

The Lean invariant relates the scalar element index to x9 and the NEON
byte offset to x0. It tracks pointers, the loop limit and memory after
each iteration. The checker also verifies the exit dispatch at
`0x1f00318` and the shared scalar tail in the patched image for odd n.
Changing the first vector FMUL to FADD fails the symbolic check.

* `TbMultLoop.hybrid` proves equal output bytes from a shared initial byte
  view. `hybridZ` allows distinct images agreeing outside Z and uses the
  existing `MemOk` witness to keep input reads outside Z. Both prove
  running status at `0xa3afac` and equality of x18–x30 and SP.
* Both loop lemmas start after the guards and take completed
  `Step c Perm.top` runs. [TbMultEquiv.lean](lean/QuantLib/TbMultEquiv.lean)
  supplies these runs on the fast path. Each `Traced` step records hardware
  execution and its decoded instruction. `hardware` projects the progress
  proof and `replay` derives the checker runs up to the segment exits.
  The fast path uses `hybridZ` to establish `ExitObs` for both parities.
  Hardware execution also preserves the unused raw register slot 31,
  which the checker observes as SP in its architectural numbering.
* `tbMult_regionRefines` and `tbMult_totalRefineFunction` use this result
  through `tbMult_match_run`. The hardware proof still handles entry
  checks, fallback and candidate progress. The region contract requires
  no new return-address alignment or candidate termination assumption.
  The CLI certificate below remains bounded.
* The three checker results (`checked_ok`, `hook_ok`, `last_ok`) use only
  the standard three axioms. The two composed results also use four native
  `bv_decide` equations from `Guards` and `IEEE`.

### Four elements with a hand-written cut

The bounded experiment compares four scalar iterations with two NEON
iterations. The seven arrays occupy consecutive 32-byte slices in x10 through
x16 order. Their base and all input bits are symbolic.

* [TbMultHybrid.lean](lean/QuantLib/TbMultHybrid.lean) runs the AArch64
  path checker directly on the two loop bodies from `QuantLib.Code`.
  `Gen.sideRun_sound` connects each symbolic result to a completed
  `Step c Perm.top` run. The proof handles the different exit PCs
  (`0xa3afac` and `0x1f00318`) separately and checks running status,
  x18–x30, SP and every memory byte. The audit of `TbMultHybrid.hybrid`
  reports only `propext`, `Classical.choice` and `Quot.sound`.
* [tb_mult_hybrid.py](tb_mult_hybrid.py) extracts the same loop words from
  the built libraries and wraps them with register setup and a return for
  the CLI. [tb_mult.cert](tb_mult.cert) checks the midpoint. Counting the
  initial arrival, visit 3 on the left and visit 2 on the right coincide
  after two elements. The CLI proves partial equivalence in kernel mode.
  Changing the first vector FMUL to FADD causes rejection at that cut
  (`unknown`). This negative test checks the verdict only.

Run from the repository root after building the release CLI and the two
libraries, using AArch64 GNU as and ld for the wrappers.

```sh
(cd lean && lake build QuantLib.BoundRegions)
bash benchmarks/optimization/quantlib/audit.sh
python3 -B benchmarks/optimization/quantlib/tb_mult_hybrid.py --work /tmp/ql-work
```

Both results assume a shared initial data state and completed runs.
The general hardware proof in `TbMultEquiv` still handles arbitrary lengths,
the runtime separation guards, fallback, odd tails and distinct code images.
On the raw loop ranges a certificate with 15 separation conditions timed
out at 45 seconds. The two fall-through exits also require an explicit
endpoint relation. The bounded checks needed no extra `--lemmas` goals.

## Reproduce the native build

The measured host ran Ubuntu 24.04 aarch64 on WSL2, Linux
`6.6.87.2-microsoft-standard-WSL2`, with 10 visible Qualcomm Oryon CPUs
(implementer 0x51, part 0x001, variant 1, revision 1).
The build used Ubuntu Clang 15.0.7, libstdc++ 13.3, GNU ld 2.42 for the shared
library, LLD 15.0.7 for the new segment, CMake 3.28.3 and Ninja 1.11.1.
QuantLib uses Release `-O3 -DNDEBUG`. The driver and checker use `-O2 -std=c++17`.

Start in this directory with a fresh `/tmp/ql-work`. Absolute source and
Boost header paths appear in the ELF. Preserve these paths and package versions
to reproduce the digest. The packages below are for Ubuntu Noble arm64.

```sh
sudo apt-get install git cmake ninja-build clang-15 llvm-15 lld-15 python3 util-linux
work=/tmp/ql-work
mkdir -p "$work"
(
  cd "$work"
  apt-get download libboost1.83-dev=1.83.0-2.1ubuntu3.3
  dpkg-deb -x libboost1.83-dev_*.deb boost-root
)
CMAKE_BUILD_PARALLEL_LEVEL=6 ./build.sh "$work"
python3 bind.py "$work/install-orig/lib/libQuantLib.so.1.45.0" "$work/opt"
git diff --exit-code -- lean/QuantLib/Code.lean
python3 measure.py
python3 ablation.py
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
