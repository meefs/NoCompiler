# Stateless, Bit-Exact Verified AArch64 Optimizations for QuantLib 1.45.0

This directory replaces both earlier `bench/quantlib` experiments:

- The 6 fixed-size scalar instruction-reordering edits in `../` (`Whole.lean`), which
  were formally proved but produced ~0% end-to-end speedup (`0.9996×` Heston FDM,
  `1.0003×` MC, `0.9851×` QMC).
- The separate source-level `../linux/factors/` Thomas factor cache (+15% on x86-64),
  which introduced `static thread_local` persistent state, had a concrete counterexample
  bug when `rhs` aliased `temp_` (`1.0` vs `0.0`), and could not be proved at the binary
  level because it changed persistent memory across calls.

Instead, every optimization here is **100% stateless** (zero globals, zero TLS, zero
heap allocations; at function exit, observable memory matches the original bit-for-bit)
and **unconditionally guarded at runtime** (no trusted preconditions on aliasing, array
index bounds, or IEEE-754 special values).

## Measured Native AArch64 Performance

Measured on native 10-core Qualcomm AArch64 (`aarch64` Linux, pinned to CPU 0 with
`taskset -c 0`, interleaved A/B and B/A pairs) against Clang 15.0.7 `-O3`
(`QuantLib c7690e5a88017fce0ce806832256fcab92e676c3`, `libQuantLib.so.1.45.0`).
Full CSV: [`results.csv`](results.csv).

| Benchmark | Pairs | Original (median) | Patched (median) | Speedup (95% CI) | Wins |
| --- | ---: | ---: | ---: | ---: | ---: |
| `profileFdm (50x)` (steady-state Heston FDM) | 6 | 107.41 ms | 65.58 ms | **1.642×** `[1.613, 1.674]` | 6/6 |
| `testFdmHestonExpress` | 12 | 126.01 ms | 78.86 ms | **1.606×** `[1.528, 1.693]` | 12/12 |
| `testFdmHestonBarrier` | 12 | 118.17 ms | 76.72 ms | **1.561×** `[1.492, 1.740]` | 12/12 |
| `testFdmHestonAmerican` | 12 | 135.54 ms | 87.71 ms | **1.552×** `[1.487, 1.627]` | 12/12 |
| `testMcEngines` | 12 | 282.42 ms | 255.54 ms | **1.088×** `[1.025, 1.208]` | 11/12 |
| `profileMc (10x)` | 6 | 266.33 ms | 261.60 ms | 1.017× `[0.969, 1.080]` | 5/6 |
| `testQmcEngines` | 12 | 32.10 ms | 29.52 ms | 1.051× `[0.898, 1.163]` | 7/12 |
| `profileQmc (100x)` | 6 | 22.80 ms | 23.50 ms | 0.954× `[0.867, 1.063]` | 2/6 |

## The 7 Stateless Binary Optimizations

All 6 out-of-place kernels live in a single executable `PT_LOAD` segment appended at
`0x1f00000` (5,200 bytes = 1,300 AArch64 instructions, converting `PT_NOTE`), plus 4
in-place words in `SobolRsg::nextInt32Sequence`. Across the entire 39,615,008-byte
original ELF, only **57 bytes** are modified (`SameOutside` verified by `bind_binary.py`).

| # | Symbol | Patch | Technique | Runtime Safety Guards |
| --- | --- | --- | --- | --- |
| 1 | `TripleBandLinearOp::solve_splitting` (direct) | `0x19e6e5c -> nc_solve_direct` | **4-way scalar exact block-split Thomas** (hides `fdiv` latency without vector `fdiv.2d`) | `CHECK_DISJOINT` (9 pairs, incl. `rhs == temp_`), `CHECK_FINITE` (`a`, boundary `d/r`, post-sweep `beta/res`), `CHECK_NOT_NEGZERO`, `fcmp #0.0` (`u[m-1], l[m]`), zero-pivot fallback |
| 2 | `TripleBandLinearOp::solve_splitting` (indirect) | `0x19e6b40 -> nc_solve_indirect` | **4-column adjacent exact block-split Thomas** with contiguous `ldp`/`stp` | `CHECK_DISJOINT` (11 pairs), full 2D transpose verification `rev[k*L+j] == j*lines+k`, per-column boundary `fcmp #0.0` + `CHECK_FINITE` + `CHECK_NOT_NEGZERO`, fallback |
| 3 | `TripleBandLinearOp::apply` | `0x19ef468 -> nc_tb_apply` | Hoist `mesher_->layout()->size()` & `r.data_` + **2-way NEON `.2d` stencil** (`zip1.2d`, `fmul.2d`, `fmla.2d`) | `CHECK_DISJOINT` (10 pairs incl. metadata pointers), `cmp/ccmp #2, lo` index bounds `< n` with mid-loop scalar fallback |
| 4 | `NinePointLinearOp::apply` | `0x19eb1cc -> nc_np_apply` | **2-way NEON `.2d` 9-point stencil** in Clang's exact 9-term FMA order | `CHECK_DISJOINT` (18 pairs), `cmp/ccmp #2, lo` index bounds `< size` on all 8 neighbor arrays with mid-loop fallback |
| 5 | `TripleBandLinearOp::mult` | `0x19e32f4 -> nc_tb_mult` | **2-way NEON `.2d` loop** + 1-element scalar tail | `CHECK_DISJOINT` (15 pairs) |
| 6 | `SobolRsg::nextInt32Sequence` | In-place `0x1a24c48`, `0x1a24d4c` | Branchless `mvn w9, w8; rbit w9, w9; b; clz w9, w9` replacing bit-by-bit loop | Unconditional (exact for all 2³² values of `w8`) |
| 7 | `PathIndependentCache<double>::get` | `0x16c56a8 -> nc_cache_get` | Shrink-wrapped fast path (0 stack frame, 0 callee-saved spills) | Replays exact 6-instruction prologue (+ `mov x19, x0`) on cold throw exits `0x16c575c` and `0x16c58a8` |

## Formal Verification in Lean (`QuantLibExact`)

All proofs build with **zero `sorry`**, **zero warnings**, and **zero `native_decide`**
directly on NoCompiler's trusted `Arm64` ISA model (`Arm64.decode`, `Arm64.exec`,
`Arm64.Trusted.ISA.Float`, `Arm64.Memory`):

```bash
cd lean && lake build QuantLibExact
```

| Lean Module | What It Proves (Zero `sorry`) |
| --- | --- |
| [`lean/QuantLibExact/IEEE.lean`](lean/QuantLibExact/IEEE.lean) | Exact IEEE-754 double theorems on `Arm64.fpMul`, `Arm64.fpFma`, `Arm64.fp3Op`, `Arm64.simdFpThreeSame`: `thomas_forward_decouple`, `thomas_backward_decouple`, `simd_fmul2d_exact`, `simd_fmla2d_exact` |
| [`lean/QuantLibExact/Guards.lean`](lean/QuantLibExact/Guards.lean) | Soundness of `CHECK_DISJOINT` (`AddWithCarry64`), `Memory.read64`/`write64`/`read128`/`write128` framing & commutativity, `exec_zip1_2d` on `Arm64.exec`, `fcmp_zero_z_iff`, and `ccmp_lo_pair_sound` / `ccmp_lo_quad_sound` |
| [`lean/QuantLibExact/Sobol.lean`](lean/QuantLibExact/Sobol.lean) | Full machine-code equivalence (`sobol_machine_equiv`) on `Arm64.decode` + `Arm64.exec` for all 2³² inputs of `SobolRsg::nextInt32Sequence` |
| [`lean/QuantLibExact/Stencils.lean`](lean/QuantLibExact/Stencils.lean) | Full bit-exact loop equivalence (`tbMult_full_equiv`, `tbApply_full_equiv`, `npApply_full_equiv`) for arbitrary `n` and arbitrary memory (including out-of-bounds indices and aliasing) |
| [`lean/QuantLibExact/Thomas.lean`](lean/QuantLibExact/Thomas.lean) | Exact 4-way direct (`direct_fwd_4way_exact`, `direct_bwd_4way_exact`) and multi-column indirect (`transposePerm_inj`, `transposePerm_contiguous4`, `indirect_col_fwd_decouple`, `indirect_col_bwd_decouple`) block-split Thomas equivalence for both `result[0..n-1]` and `temp_[1..n-1]` |
| [`lean/QuantLibExact/Cache.lean`](lean/QuantLibExact/Cache.lean) | Decoded prologue/epilogue and cold-trampoline target proofs (`prologue_decode_exact`, `epilogue_decode_exact`, `cold_branch_targets_exact`, `spillFrame_restore_all`, `spillFrame_frame_outside`, `sp_roundtrip`) |
| [`lean/QuantLibExact/VerifyBinary.lean`](lean/QuantLibExact/VerifyBinary.lean) | Generated by `bind_binary.py` from the actual ELF files: kernel-checks `Arm64.decode` on all 1,300 placed segment words, all 6 branch hooks, all 5 original loop slices, and binds the exact Sobol & Cache ELF words + SHA-256 digests |

## Differential & Unit-Test Validation

- **QuantLib Boost.Test suite**: `51 / 51` test cases passed (`19` in `FdmLinearOpTests`, `32` in `EuropeanOptionTests`).
- **Adversarial bitwise check** ([`adversarial_check.cpp`](adversarial_check.cpp)): **`2,414,976 / 2,414,976` bytes bit-exact** between original and patched `.so`, covering:
  - Heston 200×100 (20,000-point) `apply`, `NinePoint::apply`, `solve_splitting` dir 0 & dir 1 (both `result` and `temp_`),
  - `-0.0`, `+Inf`, `qNaN`, and `sNaN` injected directly at split boundaries,
  - The exact aliasing counterexample (`rhs == temp_`, same `Array` object, both dir 0 & dir 1 — both `result` and `temp_` bit-exact),
  - Odd grid sizes (7×5 = 35),
  - Zero-pivot exception consistency (`QuantLib::Error`),
  - `SobolRsg` 65,536 draws (1D) + 4,096 draws (12D).

## Reproducing

```bash
# 1. Assemble & patch libQuantLib.so.1.45.0
python3 benchmarks/optimization/quantlib/exact/patch.py <orig-libQuantLib.so.1.45.0> <out_dir>

# 2. Audit ELF SameOutside & regenerate VerifyBinary.lean
python3 benchmarks/optimization/quantlib/exact/bind_binary.py <orig-libQuantLib.so.1.45.0> <out_dir>

# 3. Verify all Lean proofs (zero sorry)
cd lean && lake build QuantLibExact

# 4. Run paired native AArch64 benchmarks
python3 benchmarks/optimization/quantlib/exact/measure.py --orig-lib <orig_dir> --opt-lib <out_dir>
```
