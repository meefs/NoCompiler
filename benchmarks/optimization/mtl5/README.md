# MTL5 mixed-precision GEMM on AArch64

[MTL5](https://github.com/stillwater-sc/mtl5)'s `mult<Accumulator>` multiplies
matrices with a wider accumulator than its operands. This benchmark takes the
compiled MTL5 kernels (`-O3`), replaces them with faster AArch64 machine code,
and proves every replacement exactly equivalent to the compiled original with
`nocompiler equiv prove`.

## Summary

Per-call numbers for the generic build (the Cortex-A78AE build differs by at most
four original instructions and has the same cycles), and for the two kernels that
exist only in the Cortex-A78AE build:

| Kernel | Types | Proof | QEMU instructions per call | llvm-mca cycles per call |
| --- | --- | --- | --- | --- |
| GEMM row, K = 64 | int8 → int32 | exact, proved | 710 → 223 | 192.2 → 126.2 (−34 %) |
| GEMM row, K = 256 | int8 → int32 | exact, proved | 2,822 → 883 | 768.1 → 510.2 (−34 %) |
| GEMM row, K = 64 | float → double | exact, proved | 969 → 632 | 323.1 → 291.1 (−10 %) |
| GEMV 8 × 64 (Cortex-A78AE build) | int8 → int32 | exact, proved | 193 → 92 | 56.1 → 29.2 (−48 %) |
| Quad GEMM 8 × 8 tile, kp = 512 (Cortex-A78AE build) | int8 → int32 | exact, proved for every kp | 4,693 → 2,625 | 1,552.7 → 1,040.7 (−33 %) |

- **Same ISA only.** All numbers in this table compare the original and the
  optimized AArch64 code. No AArch64 hardware was available: the numbers are
  executed-instruction counts under QEMU and llvm-mca estimates for Cortex-A78AE,
  not hardware timings. The harness also runs natively on AArch64 Linux.
- **Exact equivalence only.** No rewrite reassociates or changes a rounding.
  Approximate rewrites were not obtained (see [Limitations](#limitations)).
- **Whole GEMM, n = 64, int8, K = 64:** the same MTL5 driver with the proved row
  runs 383,536 → 132,137 instructions and 129,155 → 74,379 llvm-mca cycles (−42 %).
- **Differential tests:** 4,000 boundary and random inputs per kernel and build,
  0 differ.
- **INT8 quad GEMM (`mult_quad`, SDOT):** the replacement of MTL5's 8 × 8 micro-kernel
  is proved with one loop cut, so the theorem holds for every panel depth and, through
  MTL5's kc = 512 blocking, for every K (126 s, once). On transformer layers with K = 768
  to 11,008 its calls run 44 % fewer instructions and 33 % fewer llvm-mca cycles. Whole
  products traced at reduced M and N, packing included: 14–26 % fewer instructions in
  prefill GEMM, 7 % in decode, where MTL5's GEMV path is 25–28× cheaper than any quad
  GEMM (see [Transformer shapes](#same-isa-transformer-shapes)).
- **FP16 → FP32 is not covered.** MTL5 has no hardware FP16 path to optimize, and
  NoCompiler's floating-point model covers binary32 and binary64 only.

## Kernels

[kernels.cpp](kernels.cpp) instantiates the MTL5 templates at fixed types and
sizes as `extern "C"` functions taking `(a, b, c)` pointers.

| Symbol | MTL5 function | Types | Shape |
| --- | --- | --- | --- |
| `mtl5_row_i8i32_k64` | `mult_acc_panel_row<8,8,int32_t,…>` | int8 × int8 → int32 | 1 × 64 row, 64 × 8 panel |
| `mtl5_row_i8i32_k256` | same | int8 × int8 → int32 | K = 256 |
| `mtl5_row_f32f64_k64` | same | float × float → double | K = 64 |
| `mtl5_gemv_i8i32_8x64` | `mult_generic<int32_t>` (matrix × vector) | int8 → int32 | 8 × 64 |
| `mtl5_quad_i8i32` | `gemm_quad_microkernel<int32_t, int8_t, int8_t, 8, 8>` (`mult_quad`) | int8 × int8 → int32 | 8 × 8 tile, any panel depth kp |

The row function is MTL5's GEMM inner kernel: it computes one row of C against
eight packed columns of B. The GEMM driver around it (packing and the loops over
panels and rows) is unchanged and is not part of the proof.

[quad.cpp](quad.cpp) builds `quad.so` with MTL5's micro-kernel of `mult_quad<int32_t>`,
taking its own arguments `(kp, Ap, Bp, C, ldc)` with alpha = 1: C(0..7, 0..7) += Ap·Bp over
kp values of k, from the quad-interleaved panels `pack_A_quad`/`pack_B_quad` write.
`mult_quad` runs it through `gemm_blocked` (kc = 512, mc = 64 on AArch64), one call
per 8 × 8 tile of C and kc block of K. It is built for Cortex-A78AE only: generic
Armv8-A has no dot product, and Highway's emulation there uses pairwise adds, which
NoCompiler does not model.

[build.sh](build.sh) builds two `original.so` files with zig 0.16 (clang 21)
`-O3`: one for generic Armv8-A and one with `-mcpu=cortex-a78ae` (Armv8.2-A with
the dot product). The build is byte-reproducible.

## What the optimized code changes

[candidates/gen.py](candidates/gen.py) writes the replacements. Each computes
every output with the same operations in the same order as the original.

| Kernel | Compiled original, per k | Replacement |
| --- | --- | --- |
| int8 row | one A byte: `ldrsb` + `dup` + 2 `sshll` + 2 `smlal`, loop | 16 A bytes per load, `sxtl` widening, SMLAL by element, straight-line |
| float → double row | `fcvt` + 4 `fcvtl` + 4 `fmla`, loop | 4 A values widened by one FCVTL pair, FMLA by element, straight-line |
| GEMV (Cortex-A78AE) | SDOT loop per row, x reloaded per row, one store per row | same SDOTs, x loaded once, the 8 sums stored by one store pair |
| quad micro-kernel (Cortex-A78AE) | per group of 4 k: 8 `ld1r` broadcasts of the A quads with their address arithmetic, 2 loads of B, 16 SDOT (36 instructions) | one `ldp` of the 8 A quads, one `ldp` of B, 16 SDOT by element (`v24.4b[i]`) (20 instructions); same loop, same accumulators, same row-by-row flush |

On Cortex-A78AE the `ld1r` broadcasts and the SDOTs compete for the two vector
pipes: llvm-mca gives 12.0 cycles per group for the original and 8.0, the SDOT
bound, for the replacement. Broadcasting with `dup` instead of `ld1r` gains nothing
(12.0). The original also zeroes the 16 accumulators twice; the replacement once.

The float row gains less because its four accumulator chains of 64 dependent
FMLAs stay as they are: splitting them would change the rounding.

The generic build's GEMV has no replacement. The best candidate ran fewer
instructions (233 → 220) but more llvm-mca cycles (100.2 → 101.2).

## Proofs

[prove.sh](prove.sh) runs, for each build and kernel:

```
nocompiler equiv prove $WORK/VARIANT/LIB.so:SYMBOL candidates/SYMBOL.s:SYMBOL \
    --cert certs/{row,gemv,quad-loop}.rel --patched $WORK/VARIANT/SYMBOL.so
```

LIB is `original` (the row and GEMV kernels) or `quad` (the quad micro-kernel).

This writes the replacement into a copy of the library and proves two theorems
in Lean:

- `RelCheck.deployed_equiv`: entered at the original address, the original and
  the patched code are partially equivalent: same `c` bytes, same memory
  elsewhere, same return.
- `RelCheck.outside_zone`: the two files are the same outside the changed bytes.

The replacement goes into the original's bytes when it fits, otherwise into a new
`PT_LOAD` segment with a branch at the original entry.

| Build | Kernel | Precondition | Placement | Proof time |
| --- | --- | --- | --- | --- |
| generic | `mtl5_row_i8i32_k64` | none | new segment, 888 B | 8.5 s |
| generic | `mtl5_row_i8i32_k256` | none | new segment, 3,528 B | 68.2 s |
| generic | `mtl5_row_f32f64_k64` | none | new segment, 2,524 B | 6.5 s |
| cortex_a78ae | `mtl5_row_i8i32_k64` | none | new segment, 888 B | 6.8 s |
| cortex_a78ae | `mtl5_row_i8i32_k256` | none | new segment, 3,528 B | 79.3 s |
| cortex_a78ae | `mtl5_row_f32f64_k64` | none | new segment, 2,524 B | 9.6 s |
| cortex_a78ae | `mtl5_gemv_i8i32_8x64` | y disjoint from A and x | in place, 368 B | 115.9 s |
| cortex_a78ae | `mtl5_quad_i8i32` (`quad.so`) | none | in place, 340 B | 126.0 s |

The original equivalence timings exclude the separate SIMD replay. They are wall-clock on a shared, heavily loaded 16-core x86-64 host (the last
run of each). Every run reports `"status":"proved"` with no `sorryAx`. The quad
theorem is about MTL5's micro-kernel for every kp and ldc, so this one 126 s proof
covers all the transformer shapes below.

Details:

- The row and GEMV certificates have no cuts: the checker unrolls the original's
  constant-trip loop. [certs/row.rel](certs/row.rel) has no precondition.
  [certs/gemv.rel](certs/gemv.rel) assumes y is disjoint from A and x, because
  the original stores y(r) before it reads row r + 1.
- Hypotheses: each file's code is in memory at its link-time address and is
  executable. Axioms: `propext`, `Classical.choice`, `Quot.sound` and the
  `native_decide` auxiliaries. No hand-written Lean.
- [certs/quad-loop.rel](certs/quad-loop.rel) has one cut, at the two loop heads. It
  binds the loop counter, the A and B pointers and the 64-bit halves of the 16
  accumulators (the same registers on both sides). kp and ldc are inputs, so the one
  theorem covers every panel depth and leading dimension, and its time does not grow
  with K.
- The quad replacement keeps the original's save of d8 below sp around the loop
  (two instructions per call), so the two memories agree at the cut. Without it, the
  loads of A and B would need a precondition that the panels do not overlap that
  stack word. `prove.sh` allows exactly this `str`/`ldr d8` pair of v8–v15 names.
- The float row is exact because FP operations are uninterpreted in the exact
  check: the same operations on the same operands in the same order are required.
- [check-negative.sh](check-negative.sh) checks that five wrong candidates are
  rejected: a wrong SMLAL lane, FMUL instead of FMLA from +0.0 (−0.0 vs +0.0), the
  two output halves swapped, a quad SDOT reading the wrong A quad, and the quad loop
  stepping B by half a group. All five are rejected, in 7–18 s each.

**Checker extension.** The original quad kernel reads A through `ld1r` (32-bit
lanes, held as a masked 32-bit load), the replacement through `ldp` (bytes). The
lane reader `cutT` (lean/NoCompiler/ISA/AArch64/Rel/VecExec.lean) turned a byte cut of
an unsigned load into the load of that byte, but not of a masked load, so the two
sides' bytes did not meet. It now does when the mask keeps the cut bits; the
soundness theorem `cutT_W` (SoundVec.lean) is proved for the new case. Regression:
examples/equivalence/a64/dot_bcast_l.s against dot_elem_r.s is proved and against
dot_elem_wrong.s (the wrong element) is not
(crates/nocompiler-cli/tests/verification.rs, `a64_dot_by_element_meets_ld1r_broadcast`).

**Callee-saved SIMD registers.** An earlier GEMV replacement corrupted the
caller's floating-point values while passing the output comparison. After
`equiv prove`, [prove.sh](prove.sh) now requires a second proof using
[check-saved.sh](check-saved.sh). It reuses the emitted code, domains, entry
points and preconditions. The theorem `candidate_preserves_d8_d15` compares
the low 64 bits of v8–v15 on candidate return with their entry values whenever
both runs finish. This permits changes to volatile registers and flags.
For the quad loop, [SavedD.lean.inc](SavedD.lean.inc) strengthens the cut
with the entry d8 spill and unchanged d9–d15. The checker verifies the
strengthened cut on entry and on the back edge. The proof uses `native_decide`.
The shell name check and differential harness give additional diagnostics.

## Measurements

### Same ISA: whole GEMM

[mca.py](mca.py) traces one GEMM between two markers under QEMU and runs llvm-mca
on the trace. *original* and *optimized* are the same MTL5 driver around the two
libraries. *quad original* and *quad optimized* are MTL5's serial quad nest
(`gemm_blocked`: pack A and B, one micro-kernel call per 8 × 8 tile and kc block,
edge tiles through a zeroed tile) around the two quad libraries
([harness/prefill.cpp](harness/prefill.cpp)). The `mtl5-*` rows are MTL5's own
paths, compiled into the harness with the same compiler and flags (see
[MTL5's paths](#mtl5s-paths)).

Cortex-A78AE build, n = 64. Executed instructions, with llvm-mca cycles in
parentheses when the trace is at most 600,000 instructions:

| Path | int8, K = 64 | int8, K = 256 | float → double, K = 64 |
| --- | --- | --- | --- |
| original | 383,536 (129,155 cyc) | 1,497,136 | 515,044 (187,291 cyc) |
| optimized | 132,137 (74,379 cyc) | 502,313 (274,667 cyc) | 341,487 (163,815 cyc) |
| mtl5-generic | 370,916 (114,420 cyc) | 1,430,873 | 492,840 (170,722 cyc) |
| mtl5-blocked | 1,888,383 | 2,581,637 | 2,057,140 |
| mtl5-quad | 1,757,737 | 2,056,623 | — |
| quad original | 97,375 (32,193 cyc) | 365,007 (112,001 cyc) | — |
| quad optimized | 79,751 (28,455 cyc) | 298,227 (95,023 cyc) | — |

Cortex-A78AE build, n = 256, executed instructions only:

| Path | int8, K = 64 | float → double, K = 64 |
| --- | --- | --- |
| original | 5,999,662 | 8,111,068 |
| optimized | 1,977,386 | 5,333,976 |
| mtl5-generic | 5,215,614 | 7,644,991 |
| mtl5-blocked | 4,536,110 | 6,754,512 |
| mtl5-quad | 2,500,936 | — |
| quad original | 914,778 | — |
| quad optimized | 632,186 | — |

The generic build gives the same picture (int8, K = 64, n = 64: 381,431 → 132,083
instructions, 128,613 → 74,369 cycles). All paths give bit-identical C on these
matrices.

Reading these numbers:

- The proved int8 row runs 2.9–3.2× fewer instructions than the compiled original,
  per call and in the whole GEMM. SMLAL issues on one pipe on Cortex-A78AE, which
  bounds the replacement.
- At n = 64, MTL5's blocked and quad paths execute 4.6–4.9× more instructions than
  the original, because packing and dispatch dominate a small problem.
- `mtl5-quad` and *quad original* run the same nest, but `mtl5-quad` adds a constant
  1.57 M instructions at every shape: its first call in a process detects the cache
  hierarchy (parsing `/sys`) to derive kc and mc. The quad nest uses MTL5's
  compile-time AArch64 blocking (kc = 512, mc = 64).
- The quad nest with the proved micro-kernel runs the fewest instructions of all paths
  at these shapes: 1.7× fewer than the proved row at n = 64, K = 64 and 3.1× fewer at
  n = 256.
- Instruction counts are not time. One SDOT does 16 multiply-adds, and cache
  blocking pays off only at sizes and memory hierarchies that QEMU does not model.
  Which path is fastest on a Cortex-A78AE needs a hardware run.
- QEMU wall-clock times are emulation times and are not reported as speedups. For
  example, the float row replacement runs fewer instructions but is slower under QEMU.

### Same ISA: the quad micro-kernel

Cortex-A78AE build, one call of `mtl5_quad_i8i32` (an 8 × 8 tile of C):

| Panel depth kp | Instructions | llvm-mca cycles per call |
| --- | --- | --- |
| 64 | 661 → 385 | 208.7 → 144.7 (−31 %) |
| 256 | 2,389 → 1,345 | 784.7 → 528.7 (−33 %) |
| 512 (MTL5's kc) | 4,693 → 2,625 | 1,552.7 → 1,040.7 (−33 %) |

- Per group of four k: 36 → 20 instructions and 12.0 → 8.0 cycles. A call costs
  85 + 36·kp/4 instructions in the original and 65 + 20·kp/4 in the replacement:
  the counts have no data-dependent branch.
- 8.0 cycles per group is the throughput bound of 16 SDOTs on two vector pipes, so
  further rewrites of this tile cannot gain under this model.

### Same ISA: transformer shapes

Each linear layer of a transformer multiplies the activations of M tokens (M × K, int8)
by a weight matrix (K × N, int8) into int32. In prefill, M is the prompt length and
the product is a GEMM; in decode, M is one token (or a few, with batching or
speculation) and the product is GEMV-like. K is the model or FFN width.

| | Layer | Full M × K × N | Traced M × K × N | M·N reduced by |
| --- | --- | --- | --- | --- |
| G1 | BERT-base / GPT-2 fused QKV, one token | 1 × 768 × 2,304 | 1 × 768 × 2,304 | — |
| G2 | Llama-2-7B q_proj, one token | 1 × 4,096 × 4,096 | 1 × 4,096 × 4,096 | — |
| G3 | Llama-2-7B q_proj, 4 tokens | 4 × 4,096 × 4,096 | 4 × 4,096 × 1,024 | 4× |
| P0 | one kc block (synthetic) | 64 × 512 × 64 | 64 × 512 × 64 | — |
| P1 | BERT-base fused QKV, 128 tokens | 128 × 768 × 2,304 | 128 × 768 × 128 | 18× |
| P2 | BERT-base FFN up, 128 tokens | 128 × 768 × 3,072 | 128 × 768 × 128 | 24× |
| P3 | BERT-base FFN down, 128 tokens | 128 × 3,072 × 768 | 128 × 3,072 × 32 | 24× |
| P4 | BERT-large attention projection, 256 tokens | 256 × 1,024 × 1,024 | 128 × 1,024 × 128 | 16× |
| P5 | Llama-3.2-1B q_proj, 256 tokens | 256 × 2,048 × 2,048 | 64 × 2,048 × 128 | 64× |
| P6 | Llama-2-7B q_proj, 512 tokens | 512 × 4,096 × 4,096 | 64 × 4,096 × 64 | 512× |
| P7 | Llama-2-7B down_proj, 512 tokens | 512 × 11,008 × 4,096 | 32 × 11,008 × 64 | 1024× |
| R | ragged M and N (synthetic) | 77 × 768 × 201 | 77 × 768 × 201 | — |

- K is kept: the micro-kernel sees K only as the panel depths of its calls (kc blocks of
  512 and the remainder). M and N are reduced, which changes the number of 8 × 8 tiles
  (and the ragged edges), not the work per tile.
- Tracing runs at about 0.1–0.3 M instructions per second on this host, and llvm-mca
  was given traces of at most 8 M instructions. P6 at full size runs 1.23 G
  micro-kernel instructions in *quad original* alone: hours per path.
- G2, G3: the Llama-2-7B `q_proj` at one and four tokens. R: M and N not multiples of 8.

Executed instructions of the whole product (packing, driver, micro-kernel) at the traced
shapes, in millions. *Change* is quad optimized against quad original; *micro-kernel
share* is the original micro-kernel's part of quad original:

| | Traced shape | mtl5-generic | mtl5-blocked | mtl5-quad | mtl5-gemv | quad original | quad optimized | Change | Micro-kernel share |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| G1 | 1 × 768 × 2,304 | 27.22 | 22.95 | 15.02 | 0.49 | 13.46 | 12.56 | −7 % | 15 % |
| G2 | 1 × 4,096 × 4,096 | 257.98 | 204.07 | 128.98 | 4.28 | 127.28 | 118.81 | −7 % | 15 % |
| G3 | 4 × 4,096 × 1,024 | 78.66 | 52.64 | 33.77 | — | 32.08 | 29.96 | −7 % | 15 % |
| P0 | 64 × 512 × 64 | 2.84 | 3.44 | 2.39 | — | 0.72 | 0.59 | −18 % | 42 % |
| P1,P2 | 128 × 768 × 128 | 15.62 | 11.01 | 4.81 | — | 3.08 | 2.29 | −26 % | 59 % |
| P3 | 128 × 3,072 × 32 | 15.57 | 12.82 | 6.51 | — | 4.95 | 4.16 | −16 % | 36 % |
| P4 | 128 × 1,024 × 128 | 20.81 | 14.09 | 5.82 | — | 4.09 | 3.03 | −26 % | 59 % |
| P5 | 64 × 2,048 × 128 | 22.64 | 14.86 | 6.50 | — | 4.93 | 3.87 | −21 % | 49 % |
| P6 | 64 × 4,096 × 64 | 22.63 | 15.85 | 7.44 | — | 5.77 | 4.71 | −18 % | 42 % |
| P7 | 32 × 11,008 × 64 | 35.41 | 23.14 | 11.60 | — | 10.02 | 8.59 | −14 % | 32 % |
| R | 77 × 768 × 201 | 15.60 | 11.31 | 4.98 | — | 3.25 | 2.44 | −25 % | 57 % |

llvm-mca cycles of the whole product, where the trace is at most 8 M instructions:

| | Traced shape | quad original | quad optimized | Change |
| --- | --- | --- | --- | --- |
| P0 | 64 × 512 × 64 | 0.22 M | 0.19 M | −15 % |
| P1,P2 | 128 × 768 × 128 | 0.97 M | 0.77 M | −21 % |
| P3 | 128 × 3,072 × 32 | 1.48 M | 1.28 M | −14 % |
| P4 | 128 × 1,024 × 128 | 1.28 M | 1.02 M | −21 % |
| P5 | 64 × 2,048 × 128 | 1.51 M | 1.25 M | −18 % |
| P6 | 64 × 4,096 × 64 | 1.74 M | 1.48 M | −15 % |

- The proved micro-kernel shortens every product: the difference between *quad
  original* and *quad optimized* equals the closed-form micro-kernel difference below
  to within 40 instructions at every traced shape.
- At the traced shapes the whole product runs 14–26 % fewer instructions and 14–21 %
  fewer llvm-mca cycles in GEMM (P rows). The packing of A and B is the same code in
  both, and at reduced M and N it is a large share: the micro-kernel is 32–59 % of
  *quad original*. Packing grows with M·K + K·N and the micro-kernel with M·N·K, so the
  share is larger at the full shapes; the full-shape packing was not traced.
- *quad original* reproduces MTL5's `mult_quad`: without its one-time 1.57 M setup,
  `mtl5-quad` runs 0–5 % more instructions (13 % at P0). *quad optimized* runs 2.7–5.8×
  fewer instructions than `mtl5-blocked` in GEMM.
- R (M = 77, N = 201, neither a multiple of 8): edge tiles go through a zeroed 8 × 8
  tile, so 80 × 208 = 16,640 entries are computed for 15,477; all paths agree bit for bit.

- Decode (G rows) is a different problem. At M = 1, MTL5's GEMV path (`mult(W, x, y)`,
  W stored N × K) runs 0.49 M (G1) and 4.28 M (G2) instructions, 25–28× fewer than
  *quad optimized*. A quad GEMM packs all of B (K × N bytes) on every call and fills
  8 rows of each tile for one useful row. The micro-kernel is only 15 % of *quad
  original* there, so the proved replacement saves 7 % (also at M = 4, G3, where the
  GEMV path does not apply).
- For decode, the GEMV path is the one to optimize. The proved GEMV replacement of the
  first stage covers its 8 × 64 wrapper only, not these shapes.

The micro-kernel calls of the full shapes follow from the per-call counts (exact: a call
costs 85 + 36·kp/4 instructions in the original and 65 + 20·kp/4 in the replacement,
and llvm-mca gives 16.7 + 12·kp/4 and 16.7 + 8·kp/4 cycles back to back) and from the
blocking (kc = 512):

| | Full M × K × N | Calls | Instructions | llvm-mca cycles |
| --- | --- | --- | --- | --- |
| G1 | 1 × 768 × 2,304 | 576 | 2.0 M → 1.1 M (−44 %) | 0.7 M → 0.5 M (−33 %) |
| G2 | 1 × 4,096 × 4,096 | 4,096 | 19.2 M → 10.8 M (−44 %) | 6.4 M → 4.3 M (−33 %) |
| G3 | 4 × 4,096 × 4,096 | 4,096 | 19.2 M → 10.8 M (−44 %) | 6.4 M → 4.3 M (−33 %) |
| P0 | 64 × 512 × 64 | 64 | 0.3 M → 0.2 M (−44 %) | 0.1 M → 0.1 M (−33 %) |
| P1 | 128 × 768 × 2,304 | 9,216 | 32.6 M → 18.3 M (−44 %) | 10.8 M → 7.2 M (−33 %) |
| P2 | 128 × 768 × 3,072 | 12,288 | 43.5 M → 24.4 M (−44 %) | 14.4 M → 9.6 M (−33 %) |
| P3 | 128 × 3,072 × 768 | 9,216 | 43.3 M → 24.2 M (−44 %) | 14.3 M → 9.6 M (−33 %) |
| P4 | 256 × 1,024 × 1,024 | 8,192 | 38.4 M → 21.5 M (−44 %) | 12.7 M → 8.5 M (−33 %) |
| P5 | 256 × 2,048 × 2,048 | 32,768 | 153.8 M → 86.0 M (−44 %) | 50.9 M → 34.1 M (−33 %) |
| P6 | 512 × 4,096 × 4,096 | 262,144 | 1.23 G → 688.1 M (−44 %) | 407.0 M → 272.8 M (−33 %) |
| P7 | 512 × 11,008 × 4,096 | 720,896 | 3.31 G → 1.85 G (−44 %) | 1.09 G → 733.5 M (−33 %) |
| R | 77 × 768 × 201 | 520 | 1.8 M → 1.0 M (−44 %) | 0.6 M → 0.4 M (−33 %) |

**Overflow.** Both kernels sum the products into int32 lanes that wrap modulo 2^32,
with the same groups of four products added to the same accumulators in the same
order. The theorem is about 32-bit words, so the optimized C equals the original C
for every input, whether a sum overflows or not. A·B alone cannot overflow for
K < 131,072 (each |a·b| ≤ 2^14), but C += A·B can when C already holds large values.

### Different hardware: MTL5's backends on x86-64

This is MTL5's own backend speedup on another ISA, not a NoCompiler result, and is
not comparable with the tables above. MTL5's paths built natively with Highway on
an AMD EPYC 9R14 (zig `-mcpu=native`, best of 20 rounds), GOP/s at n = 512:

| Kernel | mtl5-generic | mtl5-blocked | mtl5-quad |
| --- | --- | --- | --- |
| int8 → int32, K = 64 | 30.8 | 67.2 | 139.6 |
| int8 → int32, K = 256 | 38.4 | 68.6 | 146.0 |
| float → double, K = 64 | 18.3 | 41.8 | — |

### Differential tests

`measure` calls each kernel of each build 4,000 times on boundary and random inputs
(int8 extremes; for float also NaN, ±∞, ±0 and subnormals). It compares outputs bit
for bit with guard bytes around them and compares d8–d15 across the call. The quad
kernel's cases also vary kp (0, 1, 3, 4, 6, 64, 100, 512) and ldc (8, 9, 13, 16, 64)
over a C prefilled with random values, gaps between rows included. Every kernel and
build: 0 of 4,000 differ. [harness/prefill.cpp](harness/prefill.cpp) computes every
traced transformer shape and 64 × 64 × 64, 64 × 256 × 64, 256 × 64 × 256 with every
path: all bit-identical. The earlier v8–v15 GEMV library fails all
4,000 on the d8–d15 check.

## Limitations

- Each theorem is function-level partial equivalence of one kernel: runs of the
  original and the optimized function that both finish, from the same input
  meeting the precondition, end with the same outputs and memory. Termination,
  memory safety, FPSR and whole-program behaviour
  are outside it.
- The GEMM driver is not proved, and that the GEMM result follows from the per-row
  theorem is not machine-checked. This includes MTL5's `gemm_blocked` around the quad
  micro-kernel: the packing, the kc blocks of K, the edge tiles.
- Each optimized library replaces one kernel. A library with every kernel replaced
  is not built.
- The row and GEMV wrappers fix K and the shapes; other sizes need new wrappers and
  candidates. The quad micro-kernel takes kp and ldc as arguments.
- No approximate rewrite. Splitting the float row's accumulation chains would cut
  latency but reassociates, so it needs `equiv prove --approx`, which does not fit
  this kernel: its inputs and outputs must all have the same width (here binary32 in,
  binary64 out), it describes a loop with one accumulator register (the original has
  four vector accumulators), and it takes no certificate.
- A 4-row tile replacement (reusing the panel across rows) was proved at K = 16 but
  took 352 s because of the alias cases between rows, so the proved unit is one row.
- The quad micro-kernel is not optimized for the generic Armv8-A build (no dot
  product; Highway's emulation uses pairwise adds, which NoCompiler does not model).
- The quad replacement keeps a save and restore of d8 that it does not need (two
  instructions per call; see [Proofs](#proofs)).
- A straight-line quad replacement for a fixed kp = 64, proved without cuts, did not
  finish the first Lean stage in ten minutes and was stopped. The loop proof with one
  cut (126 s, every kp) replaced it; per call the two run the same cycles.
- Two wrong quad flushes (C stepped by two rows; the halves of a row swapped) are not
  accepted, but are not rejected in reasonable time either: their counterexamples go
  through the alias cases of eight C rows with ldc symbolic. The first exhausted the
  checker's 8 GB in 150 s, the second was stopped after ten minutes. Errors in the loop
  are rejected at the cut in seconds.
- The row kernels are not blocked over K: MTL5's generic path calls them with the
  whole K, so large K needs a new instantiation and a proof that unrolls all of it
  (K = 256: 80–96 s). Large K is covered by the quad micro-kernel.
- The transformer shapes are traced with M and N reduced; the full shapes are covered
  by exact micro-kernel totals only, not by a trace of packing and driver. R has no
  cycle estimate (llvm-mc stalled on its trace and was stopped).
- *quad original* and *quad optimized* use MTL5's compile-time AArch64 blocking. On
  hardware, `mult_quad` derives kc and mc from the detected caches (under QEMU, from
  the host's), so its kernel calls can have other depths. The theorem covers any depth.
- The generic-build GEMV candidate without v8–v15 did not finish its first Lean
  stage in ten minutes and was stopped. A GEMV negative test without the `sep` lines
  is not run for the same reason.

## Background

### MTL5's paths

With an explicit accumulator, `mult<Acc>` never calls BLAS.

- **mtl5-generic** (default): `mult_generic_par` → `mult_acc_panel_rows`. Eight
  columns of B are packed k-major into a panel, and `mult_acc_panel_row<8, 8, Acc, AT>`
  computes `c += Acc(a) * Acc(b)` with k ascending. This is the path optimized here.
- **mtl5-blocked**: with `MTL5_NATIVE_FAST_GEMM` and Highway, float → double and
  int8/int16 → int32 go to `gemm_blocked` (packing, widening on load, Highway
  micro-kernels).
- **mtl5-quad**: `mult_quad<Acc>`, the explicit int8 dot-product (SDOT/VNNI) kernel.
- Matrix × vector goes through `mult_generic_rows`.

MTL5 runs int8/int16 → int32 and float → double in hardware types. FP16 and BF16
exist only as Universal software number types (mp-blas, `sw::universal::half`).

### Synapse

Synapse (a GGUF inference engine on MTL5) does its q8_0 matrix-vector products as
int8 block dot products with FP16 block scales. The int8 part has the shape of
`mtl5_gemv_i8i32_8x64`; the FP16 scales are outside the FP model.

### Adding backends

`kernels.cpp` holds the fixed-shape entry points, `build.sh` one `original.so` per
compiler baseline, and [harness/backends.cpp](harness/backends.cpp) a table of
paths. A cuBLAS, rocBLAS, MPS or Vulkan backend adds paths to that table and
reports into the same result files as a different-hardware reference. It gets no
NoCompiler rewrite, which works on CPU machine code only.

## Reproduce

Pinned sources (read only, [fetch.sh](fetch.sh)): MTL5 `06e75c97` and Highway 1.4.0
`2607d3b5` (MTL5's own pin). With `ALL=1` also mp-blas `7595fcc9` and Synapse
`b43d613c` (surveyed, not built).

```
export WORK=~/work/nc-mtl5 NOCOMPILER=$PWD/../../../target/release/nocompiler
./fetch.sh && ./build.sh                 # originals, sha256 below
./prove-all.sh                           # $WORK/VARIANT/SYMBOL.{so,prove.log,prove.status}
./check-negative.sh
source ../rust-crates/cross-env.sh       # on x86-64: CC and RUNNER for AArch64
LLVM_MCA=llvm-mca ./measure.sh           # $WORK/results/
```

`measure.sh` takes `PARTS` (diff, kernel, gemm, prefill), `SYMBOLS`, `QUAD_KP` and
`PREFILL_SHAPES`; the whole-product cycle table used `MCA_MAX=8000000` (about 1 min and
3–5 GB per trace). On AArch64 hardware, timings of the full transformer shapes:
`$WORK/prefill-cortex_a78ae $WORK/cortex_a78ae 20 128x768x2304 512x4096x4096 …`
(built by the prefill part).

`build.sh` with zig 0.16.0 and ld.lld 15.0.7 gives, from any `$WORK`:

```
6e654fe03b37e1173f6a473b4095d44539e7371a11c27bb6ceec6f04909e44d5  generic/original.so
76ea56aad8afc55f237d061d59c1e9eb9fa0bb790465b8f762ca1603b3d2bfb5  cortex_a78ae/original.so
c959a9c0dccf410e7c05e1e480f9b4cffdb9b7b427b2aae7b6a4a43f35d36b12  cortex_a78ae/quad.so
```

| Build | Kernel | Patched sha256 |
| --- | --- | --- |
| generic | `mtl5_row_i8i32_k64` | `607578cf…9f69ba2d` |
| generic | `mtl5_row_i8i32_k256` | `e35f9f34…b58a9eab` |
| generic | `mtl5_row_f32f64_k64` | `a5f844e8…5ca00721` |
| cortex_a78ae | `mtl5_row_i8i32_k64` | `3e381962…11ca831c` |
| cortex_a78ae | `mtl5_row_i8i32_k256` | `9573b373…0dca88b8` |
| cortex_a78ae | `mtl5_row_f32f64_k64` | `e8254c2c…608a1a68` |
| cortex_a78ae | `mtl5_gemv_i8i32_8x64` | `257e6af8…2357e6ee` |
| cortex_a78ae | `mtl5_quad_i8i32` | `4784164d…d8f3f8a1` |
