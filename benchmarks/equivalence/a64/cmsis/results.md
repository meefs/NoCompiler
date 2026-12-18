# Historical CMSIS-DSP f32 bound exploration (AArch64 clang)

The 90 rows below contain 71 accepted comparisons with other variants,
9 accepted self-comparisons and 10 failures. The experiment searched for
tolerances. It did not measure how many candidates met a fixed accuracy target.
Distinct variant names do not establish different code or a speedup. The old
harness compiled the test objects separately, omitted some assumptions and
failed attempts, and did not detect non-finite output reliably. Treat the
timings and observed errors as historical data. See [the current protocol](README.md)
for fixed-tolerance verification on the executed ELF.


Each candidate against the portable reference (ref: -O2, no vectorization, no contraction): 10
functions × 9 variants, N = 1000, elements in [-1, 1]; observed error under qemu, 2000 random
trials. Historical settings (REL_TIMEOUT 300 s for dot_prod..rms, 120 s for the
map functions, unroll and neon rerun at 120 s; after a timeout no other lane hint is tried).

Accepted in the original search (80): ref and fma for all 10 functions but mean/rms, i.e. dot_prod, power (bound 0.12 at
N = 1000; observed 1.1e-5 / 9.2e-5 for fma) and the six map functions (scale, offset, add, mult,
negate, abs: bound ~0, the same operations), 3-6 s each; since P2a the unroll variant
(ARM_MATH_LOOPUNROLL: counter `n >> 2`, four elements per iteration, remainder loop `n & 3`) of
the same 8 functions, with the trip count a multiple of 4 (`--fp-trip-multiple 4 --fp-unroll 4`;
with a typed signature `where 4 | n` it is entailed, examples/equivalence/a64/fp_typed_u_*.s),
5-7 s each; the neon variant (ARM_MATH_NEON: a `.4s` loop counting `n >> 2`, a straight-line
remainder skipped when 4 | n, `--fp-trip-multiple 4 --fp-lanes 1:4`) of add, mult, abs (vector
`fabs`: `cov_vFp1`; bound ~0, 4-5 s) and dot_prod, power (four partial sums added after the loop
with `ext #8`/`faddp`/`faddp`: bound 0.12 as the scalar loop's; observed 4.2e-5 / 6.1e-4); and,
with no trip multiple, clang's vector loop with a scalar remainder entered also from the start
(n small, or overlapping arrays): vec2/vec2fast/vec4fast of scale, offset (the input broadcast
by `dup`), add, mult, negate, abs (bound ~0, or 1.2e-7 / 2.4e-7 for mult/add vec2fast and
vec4fast, whose fadd/fmul swap operands; 17-300 s, most of it the map bound search) and vec2fast/vec4fast of dot_prod and power (the lanes merged
once by `faddp` before the remainder: bound 0.24 / 0.48, against 0.12 for the scalar loop; 15-27
s; vec2 too, whose accumulator starts from a `.rodata` constant pool `(+0, -0)`, read from the
image and assumed, `rodata_zeros`); o3fast of dot_prod and power (two `.4s` accumulators, eight lanes
merged before the remainder: bound 0.99; 35 s); o3 of dot_prod and power (`--fp-unroll 8`: the
lanes added to a scalar accumulator in order, the reference's bound 0.12; 35 s); mean ref and fma (the
sum divided by the count, `ucvtf` of a count from 1 to N assumed: bound 0.12, loose, the
difference for N elements over the least count; 4 s); mean o3, neon (unrolled twice, the
pointer one element ahead: `--fp-unroll 2`; 0.12, 17 s), vec2, vec2fast (0.24, 17 s), vec4fast
(0.49, 26 s), o3fast (two `.4s` registers, the pointer 16 bytes ahead; 1.0, 32 s): the lanes
merged before the division, the remainder loop branching back to the exit block (a `ret` ends the
path); and o3/o3fast of the six map functions with neon of scale, offset, negate (eight elements per
iteration in two `.4s` registers, the pointers 16 bytes ahead: `--fp-lanes 1:8`; accepted at
EPS = 1e-6, the bound not searched; 60-120 s, two sampling rounds for eight elements per
iteration, 150-250 s before). All needed 32-bit trip counters (`uint32_t blockSize`, `subs w2`): before `loopFacts` every
pair was rejected at stage 1.

Not proved, by cause (from the code and the checker's explanation):
- rms/neon: two accumulators.
- mean unroll: the quotient counter (`lsr w8, w1, #2`) with the remainder counting `n & 3`
  (no cut pair).
- rms: an FCMP branch on the mean (`b.lt`) and the square root's NaN check (`fcmp s0, s0; b.vs`)
  to a call of `sqrtf` (branches on floating-point predicates are not decided), a stack frame;
  rms/unroll two accumulators.

| function | candidate | verdict | lanes | bound | proof s | observed abs | observed rel | cause |
|---|---|---|---|---|---|---|---|---|
| dot_prod | ref | accept |  | 0.12 | 3 | 0 | 0 |  |
| dot_prod | fma | accept |  | 0.12 | 3.5 | 1.1e-05 | 0.0002 |  |
| dot_prod | unroll | accept |  | 0.12 | 4.9 | 0 | 0 |  |
| dot_prod | o3 | accept | unroll8 | 0.12 | 36 | 0 | 0 |  |
| dot_prod | o3fast | accept | 1:8 | 0.99 | 94 | 4.2e-05 | 0.00033 |  |
| dot_prod | neon | accept |  | 0.12 | 3.9 | 4.2e-05 | 0.00051 |  |
| dot_prod | vec2 | accept | 1:2 | 0.24 | 18 | 4.6e-05 | 0.00035 |  |
| dot_prod | vec2fast | accept | 1:2 | 0.24 | 17 | 4.2e-05 | 0.00035 |  |
| dot_prod | vec4fast | accept | 1:4 | 0.48 | 27 | 3.8e-05 | 0.00099 |  |
| power | ref | accept |  | 0.12 | 2.9 | 0 | 0 |  |
| power | fma | accept |  | 0.12 | 2.8 | 9.2e-05 | 2.7e-07 |  |
| power | unroll | accept |  | 0.12 | 4.9 | 0 | 0 |  |
| power | o3 | accept | unroll8 | 0.12 | 31 | 0 | 0 |  |
| power | o3fast | accept | 1:8 | 0.99 | 90 | 0.00058 | 1.7e-06 |  |
| power | neon | accept |  | 0.12 | 3.1 | 0.00061 | 1.8e-06 |  |
| power | vec2 | accept | 1:2 | 0.24 | 16 | 0.00064 | 2e-06 |  |
| power | vec2fast | accept | 1:2 | 0.24 | 16 | 0.00064 | 2e-06 |  |
| power | vec4fast | accept | 1:4 | 0.48 | 25 | 0.00061 | 1.8e-06 |  |
| mean | ref | accept | - | 0.12 | 3.7 | 0 | 0 |  |
| mean | fma | accept | - | 0.12 | 3.7 | 0 | 0 |  |
| mean | unroll | cert-error |  |  |  | 0 | 0 | rejected at stage 1 |
| mean | o3 | accept | unroll2 | 0.12 | 17 | 0 | 0 |  |
| mean | o3fast | accept | 1:8 | 1 | 32 | 8.9e-08 | 0.00058 |  |
| mean | neon | accept | unroll2 | 0.12 | 17 | 0 | 0 |  |
| mean | vec2 | accept | 1:2 | 0.24 | 17 | 7.8e-08 | 0.0013 |  |
| mean | vec2fast | accept | 1:2 | 0.24 | 17 | 7.8e-08 | 0.0013 |  |
| mean | vec4fast | accept | 1:4 | 0.49 | 26 | 6.3e-08 | 0.0012 |  |
| rms | ref | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| rms | fma | cert-error |  |  |  | 6e-08 | 1.1e-07 | loop shapes do not match (no cut pair) |
| rms | unroll | cert-error |  |  |  | 0 | 0 | two accumulators (unrolled reduction) |
| rms | o3 | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| rms | o3fast | cert-error |  |  |  | 4.8e-07 | 8.4e-07 | loop shapes do not match (no cut pair) |
| rms | neon | cert-error |  |  |  | 5.4e-07 | 9.1e-07 | two accumulators (unrolled reduction) |
| rms | vec2 | cert-error |  |  |  | 6e-07 | 1e-06 | loop shapes do not match (no cut pair) |
| rms | vec2fast | cert-error |  |  |  | 5.4e-07 | 9.5e-07 | loop shapes do not match (no cut pair) |
| rms | vec4fast | cert-error |  |  |  | 5.4e-07 | 9.1e-07 | loop shapes do not match (no cut pair) |
| scale | ref | accept |  | 6.8e-49 | 4.4 | 0 | 0 |  |
| scale | fma | accept |  | 6.8e-49 | 5.7 | 0 | 0 |  |
| scale | unroll | accept |  | 6.8e-49 | 5.3 | 0 | 0 |  |
| scale | o3 | accept | 1:8 | 1e-06 | 1.5e+02 | 0 | 0 |  |
| scale | o3fast | accept | 1:8 | 1e-06 | 1.6e+02 | 0 | 0 |  |
| scale | neon | accept | 1:8 | 1e-06 | 1.5e+02 | 0 | 0 |  |
| scale | vec2 | accept | 1:2 | 6.8e-49 | 17 | 0 | 0 |  |
| scale | vec2fast | accept | 1:2 | 6.8e-49 | 17 | 0 | 0 |  |
| scale | vec4fast | accept | 1:4 | 6.8e-49 | 38 | 0 | 0 |  |
| offset | ref | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| offset | fma | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| offset | unroll | accept |  | 6.8e-49 | 5.5 | 0 | 0 |  |
| offset | o3 | accept | 1:8 | 1e-06 | 1.5e+02 | 0 | 0 |  |
| offset | o3fast | accept | 1:8 | 1e-06 | 1.6e+02 | 0 | 0 |  |
| offset | neon | accept | 1:8 | 1e-06 | 1.5e+02 | 0 | 0 |  |
| offset | vec2 | accept | 1:2 | 6.8e-49 | 25 | 0 | 0 |  |
| offset | vec2fast | accept | 1:2 | 6.8e-49 | 25 | 0 | 0 |  |
| offset | vec4fast | accept | 1:4 | 6.8e-49 | 54 | 0 | 0 |  |
| add | ref | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| add | fma | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| add | unroll | accept |  | 6.8e-49 | 6.7 | 0 | 0 |  |
| add | o3 | accept | 1:8 | 1e-06 | 2.5e+02 | 0 | 0 |  |
| add | o3fast | accept | 1:8 | 1e-06 | 2.5e+02 | 0 | 0 |  |
| add | neon | accept | 1:4 | 6.8e-49 | 4.8 | 0 | 0 |  |
| add | vec2 | accept | 1:2 | 6.8e-49 | 36 | 0 | 0 |  |
| add | vec2fast | accept | 1:2 | 2.4e-07 | 1.3e+02 | 0 | 0 |  |
| add | vec4fast | accept | 1:4 | 2.4e-07 | 3.1e+02 | 0 | 0 |  |
| mult | ref | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| mult | fma | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| mult | unroll | accept |  | 6.8e-49 | 6.8 | 0 | 0 |  |
| mult | o3 | accept | 1:8 | 1e-06 | 2.5e+02 | 0 | 0 |  |
| mult | o3fast | accept | 1:8 | 1e-06 | 2.5e+02 | 0 | 0 |  |
| mult | neon | accept | 1:4 | 6.8e-49 | 4.8 | 0 | 0 |  |
| mult | vec2 | accept | 1:2 | 6.8e-49 | 35 | 0 | 0 |  |
| mult | vec2fast | accept | 1:2 | 1.2e-07 | 1.3e+02 | 0 | 0 |  |
| mult | vec4fast | accept | 1:4 | 1.2e-07 | 3e+02 | 0 | 0 |  |
| negate | ref | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| negate | fma | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| negate | unroll | accept |  | 6.8e-49 | 5.4 | 0 | 0 |  |
| negate | o3 | accept | 1:8 | 1e-06 | 1.5e+02 | 0 | 0 |  |
| negate | o3fast | accept | 1:8 | 1e-06 | 1.5e+02 | 0 | 0 |  |
| negate | neon | accept | 1:8 | 1e-06 | 1.5e+02 | 0 | 0 |  |
| negate | vec2 | accept | 1:2 | 6.8e-49 | 25 | 0 | 0 |  |
| negate | vec2fast | accept | 1:2 | 6.8e-49 | 25 | 0 | 0 |  |
| negate | vec4fast | accept | 1:4 | 6.8e-49 | 54 | 0 | 0 |  |
| abs | ref | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| abs | fma | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| abs | unroll | accept |  | 6.8e-49 | 5.7 | 0 | 0 |  |
| abs | o3 | accept | 1:8 | 1e-06 | 1.6e+02 | 0 | 0 |  |
| abs | o3fast | accept | 1:8 | 1e-06 | 1.5e+02 | 0 | 0 |  |
| abs | neon | accept | 1:4 | 6.8e-49 | 3.8 | 0 | 0 |  |
| abs | vec2 | accept | 1:2 | 6.8e-49 | 25 | 0 | 0 |  |
| abs | vec2fast | accept | 1:2 | 6.8e-49 | 25 | 0 | 0 |  |
| abs | vec4fast | accept | 1:4 | 6.8e-49 | 53 | 0 | 0 |  |

- Accepted variants: 71
- Accepted reference checks: 9
- loop shapes do not match (no cut pair): 7
- two accumulators (unrolled reduction): 2
- rejected at stage 1: 1
