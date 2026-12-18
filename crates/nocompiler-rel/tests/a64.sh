#!/usr/bin/env bash
# AArch64 equivalence (`nocompiler equiv prove` on AArch64 pairs, docs/specification/equivalence.md "AArch64"): each case is
# two functions of examples/equivalence/a64 and the expected verdict. `accept` cases must end with a
# theorem whose axioms are the standard ones (and `native_decide`'s in native mode); `reject`
# cases must be rejected. The pairs: clang 15 at different levels and CPU models of the same C
# (src/pairs.c), hand-written rewrites, typed pairs (total equivalence from both signatures),
# -O0 against -O2 with the precondition that the buffer misses the -O0 frame, and wrong variants.
#
#   crates/nocompiler-rel/tests/a64.sh [--kernel] [FILTER]
#
# Budgets: each Lean run REL_CASE_SECS (default 120), memory REL_MEM (the driver's, default 8G).
# Exit 1 on any mismatch.
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
TARGET=${CARGO_TARGET_DIR:-$ROOT/target}
(cd "$ROOT" && cargo build --release -q -p nocompiler-rel -p nocompiler-typed) || exit 2
BIN=$TARGET/release/nocompiler-rel
export NOCOMPILER_TYPED=$TARGET/release/nocompiler-typed
command -v jq > /dev/null || { echo "a64: jq is missing" >&2; exit 2; }
MODE=()
if [ "${1:-}" = --kernel ]; then MODE=(--kernel-only); shift; fi
FILTER=${1:-}
CASE=${REL_CASE_SECS:-120}
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
cd "$ROOT/examples/equivalence/a64" || exit 2
ok=0
bad=0
# -O0 against an optimised version: the -O0 frame (32 or 48 bytes) must miss the buffers
SEP1=(--pre "x1 <s 2**60" --pre "x0 <=u x0 + 8*x1" --pre "64 <=u sp"
  --pre "x0 + 8*x1 <=u sp - 64 || sp <=u x0")
# the same for copy's two buffers (x0, x1; the count in x2)
SEP2=(--pre "x2 <s 2**60" --pre "x0 <=u x0 + 8*x2" --pre "x1 <=u x1 + 8*x2" --pre "64 <=u sp"
  --pre "x0 + 8*x2 <=u sp - 64 || sp <=u x0" --pre "x1 + 8*x2 <=u sp - 64 || sp <=u x1")

run() {
    local expect=$1 l=$2 r=$3
    shift 3
    local name="${l} ~ ${r}"
    case "$name" in *"$FILTER"*) ;; *) return ;; esac
    local d=$TMP/$ok-$bad
    local t0=$SECONDS
    local j
    j=$(REL_TIMEOUT=$CASE timeout $((CASE * 3)) "$BIN" prove "$l" "$r" --keep "$d" \
        "${MODE[@]}" "$@" 2> /dev/null | tail -1)
    local v p
    v=$(printf '%s' "$j" | jq -r '.verdict // "none"' 2> /dev/null)
    p=$(printf '%s' "$j" | jq -r '.proof // "-"' 2> /dev/null)
    local got=$v
    if [ "$v" = accept ] && [ "$p" != partial ] && [ "$p" != total ] && [ "$p" != total-left ] && [ "$p" != approx-partial ] && [ "$p" != approx-total ] && [ "$p" != approx-perturbation-partial ] && [ "$p" != approx-perturbation-total ]; then got="accept-unproved"; fi
    # `approx-total`: accepted with the typed total theorem (ApproxSig.lean, approx_of_sig)
    if [ "$v" = accept ] && [[ "$expect" == approx-* ]] && [ "$p" = "$expect" ]; then got=$p; fi
    if [ "$got" = "$expect" ]; then
        ok=$((ok + 1))
        echo "ok   $name: $got ($p, $((SECONDS - t0)) s)"
    else
        bad=$((bad + 1))
        echo "FAIL $name: expected $expect, got $got: $(printf '%s' "$j" | jq -c '.why[0] // .error' 2> /dev/null | cut -c1-200)"
    fi
}

# hand-written: a pointer and a count down against an index and `cmp`
run accept pair_sum.s:sumL pair_sum.s:sumR
# typed: total equivalence under both signatures
run accept sum.s:sum sum_idx.s:sum
run reject sum.s:sum sum_wrong.s:sum
# a given certificate rejected: the first failure (checkWithR) as data, in seconds
run reject obs_sum_l.s:sum obs_sum_r.s:sum --cert obs_sum.rel
# typed, outputs that contradict (x0 = 1 against x0 = 2): `--outs ''` must not hide them (M1 of
# review-a64-trusted-base.md); the same function against itself is still accepted
run reject const1.s:cst const2.s:cst --outs ""
run accept const1.s:cst const1.s:cst --outs ""
# clang -O1 against -Os (the same C)
for f in sum dot fill absdiff clamp sel mul3add isum count_lt bytesum maxv copy; do
    run accept pairs_O1.s:$f pairs_Os.s:$f
done
# clang -O1 against -O3 -mcpu=neoverse-n1 and -O2 -mcpu=cortex-a53 (other scheduling and
# instruction choice; their loops are unrolled four times with a remainder loop, which the
# certificates do not express yet: docs/specification/equivalence.md)
for f in absdiff clamp sel mul3add; do
    run accept pairs_O1.s:$f pairs_n1.s:$f
    run accept pairs_O1.s:$f pairs_a53.s:$f
done
# clang -O0 (stack slots) against -O2, the buffers missing the -O0 frame; fill and copy are
# `void` (`--outs ''`)
run accept pairs_O0.s:sum pairs_O2.s:sum "${SEP1[@]}"
run accept pairs_O0.s:fill pairs_O2.s:fill "${SEP1[@]}" --outs ""
run accept pairs_O0.s:copy pairs_O2.s:copy "${SEP2[@]}" --outs ""
for f in absdiff clamp sel mul3add; do
    run accept pairs_O0.s:$f pairs_O2.s:$f
done
# calls into the image (-O0 calls the static helpers with `bl`, -O2 inlines them): the callees'
# code runs as part of the function (their regions are in the domain, their frames in the zone)
run accept calls_O0.s:sumsq calls_O2.s:sumsq
run accept calls_O0.s:addsq calls_O2.s:addsq --outs "" --pre "x0 <=u x0 + 8" \
    --pre "x0 + 8 <=u sp - 128 || sp <=u x0" --pre "128 <=u sp"
run reject calls_O0.s:sumsq pairs_O1.s:mul3add
# wrong: the functions differ
run reject pairs_O1.s:sum pairs_O1.s:isum
run reject pairs_O1.s:absdiff pairs_O1.s:clamp

# vector code (neon/neon.c): clang -O2's NEON against the same C with general registers only
# (neon_scalar.s), and SDOT/UDOT (-march=armv8.2-a+dotprod, neon_dot.s) against both; the
# output buffer misses the inputs where the scalar code stores before it has loaded them all
cd "$ROOT/benchmarks/equivalence/a64/neon" || exit 2
run accept ld1r.s:replicate ld1r.s:replicate_scalar --strategy path --outs ""
run accept ld1r.s:store_s32 ld1r.s:store_w32 --strategy path --outs ""
NSEP=(--pre "x0 <=u x0 + 32" --pre "x1 <=u x1 + 32" --pre "x2 <=u x2 + 32"
  --pre "x0 + 32 <=u x1 || x1 + 32 <=u x0" --pre "x0 + 32 <=u x2 || x2 + 32 <=u x0")
for f in add4 mla4; do
    run accept neon_O2.s:$f neon_scalar.s:$f --outs ""
done
for f in sub8h scale splat; do
    run accept neon_O2.s:$f neon_scalar.s:$f --outs "" "${NSEP[@]}"
done
# add16: native only (its kernel proof checks 16 byte loads past 16 byte stores on the scalar
# side, one refutation each, over the case budget)
[ ${#MODE[@]} -eq 0 ] && run accept neon_O2.s:add16 neon_scalar.s:add16 --outs "" "${NSEP[@]}"
for f in dot16 sum8 dot8 udot8; do
    run accept neon_O2.s:$f neon_scalar.s:$f
done
for f in dot8 udot8; do
    run accept neon_dot.s:$f neon_scalar.s:$f
    run accept neon_dot.s:$f neon_O2.s:$f
done
run reject neon_dot.s:dot8 neon_scalar.s:udot8
run reject neon_O2.s:dot16 neon_scalar.s:sum8
run reject neon_O2.s:add4 neon_scalar.s:mla4 --outs ""
# a lane identity left to a hand goal that bv_decide proves (goal_lanes.s); a wrong one rejected
run accept goal_lanes.s:shl4 goal_lanes.s:add2x2 --strategy path --outs x0
run reject goal_lanes.s:shl4 goal_lanes.s:add3 --strategy path --outs x0
# integer multiply by element (the extension layer, mulelem.c): hand-written by-element NEON
# against general registers only; a signedness and an element-index mistake are rejected
MSEP2=(--pre "x0 <=u x0 + 32" --pre "x1 <=u x1 + 32" --pre "x2 <=u x2 + 32"
  --pre "x0 + 32 <=u x1 || x1 + 32 <=u x0" --pre "x0 + 32 <=u x2 || x2 + 32 <=u x0")
MSEP3=("${MSEP2[@]}" --pre "x3 <=u x3 + 32" --pre "x0 + 32 <=u x3 || x3 + 32 <=u x0")
for f in mla16 mla32 swmix16; do
    run accept mulelem_lane.s:$f mulelem_scalar.s:$f --outs "" "${MSEP2[@]}"
done
for f in mix2 wmix swmix; do
    run accept mulelem_lane.s:$f mulelem_scalar.s:$f --outs "" "${MSEP3[@]}"
done
run reject mulelem_wrong.s:swmix16 mulelem_scalar.s:swmix16 --outs "" "${MSEP2[@]}"
run reject mulelem_wrong.s:mix2 mulelem_scalar.s:mix2 --outs "" "${MSEP3[@]}"
# floating point (neon/fp.c): the operations as uninterpreted functions, so a pair whose
# floating-point operations are the same and whose integer code differs is checked bit for bit
# (-O2 against -mcpu=cortex-a53, -O0's stack slots against -O2); FMA contraction and swapped
# operands are rejected
for f in axpy3 sel fromint; do
    run accept fp_a53.s:$f fp_O2.s:$f --outs ""
done
run accept fp_a53.s:toint fp_O2.s:toint
run accept fp_O0.s:dbl fp_O2.s:dbl --outs "" --pre "x0 + 8 <=u sp - 32 || sp <=u x0" \
    --pre "x1 + 8*x2 + 8 <=u sp - 32 || sp <=u x1 + 8*x2" --pre "32 <=u sp" --pre "x0 <=u x0 + 8" \
    --pre "x1 + 8*x2 <=u x1 + 8*x2 + 8"
run reject fp_contract.s:axpy3 fp_O2.s:axpy3 --outs ""
run reject fp_swap.s:axpy3 fp_O2.s:axpy3 --outs ""
run reject fp_O2.s:sel fp_O2.s:axpy3 --outs ""
# error-bounded (`--approx`): FMA contraction within 1e-9 of mul+add for inputs of magnitude at
# most 1024 (worst case about 3.5e-10); a tighter bound, missing input ranges and another function
# are rejected
FPIN=(--fp-in d0:1024 --fp-in "[x1+8*x2+8]:1024" --fp-in "[x1+16*x2]:1024")
run accept fp_contract.s:axpy3 fp_O2.s:axpy3 --outs "" --approx 1e-9 --fp-out x0 "${FPIN[@]}"
run reject fp_contract.s:axpy3 fp_O2.s:axpy3 --outs "" --approx 1e-12 --fp-out x0 "${FPIN[@]}"
run reject fp_contract.s:axpy3 fp_O2.s:axpy3 --outs "" --approx 1e-9 --fp-out x0 --fp-in d0:1024
# a floating-point option without --approx is a usage error (no report), never ignored
case "fp_usage" in *"$FILTER"*)
    if ! "$BIN" prove fp_contract.s:axpy3 fp_O2.s:axpy3 --outs "" --fp-out x0 --fp-trip 8 > /dev/null 2> "$TMP/u" &&
        grep -q "need --approx" "$TMP/u"; then
        ok=$((ok + 1)); echo "ok   fp_usage: --fp-* without --approx rejected"
    else
        bad=$((bad + 1)); echo "FAIL fp_usage: --fp-* without --approx not rejected"
    fi ;;
esac
run reject fp_O2.s:sel fp_O2.s:axpy3 --outs "" --approx 1e-9 --fp-out x0 "${FPIN[@]}"
# reassociated and fused (fp_reassoc.c, -ffast-math against as written): a sum of four, a dot
# product of four, Horner's rule; exact equivalence rejects them
S4=(--fp-in "[x1]:1e6" --fp-in "[x1+8]:1e6" --fp-in "[x1+16]:1e6" --fp-in "[x1+24]:1e6")
D4=("${S4[@]//1e6/1e3}" --fp-in "[x2]:1e3" --fp-in "[x2+8]:1e3" --fp-in "[x2+16]:1e3" --fp-in "[x2+24]:1e3")
H4=(--fp-in d0:1 "${S4[@]//1e6/1}")
run reject fp_reassoc_fast.s:sum4 fp_reassoc_O2.s:sum4 --outs ""
run accept fp_reassoc_fast.s:sum4 fp_reassoc_O2.s:sum4 --outs "" --approx 1e-8 --fp-out x0 "${S4[@]}"
run reject fp_reassoc_fast.s:sum4 fp_reassoc_O2.s:sum4 --outs "" --approx 1e-10 --fp-out x0 "${S4[@]}"
run accept fp_reassoc_fast.s:dot4 fp_reassoc_O2.s:dot4 --outs "" --approx 1e-8 --fp-out x0 "${D4[@]}"
run accept fp_reassoc_fast.s:horner fp_reassoc_O2.s:horner --outs "" --approx 1e-14 --fp-out x0 "${H4[@]}"
run reject fp_reassoc_fast.s:horner fp_reassoc_O2.s:horner --outs "" --approx 1e-16 --fp-out x0 "${H4[@]}"
# binary32 (--fp32): unit roundoff 2^-24
run accept fp_reassoc_fast.s:axpyf fp_reassoc_O2.s:axpyf --outs "" --approx 1 --fp-out x0 --fp32 \
    --fp-in s0:1024 --fp-in "[x1+4*x2+4]:1024" --fp-in "[x1+8*x2]:1024"
run accept fp_reassoc_fast.s:sum4f fp_reassoc_O2.s:sum4f --outs "" --approx 1e-2 --fp-out x0 --fp32 \
    --fp-in "[x1]:1e3" --fp-in "[x1+4]:1e3" --fp-in "[x1+8]:1e3" --fp-in "[x1+12]:1e3"
run reject fp_reassoc_fast.s:sum4f fp_reassoc_O2.s:sum4f --outs "" --approx 1e-4 --fp-out x0 --fp32 \
    --fp-in "[x1]:1e3" --fp-in "[x1+4]:1e3" --fp-in "[x1+8]:1e3" --fp-in "[x1+12]:1e3"
# vector FP (fp_simd.c, NEON intrinsics against the scalar code as written): lanes then pairwise
# (`fmul`/`fmla`/`fadd`/`faddp` .2d/.4s) against left-to-right; a lane-wise `fsub` .2d is
# exactly the two scalar `fsub`s
run accept fp_simd.s:dot4v fp_simd.s:dot4 --outs "" --approx 1e-8 --fp-out x0 "${D4[@]}"
run reject fp_simd.s:dot4v fp_simd.s:dot4 --outs ""
S8=("${S4[@]}" --fp-in "[x1+32]:1e6" --fp-in "[x1+40]:1e6" --fp-in "[x1+48]:1e6" --fp-in "[x1+56]:1e6")
run accept fp_simd.s:sum8v fp_simd.s:sum8 --outs "" --approx 1e-8 --fp-out x0 "${S8[@]}"
run reject fp_simd.s:sum8v fp_simd.s:sum8 --outs "" --approx 1e-10 --fp-out x0 "${S8[@]}"
S8F=(--fp-in "[x1]:1e3" --fp-in "[x1+4]:1e3" --fp-in "[x1+8]:1e3" --fp-in "[x1+12]:1e3"
    --fp-in "[x1+16]:1e3" --fp-in "[x1+20]:1e3" --fp-in "[x1+24]:1e3" --fp-in "[x1+28]:1e3")
run accept fp_simd.s:sum8fv fp_simd.s:sum8f --outs "" --approx 1e-2 --fp-out x0 --fp32 "${S8F[@]}"
run reject fp_simd.s:sum8fv fp_simd.s:sum8f --outs "" --approx 1e-4 --fp-out x0 --fp32 "${S8F[@]}"
run accept fp_simd.s:sub2v fp_simd.s:sub2 --outs ""
# scalar FADDP (vaddvq_f64 / vaddv_f32)
run accept fp_simd.s:sum2v fp_simd.s:sum2 --outs ""
run accept fp_simd.s:sum2fv fp_simd.s:sum2f --outs ""
S4=(--fp-in "[x1]:1" --fp-in "[x1+8]:1" --fp-in "[x1+16]:1" --fp-in "[x1+24]:1")
run reject fp_simd.s:sum4v fp_simd.s:sum4 --outs ""
run accept fp_simd.s:sum4v fp_simd.s:sum4 --outs "" --approx 1e-8 --fp-out x0 "${S4[@]}"
# FMLA by element (vfmaq_laneq_f64) against fmul + fadd
AE=(--fp-in "[x1]:1" --fp-in "[x1+8]:1" --fp-in "[x2]:1" --fp-in "[x2+8]:1" --fp-in "[x3+8]:1")
run reject fp_simd.s:axpyev fp_simd.s:axpye --outs ""
run accept fp_simd.s:axpyev fp_simd.s:axpye --outs "" --approx 1e-9 --fp-out x0 --fp-out x0+8 "${AE[@]}"
# reduction loops (fp_loop.c, fmul+fadd against fmadd): trip count n <= 1000 assumed, |x[i]|,|y[i]| <= 1
DOT=(--fp-out x0 --fp-trip x3:1000 --fp-array x1:1 --fp-array x2:1)
run reject fp_loop_off.s:dotn fp_loop_fast.s:dotn --outs ""
run accept fp_loop_off.s:dotn fp_loop_fast.s:dotn --outs "" --approx 1e-9 "${DOT[@]}"
run reject fp_loop_off.s:dotn fp_loop_fast.s:dotn --outs "" --approx 1e-10 "${DOT[@]}"
run accept fp_loop_off.s:dotnf fp_loop_fast.s:dotnf --outs "" --approx 0.2 --fp32 "${DOT[@]}"
run reject fp_loop_off.s:dotnf fp_loop_fast.s:dotnf --outs "" --approx 0.1 --fp32 "${DOT[@]}"
run accept fp_loop_off.s:sumn fp_loop_fast.s:sumn --outs "" --approx 1e-6 --fp-out x0 --fp-trip x2:1000 --fp-array x1:1
# results returned in d0/s0 (fp_ret.c: plain C functions returning a double / float)
RIN=(--fp-in d0:1 --fp-in d1:1 --fp-in d2:1)
run accept fp_ret_off.s:axpyr fp_ret_fast.s:axpyr --outs "" --approx 1e-15 --fp-out d0 "${RIN[@]}"
run reject fp_ret_off.s:axpyr fp_ret_fast.s:axpyr --outs "" --approx 1e-17 --fp-out d0 "${RIN[@]}"
# d8 clobbered on one side (the low 64 bits of v8–v15 are callee-saved, observed exactly)
run reject fp_ret_off.s:axpyr fp_cs.s:axpyr --outs "" --approx 1e-15 --fp-out d0 "${RIN[@]}"
run accept fp_ret_off.s:axpyrf fp_ret_fast.s:axpyrf --outs "" --fp32 --approx 1e-6 --fp-out s0 \
    --fp-in s0:1 --fp-in s1:1 --fp-in s2:1
run accept fp_ret_off.s:dotr fp_ret_fast.s:dotr --outs "" --approx 1e-9 --fp-out d0 --fp-trip x2:1000 \
    --fp-array x0:1 --fp-array x1:1
# the relational bound (fp_rel.s, Rel/Approx/Diff.lean): (a + b) - b against a (monomials merge;
# bound 5u), (1 - x)*y against y - x*y with x in [0, 1] (intervals: 4u; [-1, 1] gives 6u), a
# product shared by both sides counted once (5u; 9u counted twice); too small bounds rejected
run accept fp_rel.s:cancel_l fp_rel.s:cancel_r --outs "" --approx 6e-16 --fp-out d0 --fp-in d0:1 --fp-in d1:1
run reject fp_rel.s:cancel_l fp_rel.s:cancel_r --outs "" --approx 5e-16 --fp-out d0 --fp-in d0:1 --fp-in d1:1
run accept fp_rel.s:omx_l fp_rel.s:omx_r --outs "" --approx 5e-16 --fp-out d0 --fp-in d0:0..1 --fp-in d1:1
run reject fp_rel.s:omx_l fp_rel.s:omx_r --outs "" --approx 5e-16 --fp-out d0 --fp-in d0:1 --fp-in d1:1
run accept fp_rel.s:shared_l fp_rel.s:shared_r --outs "" --approx 6e-16 --fp-out d0 --fp-in d0:1 --fp-in d1:1 --fp-in d2:1
run reject fp_rel.s:shared_l fp_rel.s:shared_r --outs "" --approx 5e-16 --fp-out d0 --fp-in d0:1 --fp-in d1:1 --fp-in d2:1
# a nonzero algorithmic difference: 1 + x + x*x/2 against 1 + x, x in [0, 2^-10] (at most 2^-21
# apart exactly, plus the roundings)
run accept fp_rel.s:taylor_l fp_rel.s:taylor_r --outs "" --approx 5e-7 --fp-out d0 --fp-in d0:0..2^-10
run reject fp_rel.s:taylor_l fp_rel.s:taylor_r --outs "" --approx 4.7e-7 --fp-out d0 --fp-in d0:0..2^-10
# FNEG exact ((-a)*c against -(a*c): 2u); FABS: |a - b| against |b - a| (4u), |a*b + c| against
# |fma(a, b, c)| (5u)
run accept fp_rel.s:neg_l fp_rel.s:neg_r --outs "" --approx 3e-16 --fp-out d0 --fp-in d0:1 --fp-in d2:1
run reject fp_rel.s:neg_l fp_rel.s:neg_r --outs "" --approx 2e-16 --fp-out d0 --fp-in d0:1 --fp-in d2:1
run accept fp_rel.s:absd_l fp_rel.s:absd_r --outs "" --approx 5e-16 --fp-out d0 --fp-in d0:1 --fp-in d1:1
run reject fp_rel.s:absd_l fp_rel.s:absd_r --outs "" --approx 4e-16 --fp-out d0 --fp-in d0:1 --fp-in d1:1
run accept fp_rel.s:absf_l fp_rel.s:absf_r --outs "" --approx 6e-16 --fp-out d0 --fp-in d0:1 --fp-in d1:1 --fp-in d2:1
run reject fp_rel.s:absf_l fp_rel.s:absf_r --outs "" --approx 5e-16 --fp-out d0 --fp-in d0:1 --fp-in d1:1 --fp-in d2:1
# FDIV by the same denominator (|n1/d - n2/d| <= |n1 - n2| / min |d|, two roundings): (a + b)/c
# against (b + a)/c with c in [1, 2] (8u), (a*b + c)/d against fma(a, b, c)/d with d in [0.5, 4]
# (18u); a denominator range containing 0 is rejected
run accept fp_rel.s:divs_l fp_rel.s:divs_r --outs "" --approx 9e-16 --fp-out d0 --fp-in d0:1 --fp-in d1:1 --fp-in d2:1..2
run reject fp_rel.s:divs_l fp_rel.s:divs_r --outs "" --approx 8e-16 --fp-out d0 --fp-in d0:1 --fp-in d1:1 --fp-in d2:1..2
run reject fp_rel.s:divs_l fp_rel.s:divs_r --outs "" --approx 1 --fp-out d0 --fp-in d0:1 --fp-in d1:1 --fp-in d2:1
run accept fp_rel.s:divf_l fp_rel.s:divf_r --outs "" --approx 2.1e-15 --fp-out d0 --fp-in d0:1 --fp-in d1:1 --fp-in d2:1 --fp-in d3:0.5..4
run reject fp_rel.s:divf_l fp_rel.s:divf_r --outs "" --approx 1.9e-15 --fp-out d0 --fp-in d0:1 --fp-in d1:1 --fp-in d2:1 --fp-in d3:0.5..4
# relative and mixed tolerances, |L - R| <= EPS + REL·|L| (--approx-rel; per output OUT@ABS,REL):
# the relative part is taken from the left output's least magnitude over the inputs' ranges
DIVB=(--fp-in d0:1000..2000 --fp-in d1:1000..2000 --fp-in d2:1000..2000 --fp-in d3:1..2)
run accept fp_rel.s:divf_l fp_rel.s:divf_r --outs "" --approx 0 --approx-rel 5e-15 --fp-out d0 "${DIVB[@]}"
run reject fp_rel.s:divf_l fp_rel.s:divf_r --outs "" --approx 0 --approx-rel 4e-15 --fp-out d0 "${DIVB[@]}"
run accept fp_rel.s:divf_l fp_rel.s:divf_r --outs "" --approx 1e-9 --approx-rel 3e-15 --fp-out d0 "${DIVB[@]}"
run reject fp_rel.s:divf_l fp_rel.s:divf_r --outs "" --approx 1e-9 --approx-rel 2e-15 --fp-out d0 "${DIVB[@]}"
run accept fp_rel.s:divf_l fp_rel.s:divf_r --outs "" --approx 1 --fp-out d0@0,5e-15 "${DIVB[@]}"
run reject fp_rel.s:divf_l fp_rel.s:divf_r --outs "" --approx 1 --fp-out d0@0,4e-15 "${DIVB[@]}"
# FSQRT on both sides (|sqrt x1 - sqrt x2| <= |x1 - x2| / (2s), x1, x2 >= s^2; in squares):
# sqrt(a*b + c) against sqrt(fma(a, b, c)) with a*b + c in [1.25, 5] (1.17e-15); an operand range
# reaching 0 is rejected
run accept fp_rel.s:sqrtf_l fp_rel.s:sqrtf_r --outs "" --approx 1.2e-15 --fp-out d0 --fp-in d0:0.5..1 --fp-in d1:0.5..1 --fp-in d2:1..4
run reject fp_rel.s:sqrtf_l fp_rel.s:sqrtf_r --outs "" --approx 1.1e-15 --fp-out d0 --fp-in d0:0.5..1 --fp-in d1:0.5..1 --fp-in d2:1..4
run reject fp_rel.s:sqrtf_l fp_rel.s:sqrtf_r --outs "" --approx 1 --fp-out d0 --fp-in d0:1 --fp-in d1:1 --fp-in d2:1..4
# FCVT, mixed precision (the analysis changes precision at each conversion; the conversions round):
# a*b + c in double against the inputs converted to single, fma in single, converted back (5u_s,
# 2.98e-7); a range overflowing single is rejected
run accept fp_rel.s:mixf_l fp_rel.s:mixf_r --outs "" --approx 3e-7 --fp-out d0 --fp-in d0:1 --fp-in d1:1 --fp-in d2:1
run reject fp_rel.s:mixf_l fp_rel.s:mixf_r --outs "" --approx 2.9e-7 --fp-out d0 --fp-in d0:1 --fp-in d1:1 --fp-in d2:1
run reject fp_rel.s:mixf_l fp_rel.s:mixf_r --outs "" --approx 1 --fp-out d0 --fp-in d0:1e40 --fp-in d1:1 --fp-in d2:1
# FMAX/FMIN (fp_minmax.s): relu(a*b + c) against relu(fma(a, b, c)) (compared through the
# operands: 5u); FMIN on the right rejected; min(a + b, 1) against min(b + a, 1) (4u); a
# denominator max(c, 0.5) with c in [-1, 1] (its range [0.5, 1] from FMAX; 16u)
MM=(--fp-in d0:1 --fp-in d1:1 --fp-in d2:1)
run accept fp_minmax.s:relu_l fp_minmax.s:relu_r --outs "" --approx 6e-16 --fp-out d0 "${MM[@]}"
run reject fp_minmax.s:relu_l fp_minmax.s:relu_r --outs "" --approx 5e-16 --fp-out d0 "${MM[@]}"
run reject fp_minmax.s:relu_l fp_minmax.s:relumin_r --outs "" --approx 1e-15 --fp-out d0 "${MM[@]}"
run accept fp_minmax.s:clamp_l fp_minmax.s:clamp_r --outs "" --approx 5e-16 --fp-out d0 "${MM[@]}"
run accept fp_minmax.s:safediv_l fp_minmax.s:safediv_r --outs "" --approx 1.8e-15 --fp-out d0 "${MM[@]}"
run reject fp_minmax.s:safediv_l fp_minmax.s:safediv_r --outs "" --approx 1.7e-15 --fp-out d0 "${MM[@]}"
# vector results (fp_ret.c: float64x2_t lanes from v0..v2, float32x4_t from memory)
VIN=(--fp-in v0.0:1 --fp-in v0.1:1 --fp-in v1.0:1 --fp-in v1.1:1 --fp-in v2.0:1 --fp-in v2.1:1)
run accept fp_ret_off.s:mlav fp_ret_fast.s:mlav --outs "" --approx 1e-15 --fp-out v0.0 --fp-out v0.1 "${VIN[@]}"
run reject fp_ret_off.s:mlav fp_ret_fast.s:mlav --outs "" --approx 1e-17 --fp-out v0.0 --fp-out v0.1 "${VIN[@]}"
FIN=()
for b in x0 x1 x2; do for k in 0 4 8 12; do FIN+=(--fp-in "[$b+$k]:1"); done; done
run accept fp_ret_off.s:mlavf fp_ret_fast.s:mlavf --outs "" --fp32 --approx 1e-6 --fp-out v0.0 \
    --fp-out v0.1 --fp-out v0.2 --fp-out v0.3 "${FIN[@]}"
# map loops (fp_map.c, --fp-aout): each output element within eps; fma3 into a separate array,
# sqadd in place (the output array is also read), fma3f binary32
MAP=(--fp-aout x0 --fp-trip x4:1000 --fp-array x1:1 --fp-array x2:1 --fp-array x3:1)
run accept fp_map_off.s:fma3 fp_map_fast.s:fma3 --outs "" --approx 1e-15 "${MAP[@]}"
run reject fp_map_off.s:fma3 fp_map_fast.s:fma3 --outs "" --approx 1e-16 "${MAP[@]}"
run accept fp_map_off.s:sqadd fp_map_fast.s:sqadd --outs "" --approx 1e-15 --fp-aout x0 \
    --fp-trip x2:1000 --fp-array x1:1 --fp-array x0:1
run accept fp_map_off.s:fma3f fp_map_fast.s:fma3f --outs "" --fp32 --approx 1e-6 "${MAP[@]}"
# the loop's shape inferred (--fp-trip N --fp-elem B): trip register, arrays, accumulator, lanes
INF=(--fp-trip 1000 --fp-elem 1)
run accept fp_loop_off.s:dotn fp_vloop.s:dotv --outs "" --approx 1e-9 --fp-out x0 "${INF[@]}" --fp-trip-multiple 2
run accept fp_loop_off.s:dotnf fp_vloop.s:dotvf --outs "" --fp32 --approx 0.2 --fp-out x0 "${INF[@]}" --fp-trip-multiple 4
run accept fp_map_off.s:sqadd fp_map_fast.s:sqadd --outs "" --approx 1e-15 --fp-aout x0 "${INF[@]}"
# a scalar input inside the loop (axpy's a, kept at the cut): within 1e-15, not 1e-17
# map loops with two elements per iteration (fp_map2.s; the scalar side run twice per segment, its
# second loads read through its first store): fma3 unrolled by 2 (ldp/stp) and with fmla v.2d,
# sqadd in place unrolled by 2; the two stores swapped rejected; the trip count must be specified even
MAP2=(--fp-aout x0 --fp-trip 1000 --fp-elem 1 --fp-trip-multiple 2 --fp-lanes 1:2)
run accept fp_map_off.s:fma3 fp_map2.s:fma3u --outs "" --approx 1e-15 "${MAP2[@]}"
run reject fp_map_off.s:fma3 fp_map2.s:fma3u --outs "" --approx 1e-16 "${MAP2[@]}"
run accept fp_map_off.s:fma3 fp_map2.s:fma3v --outs "" --approx 1e-15 "${MAP2[@]}"
run accept fp_map_off.s:sqadd fp_map2.s:sqaddu --outs "" --approx 1e-15 "${MAP2[@]}"
run reject fp_map_off.s:fma3 fp_map2.s:fma3swap --outs "" --approx 1 "${MAP2[@]}"
run reject fp_map_off.s:fma3 fp_map2.s:fma3u --outs "" --approx 1e-15 --fp-aout x0 --fp-trip 1000 --fp-elem 1 --fp-lanes 1:2
# a vector loop with a scalar remainder (fp_map3.s, clang -O2: any trip count; two cuts, the
# remainder's at its own head, the last segment storing the n mod 2 element)
MAP3=(--fp-aout x0 --fp-trip 1000 --fp-elem 1 --fp-lanes 1:2)
run accept fp_map_off.s:fma3 fp_map3.s:fma3 --outs "" --approx 1e-15 "${MAP3[@]}"
run accept fp_map_fast.s:fma3 fp_map3.s:fma3 --outs "" --approx 1e-15 "${MAP3[@]}"
run reject fp_map_fast.s:fma3 fp_map3.s:fma3 --outs "" --approx 1e-16 "${MAP3[@]}"
run reject fp_map_off.s:fma3 fp_map3.s:fma3sub --outs "" --approx 1 "${MAP3[@]}"
run reject fp_map_off.s:fma3 fp_map3.s:fma3skip --outs "" --approx 1 "${MAP3[@]}"
# vector fneg/fabs (.4s, CMSIS-DSP's ARM_MATH_NEON shape: the counter n >> 2, n a multiple of 4):
# exact (eps 0); fabs in place of fneg rejected
VNEG=(--outs "" --fp32 --fp-aout x1 --fp-trip x2:1000 --fp-array x0:1 --fp-trip-multiple 4 --fp-lanes 1:4)
run accept fp_vneg_l.s:negf fp_vneg_r.s:negf --approx 0 "${VNEG[@]}"
run accept fp_vneg_l.s:absf fp_vneg_r.s:absf --approx 0 "${VNEG[@]}"
run reject fp_vneg_l.s:negf fp_vneg_r.s:negbad --approx 1 "${VNEG[@]}"
# vector map loops counting elements against a 32-bit left counter (subs w3: no affine term
# the samples relate to the pointers; the pointer facts and each right register rebound to a left
# term that holds inductively)
VM32=(--outs "" --fp32 --fp-aout x2 --fp-trip x3:1000 --fp-array x0:1 --fp-array x1:1)
run accept fp_vmap32_l.s:adds fp_vmap32_r.s:addd --approx 0 "${VM32[@]}" --fp-lanes 1:2 --fp-trip-multiple 2
run accept fp_vmap32_l.s:adds fp_vmap32_r.s:addq --approx 0 "${VM32[@]}" --fp-lanes 1:4 --fp-trip-multiple 4
run reject fp_vmap32_l.s:adds fp_vmap32_r.s:addbad --approx 1 "${VM32[@]}" --fp-lanes 1:4 --fp-trip-multiple 4
# the same loop as clang -O2 vectorizes it with its scalar remainder (two cuts at the left loop
# head; a segment from the remainder's cut is one element, kSL/kSR) and the remainder's second
# entry (n = 1, or overlapping arrays): no trip multiple
run accept fp_vmap32_l.s:adds fp_vrem_r.s:addrem --approx 0 "${VM32[@]}" --fp-lanes 1:2
run reject fp_vmap32_l.s:adds fp_vrem_r.s:addrembad --approx 1 "${VM32[@]}" --fp-lanes 1:2
run accept fp_vmap32_l.s:adds fp_vrem_r.s:addrem4 --approx 1e-6 "${VM32[@]}" --fp-lanes 1:4
# eight elements per iteration in two .4s registers, the pointers 16 bytes ahead (clang -O3;
# stage 1 about 220 s: eight left iterations per segment)
CASE0=$CASE; CASE=400
run accept fp_vmap32_l.s:adds fp_vrem_r.s:addrem8 --approx 0 "${VM32[@]}" --fp-lanes 1:8
CASE=$CASE0
# a scalar input broadcast before the vector loop (dup v1.2s, v0.s[0]: the register bound at the
# vector loop's cut to its entry value; a lane of the word read as the input, lanes32); lane 1 of
# v0 broadcast instead rejected
VOFF=(--outs "" --fp32 --fp-aout x1 --fp-trip x2:1000 --fp-array x0:1 --fp-in s0:1 --fp-lanes 1:2)
run accept fp_voff_l.s:offs fp_voff_r.s:offsv --approx 0 "${VOFF[@]}"
run reject fp_voff_l.s:offs fp_voff_r.s:offsbad --approx 1 "${VOFF[@]}"
# a .4s reduction counting n >> 2, the lanes added after it (ext #8, faddp, faddp; the ext keeps
# whole lanes) and a straight-line remainder (CMSIS-DSP's ARM_MATH_NEON arm_dot_prod_f32): bound 0.121
VDOT4=(--outs "" --fp32 --fp-out x3 --fp-trip x2:1000 --fp-array x0:1 --fp-array x1:1 --fp-trip-multiple 4 --fp-lanes 1:4)
run accept fp_vdot_l.s:dotf fp_vdot_r.s:dotf --approx 0.13 "${VDOT4[@]}"
run reject fp_vdot_l.s:dotf fp_vdot_r.s:dotf --approx 0.1 "${VDOT4[@]}"
# the same sum as clang -O2 -ffast-math vectorizes it: a .2s loop, its lanes merged (faddp: a
# one-time bound, ALoop.uX/mX/dX), a scalar remainder with a second entry; no trip multiple
VRDOT=(--outs "" --fp32 --fp-out x3 --fp-trip x2:1000 --fp-array x0:1 --fp-array x1:1 --fp-lanes 1:2)
run accept fp_vdot_l.s:dotf fp_vrdot_r.s:dotrem --approx 0.25 "${VRDOT[@]}"
run reject fp_vdot_l.s:dotf fp_vrdot_r.s:dotrem --approx 0.2 "${VRDOT[@]}"
run reject fp_vdot_l.s:dotf fp_vrdot_r.s:dotrembad --approx 1 "${VRDOT[@]}"
# An assembly pair has no loader premise connecting .rodata to the entry
# memory. Both pool contents must be rejected without this binding.
run reject fp_vdot_l.s:dotf fp_vpool_r.s:dotpool --approx 0.25 "${VRDOT[@]}"
run reject fp_vdot_l.s:dotf fp_vpool_r.s:dotpoolbad --approx 1 "${VRDOT[@]}"
# with a .4s loop: four lanes merged (bound 0.49)
run accept fp_vdot_l.s:dotf fp_vrdot_r.s:dotrem4 --approx 0.5 "${VRDOT[@]/1:2/1:4}"
# an unrolled loop adding a vector's lanes to a scalar accumulator in order (clang -O3, scalar
# dup): the reference's bound; lane 1 added twice rejected
run accept fp_vdot_l.s:dotf fp_vrdot_r.s:dotu2 --approx 0.13 --outs "" --fp32 --fp-out x3 --fp-trip x2:1000 \
    --fp-array x0:1 --fp-array x1:1 --fp-unroll 2
run reject fp_vdot_l.s:dotf fp_vrdot_r.s:dotu2bad --approx 1 --outs "" --fp32 --fp-out x3 --fp-trip x2:1000 \
    --fp-array x0:1 --fp-array x1:1 --fp-unroll 2
# The original domain includes n = 0. The mean divides zero by zero in
# that case, so even self-comparison cannot satisfy the finite FP output
# condition. Never infer a positive lower bound from the conversion.
MEAN=(--outs "" --fp32 --fp-out x2 --fp-trip x1:1000 --fp-array x0:1)
run reject fp_mean_l.s:meanf fp_mean_l.s:meanf --approx 0.25 "${MEAN[@]}"
run reject fp_mean_l.s:meanf fp_mean_r.s:meanbad --approx 1 "${MEAN[@]}"
# clang -O3/-O2 forms (the remainder loop branching back to the exit block, a `ret` ending the
# path: no loop there): unrolled twice with the pointer one element ahead, and a .2s accumulator
# merged before the division (pairOutD: the numerators' bound, then the division); the second
# element's load one element too far rejected
run reject fp_mean_l.s:meanf fp_mean_u.s:meanu2 --approx 0.13 "${MEAN[@]}" --fp-unroll 2
run reject fp_mean_l.s:meanf fp_mean_u.s:meanv2 --approx 0.25 "${MEAN[@]}" --fp-lanes 1:2
run reject fp_mean_l.s:meanf fp_mean_u.s:meanv2 --approx 0.2 "${MEAN[@]}" --fp-lanes 1:2
run reject fp_mean_l.s:meanf fp_mean_u.s:meanu2bad --approx 1 "${MEAN[@]}" --fp-unroll 2
# two .4s accumulators (clang -O3): eight lanes merged before the remainder
run accept fp_vdot_l.s:dotf fp_vrdot_r.s:dotrem8 --approx 1 "${VRDOT[@]/1:2/1:8}"
run accept fp_map_off.s:axpy fp_map_fast.s:axpy --outs "" --approx 1e-15 --fp-aout x0 --fp-in d0:1 "${INF[@]}"
run reject fp_map_off.s:axpy fp_map_fast.s:axpy --outs "" --approx 1e-17 --fp-aout x0 --fp-in d0:1 "${INF[@]}"
# an accumulator update with a factor (fp_damp.s, Horner's rule s = s * x + c[i] with |x| <= 1):
# fmul; fadd against fmadd within 1e-9 (bound 3.3e-10), not 1e-10; a factor of up to 2 and a
# different factor (s + c[i]) rejected; exponential smoothing (a * s + x[i], a in [0, 0.5]):
# a constant bound (1.7e-15) for any trip count
HORN=(--outs "" --fp-out x0 --fp-trip x2:1000 --fp-array x1:1 --fp-acc 1)
run accept fp_damp.s:horner_l fp_damp.s:horner_r "${HORN[@]}" --fp-in d0:-1..1 --approx 1e-9
run reject fp_damp.s:horner_l fp_damp.s:horner_r "${HORN[@]}" --fp-in d0:-1..1 --approx 1e-10
run reject fp_damp.s:horner_l fp_damp.s:horner_r "${HORN[@]}" --fp-in d0:-2..2 --approx 1
run reject fp_damp.s:horner_l fp_damp.s:horner_w "${HORN[@]}" --fp-in d0:-1..1 --approx 1
run accept fp_damp.s:horner_l fp_damp.s:smooth_r "${HORN[@]}" --fp-in d0:0..0.5 --approx 1e-14
run reject fp_damp.s:horner_l fp_damp.s:smooth_r "${HORN[@]}" --fp-in d0:0..0.5 --approx 1e-15
run accept fp_damp.s:horner_l fp_damp.s:smooth_r --outs "" --fp-out x0 --fp-trip x2:1000000 --fp-array x1:1 \
    --fp-acc 1 --fp-in d0:0..0.5 --approx 1e-14
# vectorized reductions (fp_vloop.c: a .2d accumulator, two elements per iteration, faddp at the end)
# against the scalar loop; n even and <= 1000 assumed
VDOT=(--fp-out x0 --fp-trip x3:1000 --fp-array x1:1 --fp-array x2:1 --fp-lanes 1:2 --fp-trip-multiple 2)
run accept fp_loop_off.s:dotn fp_vloop.s:dotv --outs "" --approx 1e-9 "${VDOT[@]}"
run reject fp_loop_off.s:dotn fp_vloop.s:dotv --outs "" --approx 1e-10 "${VDOT[@]}"
run accept fp_loop_off.s:sumn fp_vloop.s:sumv --outs "" --approx 1e-6 --fp-out x0 --fp-trip x2:1000 \
    --fp-array x1:1 --fp-lanes 1:2 --fp-trip-multiple 2
# binary32 lanes at the cut: a .4s and a .2s accumulator (two lanes per 64-bit half)
run accept fp_loop_off.s:dotnf fp_vloop.s:dotvf --outs "" --fp32 --approx 0.2 "${DOT[@]}" --fp-lanes 1:4 --fp-trip-multiple 4
run reject fp_loop_off.s:dotnf fp_vloop.s:dotvf --outs "" --fp32 --approx 0.05 "${DOT[@]}" --fp-lanes 1:4 --fp-trip-multiple 4
run accept fp_loop_off.s:dotnf fp_vloop.s:dotv2f --outs "" --fp32 --approx 0.2 "${DOT[@]}" --fp-lanes 1:2 --fp-trip-multiple 2
# lanes are a hint: without the trip count specified even, the pair is rejected (not assumed)
run reject fp_loop_off.s:dotn fp_vloop.s:dotv --outs "" --approx 1e-9 --fp-out x0 --fp-trip x3:1000 \
    --fp-array x1:1 --fp-array x2:1 --fp-lanes 1:2
cd "$ROOT/examples/equivalence/a64" || exit 2
# typed FP pairs (ApproxSig.lean): both type-checked, the approximate theorem made total by the
# signatures (`approx_of_sig`: both finish and meet their signatures); the trip count's bound from
# the left signature (`--fp-trip sig`: n ≤ 256, checked by sigEntails), or given and entailed
# (1000); a bound the signature does not entail (100) leaves the partial theorem; no bound in the
# signature, no trip count
TY=(--outs "" --fp32 --fp-out x3 --fp-elem 1)
run approx-total fp_typed_l.s:dotf fp_typed_r.s:dotf --approx 1e-2 --fp-trip sig "${TY[@]}"
run approx-total fp_typed_l.s:dotf fp_typed_r.s:dotf --approx 0.2 --fp-trip 1000 "${TY[@]}"
run accept fp_typed_l.s:dotf fp_typed_r.s:dotf --approx 1e-2 --fp-trip 100 "${TY[@]}"
run cert-error fp_typed_nb.s:dotf fp_typed_r.s:dotf --approx 1e-2 --fp-trip sig "${TY[@]}"
# a typed map loop: the output array apart from the array read comes from the capabilities (ρ rw,
# σ ro; disjT by sigEntails), not from an assumption
run approx-total fp_typed_map_l.s:mapf fp_typed_map_r.s:mapf --outs "" --fp32 --approx 1e-6 \
    --fp-aout x0 --fp-trip sig --fp-elem 1
# the floating-point contract in the left file (`#~ fp dotf ...`) instead of options; an option
# that conflicts with it is an error
run approx-total fp_typed_c.s:dotf fp_typed_r.s:dotf --outs "" --approx 1e-2
run cert-error fp_typed_c.s:dotf fp_typed_r.s:dotf --outs "" --approx 1e-2 --fp-elem 2
# an unrolled right loop (counter n >> 2, no remainder): the multiple 4 from the signature's
# `4 | n` (entailed); without it in the left signature the loops do not pair (n mod 4 left over)
run approx-total fp_typed_u_l.s:dotf fp_typed_u_r.s:dotf --outs "" --fp32 --fp-out x3 --fp-elem 1 \
    --approx 1e-2 --fp-trip x2:sig --fp-unroll 4
run reject fp_typed_l.s:dotf fp_typed_u_r.s:dotf --outs "" --fp32 --fp-out x3 --fp-elem 1 \
    --approx 1e-2 --fp-trip x2:sig --fp-unroll 4
# FP refinement types on the signature's regions in the contract (`ρ:f32[-1,1]`: the elements of
# the array x0 points to), intervals as element ranges; an option against the type is an error
run approx-total fp_typed_t.s:dotf fp_typed_r.s:dotf --outs "" --approx 1e-2
run cert-error fp_typed_t.s:dotf fp_typed_r.s:dotf --outs "" --approx 1e-2 --fp-array x0:2
# x / d against x · (1 / d) with the contract's refinement types x: f32[-1,1], d: f32[0.5,1]
# (recipCongr: bound 3.6e-7); below the bound, and with d: f32[-1,1] (0 in range), rejected
# Source contracts are closed to additional CLI constraints, even for a new operand.
run cert-error fp_recip_l.s:recip fp_recip_r.s:recip --target aarch64 --outs "" --approx 1e-6 --fp-in s2:0
for empty in 0.1..0.1 2^-1100..2^-1099; do
    run cert-error fp_lip_l.s:g fp_lip_r.s:g --target aarch64 --outs "" --approx 1 --fp-out d0 --fp-in "d0:$empty"
done
run approx-total fp_recip_l.s:recip fp_recip_r.s:recip --target aarch64 --outs "" --approx 1e-6
run cert-error fp_recip_l.s:recip fp_recip_r.s:recip --target aarch64 --outs "" --approx 3e-7
run reject fp_recip_z.s:recip fp_recip_r.s:recip --target aarch64 --outs "" --approx 1
# a Lipschitz-style contract: g against g on a perturbed argument (|d0 - d1| <= 1/1000, lipDiff:
# bound 5e-3 = K·δ, K = 5); below it, and without the gap, rejected
run approx-perturbation-partial fp_lip_l.s:g fp_lip_r.s:g --target aarch64 --outs "" --fp-out d0 \
    --fp-in d0:-1..1 --fp-in d1:-1..1 --fp-near d0:d1:1/1000 --approx 1e-2
run reject fp_lip_l.s:g fp_lip_r.s:g --target aarch64 --outs "" --fp-out d0 \
    --fp-in d0:-1..1 --fp-in d1:-1..1 --fp-near d0:d1:1/1000 --approx 4e-3
run reject fp_lip_l.s:g fp_lip_r.s:g --target aarch64 --outs "" --fp-out d0 \
    --fp-in d0:-1..1 --fp-in d1:-1..1 --approx 1e-2

echo "a64: $ok ok, $bad failed"
[ "$bad" -eq 0 ]
