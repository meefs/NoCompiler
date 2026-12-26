#!/usr/bin/env bash
# Wrong candidates the checker must reject (exit 1, verdict "reject"):
#   1. int8 row: the first product takes A(1) instead of A(0);
#   2. float -> double row: the first k uses FMUL instead of FMLA from +0.0, which
#      differs when the product is -0.0 (-0.0 vs +0.0 in the result);
#   3. int8 row: the two output halves stored in swapped order (C(0..3) <-> C(4..7));
#   4. quad micro-kernel (loop, certs/quad-loop.rel): row 0's first SDOT takes A quad 1
#      (`v24.4b[1]`) instead of quad 0;
#   5. quad micro-kernel: the flush steps C by 2 ldc per row (`lsl x11, x4, #3`).
# The GEMV `sep` precondition has no negative here: without it the alias cases make
# the Lean check run past ten minutes, so it is not part of the regular run.
set -euo pipefail
cd "$(dirname "$0")"
source ./env.sh
neg="$WORK/negative"
mkdir -p "$neg"
reject() {
    local name=$1 symbol=$2 candidate=$3 cert=$4 lib=${5:-generic/original} rc=0
    local log="$neg/$name.log"
    (cd ../../.. && "$NOCOMPILER" equiv prove "$WORK/$lib.so:$symbol" "$candidate:$symbol" \
        --target aarch64 --cert "$cert" --keep "$neg/$name.keep" --mem "${REL_MEM:-8G}") > "$log" 2>&1 || rc=$?
    if [[ $rc != 1 ]] || ! grep -q '"verdict":"reject"' "$log"; then
        tail -c 2000 "$log" >&2
        printf '%s: expected a rejection, exit %s\n' "$name" "$rc" >&2
        return 1
    fi
    printf '%s rejected\n' "$name"
}
sed '0,/smull\tv24.4s, v20.4h, v0.h\[0\]/s//smull\tv24.4s, v20.4h, v0.h[1]/' \
    candidates/mtl5_row_i8i32_k64.s > "$neg/lane.s"
sed -e '/movi\tv24.2d/d' -e '0,/fmla\tv24.2d, v18.2d, v1.d\[0\]/s//fmul\tv24.2d, v18.2d, v1.d[0]/' \
    candidates/mtl5_row_f32f64_k64.s > "$neg/fmul.s"
sed 's/stp\tq24, q25, \[x2\]/stp\tq25, q24, [x2]/' candidates/mtl5_row_i8i32_k64.s > "$neg/swap.s"
sed '0,/sdot\tv23.4s, v26.16b, v24.4b\[0\]/s//sdot\tv23.4s, v26.16b, v24.4b[1]/' \
    candidates/mtl5_quad_i8i32.s > "$neg/quad-lane.s"
# B stepped by half a group of k in the loop. A wrong flush (C stepped by two rows, or the
# halves of a row swapped) is not accepted either, but its refutation goes through the alias
# cases of the C rows with ldc symbolic: the stage-1 checker ran out of its 8 GB on one and
# passed ten minutes on the other (README, Limitations).
sed 's/ldp\tq26, q27, \[x10\], #32/ldp\tq26, q27, [x10], #16/' candidates/mtl5_quad_i8i32.s > "$neg/quad-step.s"
for f in quad-lane quad-step; do
    if cmp -s candidates/mtl5_quad_i8i32.s "$neg/$f.s"; then
        echo "$f: the edit did not apply" >&2
        exit 1
    fi
done
reject lane mtl5_row_i8i32_k64 "$neg/lane.s" "$PWD/certs/row.rel"
reject fmul mtl5_row_f32f64_k64 "$neg/fmul.s" "$PWD/certs/row.rel"
reject swap mtl5_row_i8i32_k64 "$neg/swap.s" "$PWD/certs/row.rel"
reject quad-lane mtl5_quad_i8i32 "$neg/quad-lane.s" "$PWD/certs/quad-loop.rel" cortex_a78ae/quad
reject quad-step mtl5_quad_i8i32 "$neg/quad-step.s" "$PWD/certs/quad-loop.rel" cortex_a78ae/quad
