#!/usr/bin/env bash
# prove.sh VARIANT SYMBOL [OPTIONS...]: place candidates/SYMBOL.s into a copy of the
# library holding SYMBOL ($WORK/VARIANT/original.so, or quad.so for the quad kernels)
# and prove the placed function equivalent to the original one (`equiv prove
# --patched`). Writes $WORK/VARIANT/SYMBOL.so and keeps the Lean modules and the report
# under $WORK/VARIANT/SYMBOL.proof/.
set -euo pipefail
cd "$(dirname "$0")"
source ./env.sh
variant=${1:?usage: prove.sh VARIANT SYMBOL}
symbol=${2:?usage: prove.sh VARIANT SYMBOL}
candidate=candidates/$symbol.s
lib=$(library "$symbol")
case "$symbol" in
    mtl5_row_*) cert=certs/row.rel ;;
    mtl5_gemv_*) cert=certs/gemv.rel ;;
    mtl5_quad_i8i32) cert=certs/quad-loop.rel ;;
    *) exit 2 ;;
esac
if [[ " $(kernels "$variant") " != *" $symbol "* ]]; then
    echo "no candidate for $symbol in the $variant build" >&2
    exit 2
fi
# The exact theorem does not observe the SIMD registers (simd_observations
# "unconstrained"), so the AAPCS64 callee-saved d8-d15 are checked here: a
# candidate that names none of v8-v15 cannot change them. The one exception is the
# quad loop's save and restore of d8 below sp, the original's own pair (the
# differential test compares d8-d15 across every call).
if grep -vE '^[[:space:]](str|ldr)[[:space:]]d8, (\[sp, #-16\]!|\[sp\], #16)$' "$candidate" |
    grep -nE '\b[vqdshb](8|9|1[0-5])\b'; then
    echo "$candidate: names a callee-saved SIMD register (v8-v15)" >&2
    exit 2
fi
dir="$WORK/$variant/$symbol.proof"
rm -rf "$dir" "$WORK/$variant/$symbol.so"
mkdir -p "$dir"
here=$PWD
cd ../../..
"$NOCOMPILER" equiv prove "$WORK/$variant/$lib.so:$symbol" "$here/$candidate:$symbol" \
    --cert "$here/$cert" --patched "$WORK/$variant/$symbol.so" \
    --keep "$dir" --mem "${REL_MEM:-8G}" "${@:3}"
