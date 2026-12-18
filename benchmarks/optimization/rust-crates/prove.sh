#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${WORK:=$HOME/work/nc-rust-fp}"
: "${NOCOMPILER:=nocompiler}"
case "${1:?usage: prove.sh crate variant symbol}" in
    statrs|glam|nalgebra|num-complex|ndarray) crate=$1 ;;
    *) exit 2 ;;
esac
variant=${2:?}
symbol=${3:?}
inputs=()
outputs=()
pre=()
default_eps=1e-5
input_array() {
    local reg=$1 count=$2 i
    for ((i=0; i<count; i++)); do inputs+=(--fp-in "[x$reg+$((8*i))]:1"); done
}
output_array() {
    local count=$1 i
    for ((i=0; i<count; i++)); do outputs+=(--fp-out "x2+$((8*i))"); done
}
case "$symbol" in
    poly16)
        default_eps=1e-6
        input_array 0 16; inputs+=(--fp-in d0:0.125); outputs+=(--fp-out d0) ;;
    mat4)
        input_array 0 16; input_array 1 16; output_array 16
        # The 128-byte objects must miss [sp-16, sp). With both ranges
        # non-wrapping, the unsigned modular distance reg-sp is at most
        # 2^64-144 exactly when the object is outside the spill.
        pre+=(--pre '16 <=u sp')
        for reg in x0 x1 x2; do
            pre+=(--pre "$reg <=u 18446744073709551488"
                  --pre "$reg - sp <=u 18446744073709551472")
        done ;;

    matvec) input_array 0 16; input_array 1 4; output_array 4 ;;
    quat|lerp)
        input_array 0 4; input_array 1 4; output_array 4
        if [[ $symbol == lerp ]]; then inputs+=(--fp-in d0:0..1); fi ;;
    dot20) input_array 0 20; input_array 1 20; outputs+=(--fp-out d0) ;;
    dot8)
        input_array 0 8; input_array 1 8; outputs+=(--fp-out d0)
        pool=$(python3 -B ndarray/zero-pool.py "$WORK/$crate/original.so" "$WORK/$crate/$variant.so")
        while IFS= read -r word; do inputs+=(--fp-in "$word"); done <<< "$pool" ;;
    sum16) input_array 0 16; outputs+=(--fp-out d0) ;;
    complex_mul) input_array 0 2; input_array 1 2; output_array 2 ;;
    complex_div)
        input_array 0 2
        inputs+=(--fp-in '[x1+0]:0.5..1' --fp-in '[x1+8]:0.25')
        output_array 2 ;;
    *) exit 2 ;;
esac
proof_dir=$(mktemp -d "$WORK/$crate/$variant-$symbol.XXXXXX")
cd ../../..
exec "$NOCOMPILER" equiv prove "$WORK/$crate/original.so:$symbol" \
    "$WORK/$crate/$variant.so:$symbol" --target aarch64 --outs "" --keep "$proof_dir" \
    --approx "${EPS:-$default_eps}" --approx-bound "${inputs[@]}" "${outputs[@]}" "${pre[@]}" "${@:4}"
