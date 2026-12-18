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
    mat4) ;;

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
if [[ $symbol == mat4 ]]; then
    contract="$proof_dir/contract.json"
    python3 - "$WORK/$crate/original.so" "$contract" "${EPS:-$default_eps}" <<'CONTRACT'
import hashlib
import json
import sys
from pathlib import Path

original, contract, eps = sys.argv[1:]
Path(contract).write_text(json.dumps({
    "original_sha256": hashlib.sha256(Path(original).read_bytes()).hexdigest(),
    "function": "mat4",
    "spec": {
        "precision": "f64", "absolute": eps, "exact_outputs": [],
        "inputs": [f"[x{r}+{8*i}]:1" for r in (0, 1) for i in range(16)],
        "outputs": [f"x2+{8*i}" for i in range(16)],
        "stack_disjoint": {"stack_bytes": 16, "buffers": [
            {"register": f"x{r}", "bytes": 128} for r in range(3)]},
    },
    "witness": {"sp": 16384, "gpr": [[0, 4096], [1, 8192], [2, 12288]]},
}, indent=2))
CONTRACT
    cd ../../..
    exec "$NOCOMPILER" equiv prove "$WORK/$crate/original.so:$symbol" \
        "$WORK/$crate/$variant.so:$symbol" --target aarch64 --keep "$proof_dir" \
        --contract "$contract" --approx-bound "${@:4}"
fi
cd ../../..
exec "$NOCOMPILER" equiv prove "$WORK/$crate/original.so:$symbol" \
    "$WORK/$crate/$variant.so:$symbol" --target aarch64 --outs "" --keep "$proof_dir" \
    --approx "${EPS:-$default_eps}" --approx-bound "${inputs[@]}" "${outputs[@]}" "${@:4}"
