#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${WORK:=$HOME/work/nc-rust-fp}"
: "${CC:=cc}"
: "${ROUNDS:=64}"
# For cross builds, CC may name a wrapper and RUNNER may name a QEMU wrapper.
"$CC" -O3 -Wall -Wextra -Werror measure.c -ldl -o "$WORK/measure"
runner=()
if [[ -n ${RUNNER:-} ]]; then runner+=("$RUNNER"); fi
while read -r crate variant symbol eps; do
    printf '%s %s ' "$crate" "$variant"
    "${runner[@]}" "$WORK/measure" "$WORK/$crate/original.so" "$WORK/$crate/$variant.so" \
        "$symbol" "$eps" "$ROUNDS"
done < cases.tsv
