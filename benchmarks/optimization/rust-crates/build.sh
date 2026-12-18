#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${WORK:=$HOME/work/nc-rust-fp}"
export CARGO_TARGET_DIR="$WORK/crate-target"
if (($# == 0)); then set -- glam statrs nalgebra num-complex ndarray; fi
for crate in "$@"; do
    cargo build --locked --release --target aarch64-unknown-linux-gnu \
        --manifest-path "$crate/Cargo.toml"
    mkdir -p "$WORK/$crate"
    cp "$CARGO_TARGET_DIR/aarch64-unknown-linux-gnu/release/libdemo_${crate//-/_}.so" \
        "$WORK/$crate/original.so"
    llvm-objdump -d --no-show-raw-insn "$WORK/$crate/original.so" > "$WORK/$crate/original.dis"
done
