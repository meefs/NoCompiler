#!/usr/bin/env bash
# Animated GIFs of proved rewrites (../scripts/explain_gif.py), from the DSOs of build.sh and
# patch.sh. The patched function is disassembled from the patched DSO; its unreachable NOP
# padding is left out.
set -euo pipefail
cd "$(dirname "$0")"
: "${WORK:=$HOME/work/nc-rust-fp}"
out=${1:-gif}
mkdir -p "$out" "$WORK/gif"
gif() {
    local crate=$1 patched=$2 symbol=$3 name=$4 title=$5 subtitle=$6 side
    for side in original "$patched"; do
        llvm-objdump -d --no-show-raw-insn --disassemble-symbols="$symbol" "$WORK/$crate/$side.so" |
            awk '/^ *[0-9a-f]+:/ && $2 != "nop"' > "$WORK/gif/$name-$side.dis"
    done
    python3 ../scripts/explain_gif.py diff "$WORK/gif/$name-original.dis" \
        "$WORK/gif/$name-$patched.dis" "$out/$name.gif" --title "$title" --subtitle "$subtitle"
}
gif statrs optimized poly16 statrs-poly16 "statrs poly16: 39 → 11 instructions" \
    "seven coefficients, fused Horner steps · |x| ≤ 1/8 · proved |error| ≤ 5.45e-7"
gif ndarray optimized dot8 ndarray-dot8 "ndarray dot8: 30 → 11 instructions" \
    "fused vector accumulators · proved |error| ≤ 7.11e-15"
gif nalgebra f64 dot20 nalgebra-dot20 "nalgebra dot20: 59 → 23 instructions" \
    "two independent vector accumulators · proved |error| ≤ 2.91e-14"
gif glam f64 mat4 glam-mat4-f64 "glam mat4 (f64): 75 → 48 instructions" \
    "two-lane f64 FMLA · proved |error| ≤ 2.34e-15 per entry"
gif num-complex optimized complex_mul num-complex-mul "num-complex complex_mul: 10 → 9 instructions" \
    "both components contracted to FMA · proved |error| ≤ 5.56e-16"
