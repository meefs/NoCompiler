#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${WORK:=$HOME/work/nc-rust-fp}"
python3 patch.py "$WORK/statrs/original.so" "$WORK/statrs/optimized.so" poly16=statrs/poly16.S
python3 patch.py "$WORK/glam/original.so" "$WORK/glam/f64.so" \
    mat4=glam/mat4-f64.S matvec=glam/matvec-f64.S lerp=glam/lerp.S
python3 patch.py "$WORK/glam/original.so" "$WORK/glam/f32.so" \
    mat4=glam/mat4-f32.S matvec=glam/matvec-f32.S
python3 patch.py "$WORK/glam/original.so" "$WORK/glam/quat.so" quat=glam/quat.S
python3 patch.py "$WORK/nalgebra/original.so" "$WORK/nalgebra/f64.so" \
    mat4=glam/mat4-f64.S dot20=nalgebra/dot20.S
python3 patch.py "$WORK/nalgebra/original.so" "$WORK/nalgebra/f32.so" mat4=glam/mat4-f32.S
python3 patch.py "$WORK/num-complex/original.so" "$WORK/num-complex/optimized.so" \
    complex_mul=num-complex/mul.S complex_div=num-complex/div.S
python3 patch.py "$WORK/ndarray/original.so" "$WORK/ndarray/optimized.so" \
    dot8=ndarray/dot8.S sum16=ndarray/sum16.S
