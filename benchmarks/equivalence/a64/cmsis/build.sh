#!/bin/bash
# Compile CMSIS-DSP f32 functions (portable C) for AArch64 in several variants.
# usage: build.sh CMSIS_DSP_DIR CMSIS_CORE_INCLUDE SYSROOT OUTDIR
set -e
C=$1; CORE=$2; SR=$3; OUT=$4
mkdir -p "$OUT"
CC=(clang --target=aarch64-linux-gnu --sysroot="$SR" -fno-asynchronous-unwind-tables -w
    -I"$C/Include" -I"$C/PrivateInclude" -I"$CORE")
declare -A V=(
  [ref]="-O2 -fno-vectorize -fno-slp-vectorize -fno-unroll-loops -ffp-contract=off"
  [fma]="-O2 -fno-vectorize -fno-slp-vectorize -fno-unroll-loops -ffp-contract=fast"
  [o3]="-O3 -ffp-contract=off"
  [o3fast]="-O3 -ffast-math"
  [unroll]="-O2 -fno-vectorize -fno-slp-vectorize -fno-unroll-loops -ffp-contract=off -DARM_MATH_LOOPUNROLL"
  [neon]="-O2 -ffp-contract=off -DARM_MATH_NEON"
  [vec2]="-O3 -fno-unroll-loops -ffp-contract=off -mllvm -force-vector-width=2 -mllvm -force-vector-interleave=1"
  [vec2fast]="-O3 -fno-unroll-loops -ffast-math -mllvm -force-vector-width=2 -mllvm -force-vector-interleave=1"
  [vec4fast]="-O3 -fno-unroll-loops -ffast-math -mllvm -force-vector-interleave=1"
)
for f in BasicMathFunctions/arm_dot_prod_f32 BasicMathFunctions/arm_scale_f32 BasicMathFunctions/arm_add_f32 \
         BasicMathFunctions/arm_mult_f32 BasicMathFunctions/arm_offset_f32 BasicMathFunctions/arm_negate_f32 \
         BasicMathFunctions/arm_abs_f32 StatisticsFunctions/arm_mean_f32 StatisticsFunctions/arm_power_f32 \
         StatisticsFunctions/arm_rms_f32; do
  n=$(basename "$f" _f32); n=${n#arm_}
  for v in "${!V[@]}"; do
    "${CC[@]}" ${V[$v]} -c "$C/Source/$f.c" -o "$OUT/$n.$v.o"
  done
done
