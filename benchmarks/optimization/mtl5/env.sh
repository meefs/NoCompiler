#!/usr/bin/env bash
# Source this file. Pins the upstream sources and names the tools.
: "${WORK:=$HOME/work/nc-mtl5}"
: "${NOCOMPILER:=nocompiler}"
: "${ZIG:=zig}"
MTL5_COMMIT=06e75c97ace2bd7af33ffbb67f537ef98c0fb361
MP_BLAS_COMMIT=7595fcc95f210286125037e11b0f666fcacbb77b
SYNAPSE_COMMIT=b43d613c30942450a50b337dffeb54a5f56220e4
HIGHWAY_COMMIT=2607d3b5b0113992fe84d3848859eae13b3b52c1  # 1.4.0, the tag MTL5's CMake fetches
MTL5_SRC="$WORK/src/mtl5"
# The two compiler baselines: generic Armv8-A and a target-specific Cortex-A78AE build
# (Armv8.2-A with the dot-product extension).
VARIANTS="generic cortex_a78ae"
# The kernels' exported symbols (kernels.cpp, original.so).
KERNELS="mtl5_row_i8i32_k64 mtl5_row_i8i32_k256 mtl5_row_f32f64_k64 mtl5_gemv_i8i32_8x64"
# The INT8 quad GEMM micro-kernel (quad.cpp, quad.so; Cortex-A78AE build only: the generic
# build has no dot product, and Highway's emulation uses pairwise adds outside the model).
QUAD_KERNELS="mtl5_quad_i8i32"
# The kernels with a candidate for VARIANT. The generic build's GEMV has none: hoisting
# x and batching the stores is no faster there under llvm-mca (README).
kernels() {
    if [[ $1 == generic ]]; then
        echo "${KERNELS/ mtl5_gemv_i8i32_8x64/}"
    else
        echo "$KERNELS $QUAD_KERNELS"
    fi
}
# The library of $WORK/VARIANT that holds SYMBOL.
library() {
    if [[ $1 == mtl5_quad_* ]]; then echo quad; else echo original; fi
}
export WORK NOCOMPILER ZIG MTL5_SRC
