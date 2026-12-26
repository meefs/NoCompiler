#!/usr/bin/env bash
# Differential tests, instruction counts and llvm-mca estimates, and timings.
#
# For each compiler baseline and kernel: harness/measure.c compares original.so with
# SYMBOL.so on 4,000 boundary and random cases (bit for bit) and, with ROUNDS > 0,
# times the GEMM / GEMV driver around both; `mca.py kernel` counts the executed
# instructions of one call under QEMU and estimates its cycles with llvm-mca;
# harness/backends.cpp times MTL5's own GEMM paths and the driver around both libraries
# on the same matrices and checks that they agree; `mca.py gemm` traces one GEMM of each
# path at N = $MCA_N and estimates its cycles. For the quad GEMM micro-kernel (quad.so,
# Cortex-A78AE): the differential test, `mca.py kernel` at the panel depths $QUAD_KP, and
# harness/prefill.cpp on the transformer shapes $PREFILL_SHAPES (every path bit for bit,
# timed with ROUNDS) with `mca.py prefill` counting each path's instructions.
# PARTS selects what runs (default all): diff (the differential tests), kernel (per call),
# gemm (backends.cpp), prefill; SYMBOLS restricts diff and kernel to those kernels.
# On an x86-64 host, source ../rust-crates/cross-env.sh first (CC and RUNNER); on
# AArch64 Linux leave RUNNER unset and use a native CC. Results go to $WORK/results/.
set -euo pipefail
cd "$(dirname "$0")"
source ./env.sh
: "${CC:=cc}"
: "${ROUNDS:=16}"
: "${SIZES:=64 128 256}"
: "${MCPU:=cortex-a78ae}"
: "${LLVM_MCA:=llvm-mca}"
: "${MCA_N:=64}"
: "${PARTS:=diff kernel gemm prefill}"
: "${QUAD_KP:=64 256 512}"
# GEMV (decode, M = 1 or a few tokens) and GEMM (prefill) shapes MxKxN, at the sizes traced
# under QEMU (README: the full shapes and the reduction of M and N; K is kept).
: "${PREFILL_SHAPES:=1x768x2304 1x4096x4096 4x4096x1024 64x512x64 128x768x128 128x3072x32 128x1024x128 64x2048x128 64x4096x64 32x11008x64 77x768x201}"
: "${PREFILL_PATHS:=mtl5-generic mtl5-blocked mtl5-quad mtl5-gemv quad-original quad-optimized}"
part() { [[ " $PARTS " == *" $1 "* ]]; }
export LLVM_MCA
out="${RESULTS:-$WORK/results}"
mkdir -p "$out"
"$CC" -O3 -Wall -Wextra -Werror harness/measure.c -ldl -lm -o "$WORK/measure"
"$CC" -O2 -Wall -Wextra -Werror harness/once.c -ldl -o "$WORK/once"
runner=()
if [[ -n ${RUNNER:-} ]]; then runner+=("$RUNNER"); fi
hwy="$WORK/src/highway"
for variant in $VARIANTS; do
    "$ZIG" c++ -target aarch64-linux-gnu -mcpu="$variant" -std=c++20 -O3 -DNDEBUG \
        -DMTL5_NATIVE_FAST_GEMM -DMTL5_HAS_HIGHWAY -I "$MTL5_SRC/include" -I "$hwy" \
        harness/backends.cpp "$hwy"/hwy/{abort,targets,per_target,print}.cc \
        -o "$WORK/backends-$variant" 2>/dev/null
    for symbol in $(kernels "$variant"); do
        part diff || part kernel || break
        if [[ -n ${SYMBOLS:-} && " $SYMBOLS " != *" $symbol "* ]]; then continue; fi
        lib=$(library "$symbol")
        if part diff; then
            "${runner[@]}" "$WORK/measure" "$WORK/$variant/$lib.so" "$WORK/$variant/$symbol.so" \
                "$symbol" "$ROUNDS" "$SIZES" | sed "s/^/$variant /"
        fi
        part kernel || continue
        depths="-"
        if [[ $symbol == mtl5_quad_i8i32 ]]; then depths=$QUAD_KP; fi
        for kp in $depths; do
            for l in "$lib" "$symbol"; do
                # QEMU traces the call (RUNNER, or qemu-aarch64-static, also on AArch64 hosts).
                # shellcheck disable=SC2046
                python3 -B mca.py --mcpu "$MCPU" kernel "$WORK/once" "$WORK/$variant/$l.so" "$symbol" \
                    $([[ $kp == - ]] || echo "$kp") |
                    sed "s/^/$variant /"
            done
        done
    done | if part diff || part kernel; then tee "$out/$variant.txt"; else cat; fi
    if part gemm; then
        # shellcheck disable=SC2086
        "${runner[@]}" "$WORK/backends-$variant" "$WORK/$variant" "$ROUNDS" $SIZES | tee "$out/backends-$variant.txt"
        for symbol in mtl5_row_i8i32_k64 mtl5_row_i8i32_k256 mtl5_row_f32f64_k64; do
            paths="mtl5-generic mtl5-blocked original optimized"
            if [[ $symbol == *i8i32* ]]; then paths="$paths mtl5-quad"; fi
            # shellcheck disable=SC2086
            python3 -B mca.py --mcpu "$MCPU" gemm "$WORK/backends-$variant" "$WORK/$variant" "$symbol" "$MCA_N" $paths
        done | sed "s/^/$variant /" | tee "$out/gemm-mca-$variant.txt"
    fi
    if part prefill && [[ -f $WORK/$variant/quad.so ]]; then
        "$ZIG" c++ -target aarch64-linux-gnu -mcpu="$variant" -std=c++20 -O3 -DNDEBUG \
            -DMTL5_NATIVE_FAST_GEMM -DMTL5_HAS_HIGHWAY -I "$MTL5_SRC/include" -I "$hwy" \
            harness/prefill.cpp "$hwy"/hwy/{abort,targets,per_target,print}.cc \
            -o "$WORK/prefill-$variant" 2>/dev/null
        # shellcheck disable=SC2086
        "${runner[@]}" "$WORK/prefill-$variant" "$WORK/$variant" "$ROUNDS" $PREFILL_SHAPES |
            tee "$out/prefill-$variant.txt"
        for shape in $PREFILL_SHAPES; do
            paths=$PREFILL_PATHS
            if [[ $shape != 1x* ]]; then paths=${paths/mtl5-gemv/}; fi
            # shellcheck disable=SC2086
            python3 -B mca.py --mcpu "$MCPU" prefill "$WORK/prefill-$variant" "$WORK/$variant" "$shape" $paths
        done | sed "s/^/$variant /" | tee "$out/prefill-mca-$variant.txt"
    fi
done
