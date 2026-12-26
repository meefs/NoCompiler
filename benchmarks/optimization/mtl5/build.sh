#!/usr/bin/env bash
# Build the original kernel libraries: kernels.cpp against the pinned MTL5, -O3, one shared
# library per compiler baseline ($VARIANTS), with the disassembly of each exported kernel;
# for Cortex-A78AE also quad.so, the quad GEMM micro-kernel (quad.cpp) with MTL5's native
# fast GEMM on Highway's static NEON target.
set -euo pipefail
cd "$(dirname "$0")"
source ./env.sh
for variant in $VARIANTS; do
    out="$WORK/$variant"
    mkdir -p "$out"
    "$ZIG" c++ -target aarch64-linux-gnu -mcpu="$variant" -std=c++20 -O3 -DNDEBUG -g0 -fPIC \
        -fvisibility=hidden -fno-exceptions -I "$MTL5_SRC/include" -c kernels.cpp -o "$out/kernels.o"
    # No debug information (it would record the source paths). The kernels are leaf
    # functions: link without the C++ runtime. The build-id note gives
    # `equiv prove --patched` a PT_NOTE header to turn into the candidates' segment.
    ld.lld -shared --strip-debug --build-id=sha1 -z noexecstack "$out/kernels.o" -o "$out/original.so"
    llvm-objdump -d --no-show-raw-insn "--disassemble-symbols=${KERNELS// /,}" "$out/original.so" \
        > "$out/original.dis"
    printf '%s %s\n' "$(sha256sum "$out/original.so" | cut -c1-64)" "$out/original.so"
    [[ $variant == cortex_a78ae ]] || continue
    "$ZIG" c++ -target aarch64-linux-gnu -mcpu="$variant" -std=c++20 -O3 -DNDEBUG -g0 -fPIC \
        -fvisibility=hidden -fno-exceptions -DMTL5_NATIVE_FAST_GEMM -DMTL5_HAS_HIGHWAY \
        -I "$MTL5_SRC/include" -I "$WORK/src/highway" -c quad.cpp -o "$out/quad.o"
    ld.lld -shared --strip-debug --build-id=sha1 -z noexecstack "$out/quad.o" -o "$out/quad.so"
    llvm-objdump -d --no-show-raw-insn "--disassemble-symbols=${QUAD_KERNELS// /,}" "$out/quad.so" \
        > "$out/quad.dis"
    printf '%s %s\n' "$(sha256sum "$out/quad.so" | cut -c1-64)" "$out/quad.so"
done
