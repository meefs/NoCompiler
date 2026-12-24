#!/usr/bin/env bash
# Cross-compile the original QuantLib translation units.
set -euo pipefail
ql=${1:?usage: build.sh QUANTLIB BOOST_INCLUDE XPACK_ROOT OUT}
boost=${2:?}
toolchain=${3:?}
out=${4:?}
sysroot="$toolchain/aarch64-none-elf"
gcc="$toolchain/bin/aarch64-none-elf-g++"
inc="$sysroot/include/c++/$("$gcc" -dumpfullversion)"
mkdir -p "$out"
here=$(cd "$(dirname "$0")" && pwd)
for unit in math/randomnumbers/{sobolrsg,mt19937uniformrng} \
            methods/finitedifferences/{operators/triplebandlinearop,tridiagonaloperator} inverse; do
    args=(-std=c++17 -O3 -I"$ql" -isystem "$boost" -c)
    if [[ $unit == inverse ]]; then
        # Make the inline entry visible and keep tail_value as a returning BL.
        args+=(-fno-optimize-sibling-calls "$here/inverse.cpp")
    else
        args+=("$ql/ql/$unit.cpp")
    fi
    "$gcc" "${args[@]}" -o "$out/${unit##*/}-gcc.o"
    clang++ --target=aarch64-none-elf --sysroot="$sysroot" \
        -isystem "$inc" -isystem "$inc/aarch64-none-elf" "${args[@]}" \
        -o "$out/${unit##*/}-clang.o"
done
