#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
ql=$(realpath "${1:?usage: check.sh QUANTLIB SYSROOT OUT BOOST_INCLUDE NATIVE_BUILD EXPERIMENT}")
root=$(realpath "$2")
out=$(realpath "$3")
boost=$(realpath "$4")
native=$(realpath "$5")
exp=$(realpath "$6")
# Observe the complete final rollback grid and interpolated price of the
# upstream Heston case, with no instrumentation in either solver.
sed '/const Real npvExpected = 5.641648;/a\    std::fwrite(\&rhs[0], sizeof(Real), rhs.size(), stdout);\n    std::fwrite(\&npv, sizeof(Real), 1, stdout);' \
    "$ql/test-suite/fdmlinearop.cpp" > "$exp/observe.cpp"
for arch in native arm; do
    target=()
    if [[ $arch == native ]]; then
        original=$native/ql
        includes=(-I"$native" -I"$ql" -isystem "$boost")
        objects=$native
    else
        original=$out/original/lib
        target=(--target=aarch64-linux-gnu --sysroot="$root" --gcc-toolchain="$root/usr")
        includes=(-I"$out/dist/include")
        objects=$out/tests
    fi
    dir=$exp/$arch
    test -f "$dir/libQuantLib.so.1"
    clang++ -std=c++17 -O2 -fuse-ld=lld "${target[@]}" "${includes[@]}" "$here/check.cpp" \
        "$original/libQuantLib.so" -o "$dir/check"
    for variant in original cached; do
        lib=$original
        if [[ $variant == cached ]]; then lib=$dir; fi
        if [[ $arch == native ]]; then
            LD_LIBRARY_PATH="$lib" "$dir/check" > "$dir/$variant.bin"
        else
            qemu-aarch64-static -L "$root" -E LD_LIBRARY_PATH="$lib" "$dir/check" > "$dir/$variant.bin"
        fi
    done
    cmp "$dir/original.bin" "$dir/cached.bin"
    sha256sum "$dir/"*.bin
    clang++ -std=c++17 -O2 -fuse-ld=lld "${target[@]}" "${includes[@]}" -I"$ql/test-suite" \
        "$exp/observe.cpp" "$objects"/{tests,utilities}.o "$original/libQuantLib.so" -o "$dir/observe"
    for variant in original cached; do
        lib=$original
        if [[ $variant == cached ]]; then lib=$dir; fi
        run=("$dir/observe" --run_test=QuantLibTests/FdmLinearOpTests/testFdmHestonAmerican
             --log_level=nothing --report_level=no)
        if [[ $arch == native ]]; then
            LD_LIBRARY_PATH="$lib" "${run[@]}" > "$dir/$variant.grid"
        else
            qemu-aarch64-static -L "$root" -E LD_LIBRARY_PATH="$lib" "${run[@]}" > "$dir/$variant.grid"
        fi
        [[ $(stat -c%s "$dir/$variant.grid") == 160008 ]]
    done
    cmp "$dir/original.grid" "$dir/cached.grid"
    sha256sum "$dir/"*.grid
done

clang++ -std=c++17 -O2 -fuse-ld=lld "${target[@]}" "${includes[@]}" "$here/check.cpp" \
    "$exp/arm/libQuantLib.a" -o "$exp/arm/check-static"
qemu-aarch64-static -L "$root" "$exp/arm/check-static" > "$exp/arm/static.bin"
cmp "$exp/arm/original.bin" "$exp/arm/static.bin"
