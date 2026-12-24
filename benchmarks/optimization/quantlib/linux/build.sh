#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
ql=$(realpath "${1:?usage: build.sh QUANTLIB SYSROOT OUT}")
root=$(realpath "${2:?}")
mkdir -p "${3:?}"
out=$(realpath "$3")
build="$out/build"
pin=$(python3 -B -c 'import sys; sys.path.insert(0, sys.argv[1]); from package import PIN; print(PIN)' "$here/..")
if [[ $(git -C "$ql" rev-parse HEAD) != "$pin" || -n $(git -C "$ql" status --porcelain) ]]; then
    echo "Use a clean QuantLib checkout at $pin" >&2
    exit 1
fi
if [[ -e $out/dist ]]; then
    echo "Use an output directory without an existing dist/" >&2
    exit 1
fi
cmake -S "$ql" -B "$build" -G Ninja \
    -DCMAKE_SYSTEM_NAME=Linux -DCMAKE_SYSTEM_PROCESSOR=aarch64 \
    -DCMAKE_CXX_COMPILER=clang++ -DCMAKE_CXX_COMPILER_TARGET=aarch64-linux-gnu \
    -DCMAKE_CXX_COMPILER_EXTERNAL_TOOLCHAIN="$root/usr" -DCMAKE_SYSROOT="$root" \
    -DCMAKE_EXE_LINKER_FLAGS=-fuse-ld=lld \
    -DCMAKE_SHARED_LINKER_FLAGS="-fuse-ld=lld -Wl,--no-relax -Wl,--build-id=none -Wl,-z,defs" \
    -DCMAKE_PROJECT_INCLUDE="$here/targets.cmake" -DCMAKE_CXX_FLAGS_RELEASE=-O3 \
    -DBUILD_SHARED_LIBS=ON -DQL_BUILD_EXAMPLES=OFF -DQL_BUILD_TEST_SUITE=OFF \
    -DCMAKE_UNITY_BUILD=ON -DCMAKE_UNITY_BUILD_BATCH_SIZE=12 \
    -DCMAKE_POLICY_DEFAULT_CMP0167=OLD -DBoost_NO_BOOST_CMAKE=ON \
    -DBoost_INCLUDE_DIR="$root/usr/include" -DQL_ENABLE_DEFAULT_WARNING_LEVEL=OFF
cmake --build "$build" --target ql_library -j "${JOBS:-14}"
cmake --install "$build" --prefix "$out/original" >/dev/null
(
    cd "$build"
    ninja -t inputs ql_library | grep '\.o$' > objects.list
    llvm-ar rcsD "$out/original/lib/new.a" @objects.list
    mv "$out/original/lib/new.a" "$out/original/lib/libQuantLib.a"
)
mkdir -p "$out/dist/lib" "$out/dist/proofs"
cp -a "$out/original/include" "$out/dist/"
cp "$here/nc_inverse.h" "$out/dist/include/"
cp "$ql/LICENSE.TXT" "$out/dist/LICENSE"
cp -a "$out/original/lib"/libQuantLib.* "$out/dist/lib/"
cp "$here/README.md" "$out/dist/"
python3 -B "$here/../package.py" "$out/dist"
python3 -B "$here/../package.py" "$out/dist" --verify --original "$out/original"
(cd "$here/../../../../lean" && lake env lean "$out/dist/proofs/QuantLib.lean") | tee "$out/lean.log"
bash "$here/test.sh" "$ql" "$root" "$out" 2>&1 | tee "$out/tests.log"
(
    cd "$out"
    tar -czf quantlib-linux-aarch64.tar.gz dist
    sha256sum quantlib-linux-aarch64.tar.gz > quantlib-linux-aarch64.tar.gz.sha256
)
