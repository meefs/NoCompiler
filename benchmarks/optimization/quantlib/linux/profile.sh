#!/usr/bin/env bash
# Collect cpu-clock samples from the original library in both environments.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
ql=$(realpath "${1:?usage: profile.sh QUANTLIB SYSROOT OUT BOOST_INCLUDE NATIVE_BUILD}")
root=$(realpath "${2:?}")
out=$(realpath "${3:?}")
boost=$(realpath "${4:?}")
mkdir -p "${5:?}" "$out/profile"
native=$(realpath "$5")
cd "$here"
python3 -B -c 'from pathlib import Path; from pricing import build; import sys; build(*map(Path, sys.argv[1:]))' "$ql" "$root" "$out"

cd "$native"
cmake -S "$ql" -B . -G Ninja -DCMAKE_CXX_COMPILER=clang++ \
    -DCMAKE_PROJECT_INCLUDE="$here/targets.cmake" -DCMAKE_CXX_FLAGS_RELEASE="-O3 -gline-tables-only" \
    -DBUILD_SHARED_LIBS=ON -DQL_BUILD_EXAMPLES=OFF -DQL_BUILD_TEST_SUITE=OFF \
    -DCMAKE_UNITY_BUILD=ON -DCMAKE_UNITY_BUILD_BATCH_SIZE=12 \
    -DCMAKE_POLICY_DEFAULT_CMP0167=OLD -DBoost_NO_BOOST_CMAKE=ON \
    -DBoost_INCLUDE_DIR="$boost" -DQL_ENABLE_DEFAULT_WARNING_LEVEL=OFF
cmake --build . --target ql_library -j "${JOBS:-11}"
for f in "$here"/{tests,repeat}.cpp "$ql"/test-suite/{utilities,europeanoption,fdmlinearop}.cpp; do
    clang++ -std=c++17 -O2 -gline-tables-only -I. -I"$ql" -I"$here" -isystem "$boost" -c "$f"
done
clang++ -fuse-ld=lld tests.o utilities.o europeanoption.o fdmlinearop.o repeat.o \
    -Lql -lQuantLib -Wl,-rpath,"$native/ql" -o profile-price

record() {
    local prefix=$1
    shift
    perf record -e cpu-clock:u -F 3999 -o "$prefix.data" -- "$@"
    perf script -i "$prefix.data" -F ip,sym,symoff,dso --no-demangle > "$prefix.txt"
}
for case in Fdm Mc Qmc; do
    record "profile$case" ./profile-price --run_test="profile$case" --report_level=short
done

cd "$out"
for case in FdmLinearOpTests/testFdmHestonAmerican EuropeanOptionTests/testMcEngines EuropeanOptionTests/testQmcEngines; do
    for i in 1 2 3; do
        prefix=profile/${case##*/}-$i
        perf record -d -e cpu-clock:u -F 3999 -o "$prefix.data" -- qemu-aarch64-static \
            -perfmap -L "$root" -E LD_LIBRARY_PATH="$out/original/lib" tests/price \
            --run_test="QuantLibTests/$case"
        perf script -i "$prefix.data" --show-mmap-events -F ip,sym,dso > "$prefix.txt"
    done
done
python3 -B "$here/hotspots.py" "$out/profile" "$native" "$out/hotspots.csv"
