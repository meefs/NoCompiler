#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
ql=$(realpath "${1:?usage: test.sh QUANTLIB SYSROOT OUT}")
root=$(realpath "${2:?}")
out=$(realpath "${3:?}")
dist="$out/dist"
mkdir -p "$out/tests"
cd "$out/tests"
cxx=(clang++ --target=aarch64-linux-gnu --sysroot="$root" --gcc-toolchain="$root/usr"
     -std=c++17 -O2 -I"$dist/include")
sources=("$here/tests.cpp" "$ql"/test-suite/{utilities,mersennetwister,lowdiscrepancysequences,operators,fdmlinearop,distributions}.cpp)
pids=()
for source in "${sources[@]}"; do
    "${cxx[@]}" -c "$source" &
    pids+=($!)
done
for pid in "${pids[@]}"; do wait "$pid"; done
for variant in original dist; do
  lib="$out/$variant/lib"
  for ext in so a; do
    echo "Testing $variant/lib/libQuantLib.$ext"
    "${cxx[@]}" -fuse-ld=lld tests.o utilities.o mersennetwister.o lowdiscrepancysequences.o \
        operators.o fdmlinearop.o distributions.o "$lib/libQuantLib.$ext" -o "tests-$ext"
    qemu-aarch64-static -L "$root" -E LD_LIBRARY_PATH="$lib" "./tests-$ext" \
        --run_test='inverseWrapper:QuantLibTests/MersenneTwisterTests,OperatorTests:QuantLibTests/LowDiscrepancyTests/testSobol,testSobolSkipping:QuantLibTests/DistributionTests/testInverseCumulativeNormal:QuantLibTests/FdmLinearOpTests/testFirstDerivativesMapApply,testTripleBandMapSolve,testFdmHestonAmerican' \
        --report_level=short --log_level=test_suite --color_output=no
  done
done
