#!/usr/bin/env bash
# Reproducible native AArch64 build script for the QuantLib 1.45.0 NoCompiler benchmark.
#
# Tested environment:
#   - Hardware : Qualcomm Oryon AArch64 (implementer 0x51, part 0x001, variant 0x1, rev 1), 10 cores
#   - OS       : Ubuntu 24.04 aarch64
#   - Compiler : Ubuntu clang 15.0.7 (aarch64-unknown-linux-gnu)
#   - Linker   : GNU ld for QuantLib, lld-15 for kernels
#   - CMake    : 3.28.3, Ninja
#   - QuantLib : commit c7690e5a88017fce0ce806832256fcab92e676c3 (1.45-dev)
#
# Usage:
#   ./build.sh [WORK_DIR]
#   (defaults to WORK_DIR=/tmp/ql-work)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WORK_DIR="${1:-/tmp/ql-work}"
QL_COMMIT="c7690e5a88017fce0ce806832256fcab92e676c3"
CXX="${CXX:-/usr/bin/clang++-15}"
CC="${CC:-/usr/bin/clang-15}"
BOOST_INC="${BOOST_INC:-$WORK_DIR/boost-root/usr/include}"

mkdir -p "$WORK_DIR"

echo "==> 1. Fetch QuantLib (${QL_COMMIT})"
if [ ! -d "$WORK_DIR/QuantLib/.git" ]; then
    git clone --no-checkout --filter=blob:none https://github.com/lballabio/QuantLib.git "$WORK_DIR/QuantLib"
fi
if ! git -C "$WORK_DIR/QuantLib" cat-file -e "$QL_COMMIT^{commit}"; then
    git -C "$WORK_DIR/QuantLib" fetch --depth 1 origin "$QL_COMMIT"
fi
git -C "$WORK_DIR/QuantLib" checkout "$QL_COMMIT"

# Clang takes these objects from the host GCC installation. Even a change
# in their .comment changes the GNU build ID and the verified ELF digest.
CRT_DEB="libgcc-13-dev_13.3.0-6ubuntu2~24.04.1_arm64.deb"
CRT_SHA256="609a9410d9a1f25a1cb7847de92ee9f438336a0a3a82d282c3686f52ddd61526"
CRT_DIR="$WORK_DIR/quantlib-crt"
(
    cd "$WORK_DIR"
    if ! echo "$CRT_SHA256  $CRT_DEB" | sha256sum --check --status; then
        curl --fail --silent --show-error --location --retry 3 \
            "https://snapshot.ubuntu.com/ubuntu/20261210T000000Z/pool/main/g/gcc-13/$CRT_DEB" \
            -o "$CRT_DEB"
    fi
    echo "$CRT_SHA256  $CRT_DEB" | sha256sum --check
    dpkg-deb -x "$CRT_DEB" gcc-root
    mkdir -p quantlib-crt
    cp gcc-root/usr/lib/gcc/aarch64-linux-gnu/13/crt{begin,end}S.o quantlib-crt/
)

echo "==> 2. Configure & build original libQuantLib.so.1.45.0 (Release, shared, Clang 15)"
cmake -S "$WORK_DIR/QuantLib" -B "$WORK_DIR/build-native" -G Ninja \
    -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_C_COMPILER="$CC" \
    -DCMAKE_CXX_COMPILER="$CXX" \
    -DCMAKE_INSTALL_PREFIX="$WORK_DIR/install-orig" \
    -DCMAKE_SHARED_LINKER_FLAGS="-B$CRT_DIR" \
    -DBUILD_SHARED_LIBS=ON \
    -DQL_BUILD_EXAMPLES=OFF \
    -DQL_BUILD_TEST_SUITE=OFF \
    -DQL_BUILD_FUZZ_TEST_SUITE=OFF \
    -DBOOST_INCLUDEDIR="$BOOST_INC"

cmake --build "$WORK_DIR/build-native" --parallel "${CMAKE_BUILD_PARALLEL_LEVEL:-4}"
cmake --install "$WORK_DIR/build-native"

ORIG_SO="$WORK_DIR/install-orig/lib/libQuantLib.so.1.45.0"
echo "==> Original library SHA-256:"
sha256sum "$ORIG_SO"

echo "==> 3. Patch libQuantLib.so.1.45.0 with verified AArch64 kernels (checks EXPECTED_ORIG_SHA256)"
python3 "$SCRIPT_DIR/patch.py" "$ORIG_SO" "$WORK_DIR/opt"

echo "==> 4. Build benchmark driver (Boost.Test FdmLinearOpTests + EuropeanOptionTests + profile*)"
mkdir -p "$WORK_DIR/bench"
cat > "$WORK_DIR/bench/main.cpp" << 'EOF'
#define BOOST_TEST_MODULE QuantLibNative
#include <boost/test/included/unit_test.hpp>
EOF

cat > "$WORK_DIR/bench/repeat.cpp" << 'EOF'
#include <boost/test/unit_test.hpp>
#include "toplevelfixture.hpp"

// Declared in QuantLib's test-suite/{fdmlinearop,europeanoption}.cpp
namespace QuantLib { class FdmLinearOpTest; class EuropeanOptionTest; }
extern void testFdmHestonExpressImpl();

BOOST_AUTO_TEST_CASE(profileFdm) {
    auto& master = boost::unit_test::framework::master_test_suite();
    auto id = master.get("QuantLibTests");
    auto& ql = boost::unit_test::framework::get<boost::unit_test::test_suite>(id);
    auto& fdm = boost::unit_test::framework::get<boost::unit_test::test_suite>(ql.get("FdmLinearOpTests"));
    auto& tc = boost::unit_test::framework::get<boost::unit_test::test_case>(fdm.get("testFdmHestonExpress"));
    for (int i = 0; i < 50; ++i) tc.p_test_func.get()();
}

BOOST_AUTO_TEST_CASE(profileQmc) {
    auto& master = boost::unit_test::framework::master_test_suite();
    auto& ql = boost::unit_test::framework::get<boost::unit_test::test_suite>(master.get("QuantLibTests"));
    auto& eo = boost::unit_test::framework::get<boost::unit_test::test_suite>(ql.get("EuropeanOptionTests"));
    auto& tc = boost::unit_test::framework::get<boost::unit_test::test_case>(eo.get("testQmcEngines"));
    for (int i = 0; i < 100; ++i) tc.p_test_func.get()();
}

BOOST_AUTO_TEST_CASE(profileMc) {
    auto& master = boost::unit_test::framework::master_test_suite();
    auto& ql = boost::unit_test::framework::get<boost::unit_test::test_suite>(master.get("QuantLibTests"));
    auto& eo = boost::unit_test::framework::get<boost::unit_test::test_suite>(ql.get("EuropeanOptionTests"));
    auto& tc = boost::unit_test::framework::get<boost::unit_test::test_case>(eo.get("testMcEngines"));
    for (int i = 0; i < 10; ++i) tc.p_test_func.get()();
}
EOF

COMMON_INC="-I$WORK_DIR/install-orig/include -I$WORK_DIR/QuantLib/test-suite -isystem$BOOST_INC"
"$CXX" -O2 -std=c++17 $COMMON_INC -c "$WORK_DIR/bench/main.cpp" -o "$WORK_DIR/bench/main.o"
"$CXX" -O2 -std=c++17 $COMMON_INC -c "$WORK_DIR/QuantLib/test-suite/utilities.cpp" -o "$WORK_DIR/bench/utilities.o"
"$CXX" -O2 -std=c++17 $COMMON_INC -c "$WORK_DIR/QuantLib/test-suite/fdmlinearop.cpp" -o "$WORK_DIR/bench/fdmlinearop.o"
"$CXX" -O2 -std=c++17 $COMMON_INC -c "$WORK_DIR/QuantLib/test-suite/europeanoption.cpp" -o "$WORK_DIR/bench/europeanoption.o"
"$CXX" -O2 -std=c++17 $COMMON_INC -c "$WORK_DIR/bench/repeat.cpp" -o "$WORK_DIR/bench/repeat.o"
"$CXX" -O2 "$WORK_DIR/bench/"{main,utilities,fdmlinearop,europeanoption,repeat}.o \
    -L"$WORK_DIR/install-orig/lib" -lQuantLib -o "$WORK_DIR/bench/price"

echo "==> 5. Build adversarial bit-exact differential checker"
mkdir -p "$WORK_DIR/opt"
"$CXX" -O2 -std=c++17 -I"$WORK_DIR/install-orig/include" -isystem "$BOOST_INC" \
    "$SCRIPT_DIR/tests/adversarial_check.cpp" \
    -L"$WORK_DIR/install-orig/lib" -lQuantLib -o "$WORK_DIR/opt/adversarial_check"

echo "==> 6. Run bit-exact differential test (orig vs patched)"
LD_LIBRARY_PATH="$WORK_DIR/install-orig/lib" "$WORK_DIR/opt/adversarial_check" "$WORK_DIR/opt/orig.bin"
LD_LIBRARY_PATH="$WORK_DIR/opt" "$WORK_DIR/opt/adversarial_check" "$WORK_DIR/opt/opt.bin"
cmp "$WORK_DIR/opt/orig.bin" "$WORK_DIR/opt/opt.bin"
echo "    adversarial_check: BIT-EXACT MATCH!"

echo "==> 7. Run the two Boost.Test suites on both libraries"
for lib in "$WORK_DIR/install-orig/lib" "$WORK_DIR/opt"; do
    LD_LIBRARY_PATH="$lib" "$WORK_DIR/bench/price" --run_test=QuantLibTests --report_level=short
done

echo "==> Done. Run benchmarks via:"
echo "    python3 $SCRIPT_DIR/measure.py --bin $WORK_DIR/bench/price --orig-lib $WORK_DIR/install-orig/lib --opt-lib $WORK_DIR/opt"
