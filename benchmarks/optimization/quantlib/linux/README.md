# QuantLib 1.45-dev for Linux AArch64

This experimental NoCompiler build uses QuantLib commit
`c7690e5a88017fce0ce806832256fcab92e676c3`, Clang 15.0.7 at `-O3`,
C++17, Boost 1.74 headers and the Debian 12 arm64 sysroot (glibc 2.36,
GCC 12 libstdc++). Use the supplied headers and matching Boost and C++
ABI. Keep the shared library symlinks. The archive contains PIC objects
and still requires the standard runtime libraries. See LICENSE.

## Link an application on AArch64

After extraction, from the directory containing `dist`, use either command.

```sh
c++ -std=c++17 -Idist/include app.cpp -Ldist/lib -lQuantLib -Wl,-rpath,'$ORIGIN/dist/lib' -o app
c++ -std=c++17 -Idist/include app.cpp dist/lib/libQuantLib.a -o app
```

The usual QuantLib API is available. Five methods contain instruction
changes in place. They are SobolRsg::nextInt32Sequence,
MersenneTwisterUniformRng::twist, TripleBandLinearOp::apply,
TripleBandLinearOp::solve_splitting and TridiagonalOperator::solveFor.
The sixth edit is in an added C entry point for the inline inverse normal
CDF. Include `<nc_inverse.h>` and call `nc_quantlib_inverse(p)` for
`0 < p < 1`. Existing inline calls in clients and library code are unchanged.

## Proof scope and verification

`proofs/manifest.json` records SHA-256 digests of the original and
modified files, symbol locations, edits and the generated Lean file.
`proofs/QuantLib.lean` checks the six entire symbol pairs separately
for the shared ELF and archive members using NoCompiler's AArch64 model.
It assumes identical deterministic external calls, normal returns,
common relocation fixups and ordinary control flow. It excludes faults,
exception unwinding, termination, linker correctness, external callees,
and pricing accuracy. A later static link may relax instructions. Its
final executable is outside this proof. ELF extraction, LLVM tools and
Lean native evaluation are trusted. The hashes require a trusted source
for the package checksum.

From the matching NoCompiler checkout with the Lean dependencies built,
Clang/LLVM 15 and pyelftools 0.32, replay against the extracted package.

```sh
dist=$(realpath dist)
python3 benchmarks/optimization/quantlib/package.py "$dist" --verify
(cd lean && lake env lean "$dist/proofs/QuantLib.lean")
```

## Rebuild from NoCompiler

Use a clean checkout of the pinned QuantLib revision and an empty output
directory. The build uses CMake (tested with 4.5.1), Ninja, clang++,
LLD, llvm-ar, llvm-objcopy, Python 3.9+, Bash, GNU tar and qemu-aarch64-static.
Use a Debian arm64 sysroot containing libc6, libc6-dev, linux-libc-dev,
libgcc-s1, libgcc-12-dev, libstdc++6, libstdc++-12-dev and libboost1.74-dev.
Ensure the sysroot's usr/lib/aarch64-linux-gnu/libm.so resolves to its
own lib/libm.so.6 under the multiarch directory. With unpacked .deb files
this may require a relative symlink to ../../../lib/aarch64-linux-gnu/libm.so.6.

```sh
(cd lean && lake build NoCompiler.ISA.AArch64.Model.Machine)
bash benchmarks/optimization/quantlib/linux/build.sh "$QUANTLIB" "$SYSROOT" "$OUT"
```

The build stages the unmodified library pair in `original/`, checks
both patched files against those originals, replays Lean and runs ten
selected cases on each of the four binaries under QEMU. These include
QuantLib's Heston American test and a bitwise check of the added wrapper.
Only after these checks does it produce `quantlib-linux-aarch64.tar.gz`
and its checksum. Review `lean.log` and `tests.log` in the output directory.
QEMU is used for correctness checks. No hardware speedup is claimed.
