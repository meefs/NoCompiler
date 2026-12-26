#!/usr/bin/env bash
# Build the Sqrt32 test (both versions, the PLT call to MostSignificantBit32 redirected to msb32) and run it
# under qemu-aarch64. usage: harness/run.sh [ALL=1 for all 2^32 inputs]
set -euo pipefail
d=$(cd "$(dirname "$0")/.." && pwd); t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
for v in orig:orig/Sqrt32.s cand:candidates/Sqrt32_subs.s; do
  n=${v%%:*}; f=${v#*:}
  sed -e "s/bl \.LSqrt32_0 + 0x22088.*/bl msb32/" -e "s/\bSqrt32\b/sqrt32_$n/g" -e "s/\.LSqrt32_/.L${n}_/g" "$d/$f" > "$t/$n.s"
done
zig cc -target aarch64-linux-musl -O2 -static -o "$t/t" "$d/harness/sqrt32_test.c" "$t/orig.s" "$t/cand.s"
qemu-aarch64-static "$t/t"
