#!/usr/bin/env bash
# Replay the extracted function at the original virtual address and call target.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for pair in orig:orig/Sqrt32.s cand:candidates/Sqrt32_subs.s; do
    name=${pair%%:*}
    clang --target=aarch64-none-elf -c "${pair#*:}" -o "$tmp/$name.o"
    ld.lld -shared --build-id=none -m aarch64elf -Ttext=0x10bc38 -e Sqrt32 "$tmp/$name.o" -o "$tmp/$name.elf"
done
"${NOCOMPILER:-nocompiler}" equiv prove "$tmp/orig.elf" "$tmp/cand.elf" \
    --function Sqrt32 --in-place --cert certs/Sqrt32_subs.rel --strategy path "$@"
