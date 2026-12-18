#!/usr/bin/env bash
# Regression tests for AArch64 NZCV observations.
set -euo pipefail

root=$(cd "$(dirname "$0")/../../.." && pwd)
if [[ -z ${NOCOMPILER_REL:-} ]]; then
    (cd "$root" && cargo build -q -p nocompiler-rel)
fi
rel=${NOCOMPILER_REL:-$root/target/debug/nocompiler-rel}
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT

assemble() {
    local name=$1
    shift
    printf '%s\n' '.text' '.globl sample' '.type sample,%function' 'sample:' "$@" \
        '.size sample,.-sample' > "$dir/$name.s"
    clang --target=aarch64-none-elf -c "$dir/$name.s" -o "$dir/$name.o"
}

assemble flags_l 'cmp x0, #0' nop ret
assemble flags_r 'cmp x0, #1' nop ret
assemble flags_equiv nop 'cmp x0, #0' ret
assemble preserve_l 'csel x0, x0, x1, eq' nop ret
assemble preserve_r nop 'csel x0, x0, x1, eq' ret
for name in flags_l flags_r flags_equiv preserve_l preserve_r; do
    ld.lld -e sample "$dir/$name.o" -o "$dir/$name.elf"
done

for mode in native kernel; do
    flags=(--full-observations)
    if [[ $mode == kernel ]]; then flags+=(--kernel-only); fi
    rc=0
    "$rel" prove "$dir/flags_l.elf:sample" "$dir/flags_r.elf:sample" "${flags[@]}" \
        > "$dir/flags-different.json" || rc=$?
    test "$rc" = 1
    jq -e '.verdict == "not-proved" and .proof_failure.reason == "lean-error" and
        (.error | contains("evaluated that the proposition") or contains("failed to reduce"))' \
        "$dir/flags-different.json" > /dev/null
    for pair in 'flags_l flags_equiv' 'preserve_l preserve_r'; do
        read -r left right <<< "$pair"
        "$rel" prove "$dir/$left.elf:sample" "$dir/$right.elf:sample" "${flags[@]}" |
            jq -e --arg mode "$mode" '.status == "proved" and .mode == $mode and
                .observations.nzcv == "all"' > /dev/null
    done
done
