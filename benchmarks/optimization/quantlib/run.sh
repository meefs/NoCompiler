#!/usr/bin/env bash
# Replay from the repository root. Optionally bind to fresh QuantLib objects.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
nc=${NOCOMPILER:-"$here/../../../target/release/nocompiler"}
out=${1:?usage: run.sh OUT [OBJECT_DIR]}
mkdir -p "$out"
for name in sobol apply solve twist; do
    for variant in gcc clang opt; do
        base="$name.$variant"
        src="$here/$base.s"
        obj="$out/$base.o"
        {
            printf '.text\n.global kernel\n.type kernel, %%function\nkernel:\n'
            cat "$src"
            printf '    ret\n.size kernel, .-kernel\n'
        } | clang --target=aarch64-none-elf -x assembler -c - -o "$obj"
        ld.lld -e kernel "$obj" -o "$out/$base.elf"
        for cpu in cortex-a55 cortex-a53 cortex-a78; do
            llvm-mca -mtriple=aarch64 -mcpu="$cpu" -iterations=1 < "$src" \
                > "$out/$base.$cpu.txt"
            printf '%s %s ' "$base" "$cpu"
            grep 'Total Cycles:' "$out/$base.$cpu.txt"
            if [[ $name == solve || $name == twist ]]; then
                llvm-mca -mtriple=aarch64 -mcpu="$cpu" -iterations=1000 < "$src" \
                    > "$out/$base.$cpu.1000.txt"
                printf "%s %s 1000 iterations " "$base" "$cpu"
                grep "Total Cycles:" "$out/$base.$cpu.1000.txt"
            fi
        done
    done
    "$nc" equiv prove "$out/$name.clang.elf:kernel" "$out/$name.opt.elf:kernel" \
        --full-observations --keep "$out/$name.proof"
    if [[ $# -eq 2 ]]; then
        python3 "$here/bind.py" "$name" "$out" "$2"
    fi
done

if [[ $# -eq 2 ]]; then
    python3 -B "$here/whole.py" "$out" "$2"
    proof=$(realpath "$out/QuantLib.lean")
    (cd "$here/../../../lean" && lake env lean "$proof")
fi
