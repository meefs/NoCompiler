#!/usr/bin/env bash
# Replay from the repository root. Optionally bind to fresh QuantLib objects.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
nc=${NOCOMPILER:-"$here/../../../target/release/nocompiler"}
out=${1:?usage: run.sh OUT [OBJECT_DIR]}
mkdir -p "$out"
measure() {
    local base=$1 src=$2 cpu iterations report
    for cpu in cortex-a55 cortex-a53 cortex-a78; do
        for iterations in 1 1000; do
            report="$out/$base.$cpu"
            if [[ $iterations == 1000 ]]; then
                [[ $base == sobol.* || $base == apply.* ]] && continue
                report+=.1000
            fi
            llvm-mca -mtriple=aarch64 -mcpu="$cpu" -iterations="$iterations" < "$src" > "$report.txt"
            printf '%s %s %s iterations ' "$base" "$cpu" "$iterations"
            grep 'Total Cycles:' "$report.txt"
        done
    done
}

for name in sobol apply solve twist inverse tri; do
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
        measure "$base" "$src"
    done
    "$nc" equiv prove "$out/$name.clang.elf:kernel" "$out/$name.opt.elf:kernel" \
        --full-observations --keep "$out/$name.proof"
    if [[ $# -eq 2 ]]; then
        python3 "$here/bind.py" "$name" "$out" "$2"
    fi
done

if [[ $# -eq 2 ]]; then
    # Time the entire central computation, including the coefficient loads.
    # llvm-objdump prints unresolved ADRP operands with a symbol annotation.
    for variant in gcc clang opt; do
        obj="$2/inverse-$variant.o"
        if [[ $variant == opt ]]; then obj="$out/inverse-patched.o"; fi
        src="$out/central.$variant.s"
        llvm-objdump -d --no-show-raw-insn --disassemble-symbols=inverse "$obj" |
            sed -nE '/[[:space:]]fmov.*#-?0[.]50000000/,/[[:space:]]fdiv/ {
                s/^[[:space:]]*[[:xdigit:]]+:[[:space:]]*//
                s/ <.*//
                p
            }' > "$src"
        grep -q '^fdiv' "$src"
        measure "central.$variant" "$src"
    done
    python3 -B "$here/whole.py" "$out" "$2"
    proof=$(realpath "$out/QuantLib.lean")
    (cd "$here/../../../lean" && lake env lean "$proof")
fi
