#!/usr/bin/env bash
set -euo pipefail

tool=${NOCOMPILER:-nocompiler}
clang=${CLANG:-clang}
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT

assemble() {
    local arch=$1 file=$2
    shift 2
    "$clang" --target="$arch" "$@" -c -x assembler "$file.s" -o "$file.o"
}

asm_source() {
    local arch=$1 body=$2
    printf '.text\n.globl sample\n.type sample, %%function\n'
    if [[ $arch == thumb* ]]; then
        printf '.thumb\n.thumb_func\n'
    fi
    printf 'sample:\n%s\n.size sample, .-sample\n' "$body"
}

case_files() {
    local prefix=$1 arch=$2 left=$3 right=$4
    shift 4
    local file body
    for file in left right; do
        body=$left
        [[ $file == left ]] || body=$right
        asm_source "$arch" "$body" > "$out/$prefix-$file.s"
        assemble "$arch" "$out/$prefix-$file" "$@"
    done
    "$tool" equiv object inspect "$out/$prefix-left.o:sample"
    printf '%s\n' "$right" > "$out/$prefix-snippet.s"
    "$tool" equiv prove "$out/$prefix-left.o:sample" "$out/$prefix-snippet.s" --in-place \
        --patched "$out/$prefix-proved.o"
    "$tool" equiv prove "$out/$prefix-left.o:sample" "$out/$prefix-proved.o:sample" --in-place |
        tee "$out/$prefix-region.json"
    rg -q '"status":"region-proved"' "$out/$prefix-region.json"
    rg -q '"optimization_verified":false' "$out/$prefix-region.json"
    llvm-ar rcsD "$out/$prefix.a" "$out/$prefix-left.o"
    "$tool" equiv prove "$out/$prefix.a:$prefix-left.o:sample" "$out/$prefix-right.o:sample" \
        --in-place --patched "$out/$prefix-proved.a"
    "$tool" equiv prove "$out/$prefix.a:sample" "$out/$prefix-proved.a:sample" --in-place
    "$tool" equiv object patch "$out/$prefix.a:sample" "$out/$prefix-right.o:sample" \
        --patched "$out/$prefix-tool-patched.a"
    cmp "$out/$prefix-proved.a" "$out/$prefix-tool-patched.a"
}

case_files rv64 riscv64-unknown-elf 'addi zero, zero, 1' 'addi zero, zero, 0' -march=rv64g -mno-relax
case_files rvc riscv64-unknown-elf '.half 0x0005' 'c.nop' -march=rv64gc -mno-relax
case_files a64 aarch64-none-elf 'orr xzr, x3, x4' 'orr xzr, x0, x2'
case_files thumb thumbv7em-none-eabi $'ldr r0, [r7, #8]!\nldr r1, [r7, #4]' $'ldrd r0, r1, [r7, #8]!\nnop' -mcpu=cortex-m7
case_files thumb-alt thumbv7em-none-eabi $'ldr r2, [r4, #-12]!\nldr r3, [r4, #4]' $'ldrd r2, r3, [r4, #-12]!\nnop' -mcpu=cortex-m7

reject() {
    local reason=$1
    shift
    if "$@" > "$out/reject.log" 2>&1; then
        echo "unexpected success: $*" >&2
        return 1
    fi
    if ! rg -q "$reason" "$out/reject.log"; then
        cat "$out/reject.log" >&2
        return 1
    fi
}

# Cutting the final halfword of addi a0,a0,0 would change its source to sp.
asm_source riscv64-unknown-elf '.word 0x00050513' > "$out/split.s"
assemble riscv64-unknown-elf "$out/split" -march=rv64gc -mno-relax
printf '.half 0x0001\n' > "$out/nop.s"
llvm-ar rcsD "$out/split.a" "$out/split.o"
for file in split.o split.a; do
    for offset in 0 2; do
        reject 'instruction boundary' "$tool" equiv prove "$out/$file:sample" "$out/nop.s" \
            --in-place --object-offset "$offset" --object-size 2 --patched "$out/bad-$file"
        reject 'instruction boundary' "$tool" equiv object patch "$out/$file:sample" "$out/nop.s" \
            --offset "$offset" --size 2 --patched "$out/bad-$file"
        test ! -e "$out/bad-$file"
    done
done
asm_source thumbv7em-none-eabi 'ldr.w r10, [r6, #8]' > "$out/thumb-split.s"
assemble thumbv7em-none-eabi "$out/thumb-split" -mcpu=cortex-m7
for offset in 0 2; do
    reject 'instruction boundary' "$tool" equiv prove "$out/thumb-split.o:sample" "$out/thumb-split.o:sample" \
        --in-place --object-offset "$offset" --object-size 2
done
asm_source thumbv7em-none-eabi $'it eq\nmoveq r0, r1' > "$out/it-split.s"
assemble thumbv7em-none-eabi "$out/it-split" -mcpu=cortex-m7
reject 'IT block' "$tool" equiv prove "$out/it-split.o:sample" "$out/it-split.o:sample" \
    --in-place --object-offset 2 --object-size 2
for body in $'c.j 1f\nc.nop\n1: c.nop' $'c.nop\n1: c.nop\nc.j 1b'; do
    asm_source riscv64-unknown-elf "$body" > "$out/side.s"
    assemble riscv64-unknown-elf "$out/side" -march=rv64gc -mno-relax
    offset=0
    if [[ $body == c.j* ]]; then offset=2; fi
    reject 'enters the region interior' "$tool" equiv prove "$out/side.o:sample" "$out/side.o:sample" \
        --in-place --object-offset "$offset" --object-size 4
done

for name in rv64 a64 thumb; do
    case "$name" in
        rv64) arch=riscv64-unknown-elf; command='call external'; flags=(-march=rv64g -mno-relax);;
        a64) arch=aarch64-none-elf; command='bl external'; flags=();;
        thumb) arch=thumbv7em-none-eabi; command='bl external'; flags=(-mcpu=cortex-m7);;
    esac
    asm_source "$arch" "$command" > "$out/$name-call.s"
    assemble "$arch" "$out/$name-call" "${flags[@]}"
    reject 'overlaps relocation' "$tool" equiv prove "$out/$name-call.o:sample" \
        "$out/$name-call.o:sample" --in-place
    reject 'overlaps relocation' "$tool" equiv object patch "$out/$name-call.o:sample" \
        "$out/$name-right.o:sample" --patched "$out/$name-call-patched.o"
    asm_source "$arch" '.word external' > "$out/$name-data.s"
    assemble "$arch" "$out/$name-data" "${flags[@]}"
    reject 'overlaps relocation' "$tool" equiv object patch "$out/$name-data.o:sample" \
        "$out/$name-right.o:sample" --patched "$out/$name-data-patched.o"
    case "$name" in
        rv64) body='addi zero, zero, 1'; patch_size=4;;
        a64) body='orr xzr, x0, x1'; patch_size=4;;
        thumb) body=$'ldr r0, [r7, #8]!\nldr r1, [r7, #4]'; patch_size=6;;
    esac
    asm_source "$arch" "$(printf '%s\n%s\n.word external' "$body" "$command")" \
        > "$out/$name-near-relocations.s"
    assemble "$arch" "$out/$name-near-relocations" "${flags[@]}"
    # The unresolved external call could be linked to an alternate entry.
    reject 'unresolved relocation outside' "$tool" equiv prove "$out/$name-near-relocations.o:sample" "$out/$name-right.o:sample" \
        --in-place --object-size "$patch_size" --patched "$out/$name-near-relocations-patched.o"
done
assemble riscv64-unknown-elf "$out/rv64-call" -march=rv64g -mrelax
reject 'ALIGN/RELAX' "$tool" equiv object patch "$out/rv64-call.o:sample" \
    "$out/rv64-right.o:sample" --patched "$out/rv64-call-relax-patched.o"

for name in rv64 a64 thumb; do
    case "$name" in
        rv64)
            arch=riscv64-unknown-elf; branch='.word 0x0040006f'; flags=(-march=rv64g -mno-relax)
            head='addi zero, zero, 1'; patch_size=4;;
        a64)
            arch=aarch64-none-elf; branch='b 1f'; flags=()
            head='orr xzr, x0, x1'; patch_size=4;;
        thumb)
            arch=thumbv7em-none-eabi; branch='b 1f'; flags=(-mcpu=cortex-m7)
            head=$'ldr r0, [r7, #8]!\nldr r1, [r7, #4]'; patch_size=6;;
    esac
    asm_source "$arch" "$(printf '%s\n%s\n1: nop' "$head" "$branch")" > "$out/$name-branch.s"
    assemble "$arch" "$out/$name-branch" "${flags[@]}"
    "$tool" equiv prove "$out/$name-branch.o:sample" "$out/$name-branch.o:sample" --in-place
    "$tool" equiv prove "$out/$name-branch.o:sample" "$out/$name-right.o:sample" \
        --in-place --object-size "$patch_size" --patched "$out/$name-branch-patched.o"
done
printf '.text\n.globl sample\n.type sample, %%function\nsample:\nadr x0, 1f\n1:\n.size sample, .-sample\n' > "$out/a64-dependent.s"
assemble aarch64-none-elf "$out/a64-dependent"
reject 'native_decide' "$tool" equiv prove \
    "$out/a64-dependent.o:sample" "$out/a64-right.o:sample" --in-place --patched "$out/a64-dependent-patched.o"

# Replay a normal path-checker certificate at canonical object-relative addresses.
printf 'outs a0 a1\n' > "$out/rv64-region.rel"
head=$'addi a0, a0, 1\n.word 0x00000463'
tail='addi a1, a1, 2'
asm_source riscv64-unknown-elf "$(printf '%s\naddi a0, a0, 5\n%s' "$head" "$tail")" > "$out/rv64-cert-left.s"
asm_source riscv64-unknown-elf "$(printf '%s\naddi a0, a0, 6\n%s' "$head" "$tail")" > "$out/rv64-cert-right.s"
asm_source riscv64-unknown-elf "$(printf '%s\naddi a0, a0, 6\naddi a1, a1, 3' "$head")" > "$out/rv64-cert-bad.s"
assemble riscv64-unknown-elf "$out/rv64-cert-left" -march=rv64g -mno-relax
assemble riscv64-unknown-elf "$out/rv64-cert-right" -march=rv64g -mno-relax
llvm-ar rcsD "$out/rv64-cert.a" "$out/rv64-cert-left.o"
"$tool" equiv prove "$out/rv64-cert-left.o:sample" "$out/rv64-cert-right.o:sample" \
    --in-place --cert "$out/rv64-region.rel" --patched "$out/rv64-cert-patched.o"
"$tool" equiv prove "$out/rv64-cert.a:sample" "$out/rv64-cert-right.o:sample" \
    --in-place --cert "$out/rv64-region.rel" --patched "$out/rv64-cert-patched.a"
reject 'certificateOK|native_decide' "$tool" equiv prove "$out/rv64-cert-left.o:sample" "$out/rv64-cert-bad.s:sample" \
    --in-place --cert "$out/rv64-region.rel" --patched "$out/rv64-cert-bad.o"
test ! -e "$out/rv64-cert-bad.o"

# The default certificate checks a reordered straight-line region.
asm_source riscv64-unknown-elf $'addi a0, a0, 1\naddi a1, a1, 2' > "$out/rv64-schedule-left.s"
printf 'addi a1, a1, 2\naddi a0, a0, 1\n' > "$out/rv64-schedule-right.s"
assemble riscv64-unknown-elf "$out/rv64-schedule-left" -march=rv64g -mno-relax
"$tool" equiv prove "$out/rv64-schedule-left.o:sample" "$out/rv64-schedule-right.s" \
    --in-place --patched "$out/rv64-schedule-patched.o"

# The same canonical path checker route binds AArch64 objects and archives.
printf 'outs x0 x1\n' > "$out/a64-region.rel"
head=$'add x0, x0, #1\nb 1f'
tail='1: add x1, x1, #2'
asm_source aarch64-none-elf "$(printf '%s\nadd x0, x0, #5\n%s' "$head" "$tail")" > "$out/a64-cert-left.s"
asm_source aarch64-none-elf "$(printf '%s\nadd x0, x0, #6\n%s' "$head" "$tail")" > "$out/a64-cert-right.s"
assemble aarch64-none-elf "$out/a64-cert-left"
assemble aarch64-none-elf "$out/a64-cert-right"
llvm-ar rcsD "$out/a64-cert.a" "$out/a64-cert-left.o"
"$tool" equiv prove "$out/a64-cert-left.o:sample" "$out/a64-cert-right.o:sample" \
    --in-place --cert "$out/a64-region.rel" --patched "$out/a64-cert-patched.o"
"$tool" equiv prove "$out/a64-cert.a:sample" "$out/a64-cert-right.o:sample" \
    --in-place --cert "$out/a64-region.rel" --patched "$out/a64-cert-patched.a"

printf 'outs r0 r1\n' > "$out/thumb-region.rel"
left_body=$'b 1f\nmovs r0, #5\n1: movs r1, #2'
right_body=$'b 1f\nmovs r0, #6\n1: movs r1, #2'
asm_source thumbv7em-none-eabi "$left_body" > "$out/thumb-cert-left.s"
asm_source thumbv7em-none-eabi "$right_body" > "$out/thumb-cert-right.s"
assemble thumbv7em-none-eabi "$out/thumb-cert-left" -mcpu=cortex-m7
assemble thumbv7em-none-eabi "$out/thumb-cert-right" -mcpu=cortex-m7
llvm-ar rcsD "$out/thumb-cert.a" "$out/thumb-cert-left.o"
"$tool" equiv prove "$out/thumb-cert-left.o:sample" "$out/thumb-cert-right.o:sample" \
    --in-place --cert "$out/thumb-region.rel" --patched "$out/thumb-cert-patched.o"
"$tool" equiv prove "$out/thumb-cert.a:sample" "$out/thumb-cert-right.o:sample" \
    --in-place --cert "$out/thumb-region.rel" --patched "$out/thumb-cert-patched.a"
"$tool" equiv prove "$out/thumb-cert-left.o:sample" "$out/thumb-cert-right.o:sample" \
    --in-place --patched "$out/thumb-default-patched.o"
cmp "$out/thumb-default-patched.o" "$out/thumb-cert-patched.o"
asm_source thumbv7em-none-eabi $'b 1f\nmovs r0, #6\n1: movs r1, #3' > "$out/thumb-cert-bad.s"
reject 'native_decide' "$tool" equiv prove "$out/thumb-cert-left.o:sample" "$out/thumb-cert-bad.s:sample" \
    --in-place --cert "$out/thumb-region.rel" --patched "$out/thumb-cert-bad.o"
test ! -e "$out/thumb-cert-bad.o"

# A complete RV64 leaf with an absolute caller return address.
asm_source riscv64-unknown-elf $'addi a0, a0, 1\naddi a1, a1, 2\n.word 0x00060463\naddi a3, a3, 3\nret' > "$out/rv64-leaf-left.s"
asm_source riscv64-unknown-elf $'addi a1, a1, 2\naddi a0, a0, 1\n.word 0x00060463\naddi a3, a3, 3\nret' > "$out/rv64-leaf-right.s"
assemble riscv64-unknown-elf "$out/rv64-leaf-left" -march=rv64g -mno-relax
assemble riscv64-unknown-elf "$out/rv64-leaf-right" -march=rv64g -mno-relax
llvm-ar rcsD "$out/rv64-leaf.a" "$out/rv64-leaf-left.o"
"$tool" equiv prove "$out/rv64-leaf-left.o:sample" "$out/rv64-leaf-right.o:sample" \
    --in-place --patched "$out/rv64-leaf-patched.o" | tee "$out/rv64-leaf.json"
rg -q '"covers_whole_function":true' "$out/rv64-leaf.json"
"$tool" equiv prove "$out/rv64-leaf.a:sample" "$out/rv64-leaf-right.o:sample" \
    --in-place --patched "$out/rv64-leaf-patched.a"
llvm-ar p "$out/rv64-leaf-patched.a" rv64-leaf-left.o > "$out/rv64-leaf-member.o"
cmp "$out/rv64-leaf-member.o" "$out/rv64-leaf-patched.o"

# A direct exit besides ret is not eligible for the whole-leaf transport.
asm_source riscv64-unknown-elf $'addi a1, a1, 1\n.word 0x0100006f\nret' > "$out/rv64-escape-left.s"
asm_source riscv64-unknown-elf $'addi a1, a1, 2\n.word 0x0100006f\nret' > "$out/rv64-escape-right.s"
assemble riscv64-unknown-elf "$out/rv64-escape-left" -march=rv64g -mno-relax
printf 'outs a0\nexit 0x14\n' > "$out/rv64-escape.rel"
reject 'wordsL|native_decide' "$tool" equiv prove "$out/rv64-escape-left.o:sample" "$out/rv64-escape-right.s:sample" \
    --in-place --cert "$out/rv64-escape.rel" --patched "$out/rv64-escape-patched.o"
test ! -e "$out/rv64-escape-patched.o"

asm_source aarch64-none-elf $'add x0, x0, #1\nadd x1, x1, #2\ncbz x2, 1f\nadd x3, x3, #3\n1: ret' > "$out/a64-leaf-left.s"
asm_source aarch64-none-elf $'add x1, x1, #2\nadd x0, x0, #1\ncbz x2, 1f\nadd x3, x3, #3\n1: ret' > "$out/a64-leaf-right.s"
assemble aarch64-none-elf "$out/a64-leaf-left"
assemble aarch64-none-elf "$out/a64-leaf-right"
llvm-ar rcsD "$out/a64-leaf.a" "$out/a64-leaf-left.o"
"$tool" equiv prove "$out/a64-leaf-left.o:sample" "$out/a64-leaf-right.o:sample" \
    --in-place --patched "$out/a64-leaf-patched.o" | tee "$out/a64-leaf.json"
rg -q '"covers_whole_function":true' "$out/a64-leaf.json"
"$tool" equiv prove "$out/a64-leaf.a:sample" "$out/a64-leaf-right.o:sample" \
    --in-place --patched "$out/a64-leaf-patched.a"
llvm-ar p "$out/a64-leaf-patched.a" a64-leaf-left.o > "$out/a64-leaf-member.o"
cmp "$out/a64-leaf-member.o" "$out/a64-leaf-patched.o"

asm_source thumbv7em-none-eabi $'movs r0, #1\nmovs r1, #2\nb 1f\nmovs r3, #3\n1: bx lr' > "$out/thumb-leaf-left.s"
asm_source thumbv7em-none-eabi $'movs r1, #2\nmovs r0, #1\nb 1f\nmovs r3, #3\n1: bx lr' > "$out/thumb-leaf-right.s"
assemble thumbv7em-none-eabi "$out/thumb-leaf-left" -mcpu=cortex-m7
assemble thumbv7em-none-eabi "$out/thumb-leaf-right" -mcpu=cortex-m7
llvm-ar rcsD "$out/thumb-leaf.a" "$out/thumb-leaf-left.o"
"$tool" equiv prove "$out/thumb-leaf-left.o:sample" "$out/thumb-leaf-right.o:sample" \
    --in-place --patched "$out/thumb-leaf-patched.o" | tee "$out/thumb-leaf.json"
rg -q '"covers_whole_function":true' "$out/thumb-leaf.json"
"$tool" equiv prove "$out/thumb-leaf.a:sample" "$out/thumb-leaf-right.o:sample" \
    --in-place --patched "$out/thumb-leaf-patched.a"
llvm-ar p "$out/thumb-leaf-patched.a" thumb-leaf-left.o > "$out/thumb-leaf-member.o"
cmp "$out/thumb-leaf-member.o" "$out/thumb-leaf-patched.o"

# The mixed-width symbolic block route permits different instruction counts.
asm_source riscv64-unknown-elf $'c.addi a0, 1\nc.nop' > "$out/rvc-block-left.s"
asm_source riscv64-unknown-elf $'.option push\n.option norvc\naddi a0, a0, 1\n.option pop' > "$out/rvc-block-right.s"
assemble riscv64-unknown-elf "$out/rvc-block-left" -march=rv64gc -mno-relax
assemble riscv64-unknown-elf "$out/rvc-block-right" -march=rv64gc -mno-relax
llvm-ar rcsD "$out/rvc-block.a" "$out/rvc-block-left.o"
"$tool" equiv prove "$out/rvc-block-left.o:sample" "$out/rvc-block-right.o:sample" \
    --in-place --patched "$out/rvc-block-patched.o"
"$tool" equiv prove "$out/rvc-block.a:sample" "$out/rvc-block-right.o:sample" \
    --in-place --patched "$out/rvc-block-patched.a"
llvm-ar p "$out/rvc-block-patched.a" rvc-block-left.o > "$out/rvc-block-member.o"
cmp "$out/rvc-block-member.o" "$out/rvc-block-patched.o"

asm_source riscv64-unknown-elf $'.option push\n.option norvc\naddi a0, a0, 2\n.option pop' > "$out/rvc-block-bad.s"
reject 'effects|native_decide' "$tool" equiv prove "$out/rvc-block-left.o:sample" "$out/rvc-block-bad.s:sample" \
    --in-place --patched "$out/rvc-block-bad.o"
test ! -e "$out/rvc-block-bad.o"

asm_source riscv64-unknown-elf $'c.addi a0, 1\nc.nop\nc.jr ra' > "$out/rvc-leaf-left.s"
asm_source riscv64-unknown-elf $'.option push\n.option norvc\naddi a0, a0, 1\n.option pop\nc.jr ra' > "$out/rvc-leaf-right.s"
assemble riscv64-unknown-elf "$out/rvc-leaf-left" -march=rv64gc -mno-relax
assemble riscv64-unknown-elf "$out/rvc-leaf-right" -march=rv64gc -mno-relax
llvm-ar rcsD "$out/rvc-leaf.a" "$out/rvc-leaf-left.o"
"$tool" equiv prove "$out/rvc-leaf-left.o:sample" "$out/rvc-leaf-right.o:sample" \
    --in-place --patched "$out/rvc-leaf-patched.o" | tee "$out/rvc-leaf.json"
rg -q '"covers_whole_function":true' "$out/rvc-leaf.json"
"$tool" equiv prove "$out/rvc-leaf.a:sample" "$out/rvc-leaf-right.o:sample" \
    --in-place --patched "$out/rvc-leaf-patched.a"
llvm-ar p "$out/rvc-leaf-patched.a" rvc-leaf-left.o > "$out/rvc-leaf-member.o"
cmp "$out/rvc-leaf-member.o" "$out/rvc-leaf-patched.o"

asm_source riscv64-unknown-elf $'c.addi ra, 2\nc.nop\nc.jr ra' > "$out/rvc-link-left.s"
asm_source riscv64-unknown-elf $'.option push\n.option norvc\naddi ra, ra, 2\n.option pop\nc.jr ra' > "$out/rvc-link-right.s"
assemble riscv64-unknown-elf "$out/rvc-link-left" -march=rv64gc -mno-relax
reject 'keepL|native_decide' "$tool" equiv prove "$out/rvc-link-left.o:sample" "$out/rvc-link-right.s:sample" \
    --in-place --patched "$out/rvc-link-patched.o"
test ! -e "$out/rvc-link-patched.o"

# Encoded c.j +4 skips a compressed instruction. The comparison follows its target.
asm_source riscv64-unknown-elf $'.half 0xa011\nc.addi a0, 5\nc.addi a1, 1\nc.jr ra' > "$out/rvc-jump-left.s"
asm_source riscv64-unknown-elf $'c.nop\nc.nop\nc.addi a1, 1\nc.jr ra' > "$out/rvc-jump-right.s"
assemble riscv64-unknown-elf "$out/rvc-jump-left" -march=rv64gc -mno-relax
"$tool" equiv prove "$out/rvc-jump-left.o:sample" "$out/rvc-jump-right.s:sample" \
    --in-place --patched "$out/rvc-jump-patched.o"

# Both taken and fallthrough paths keep their meaning after static relocation.
asm_source riscv64-unknown-elf $'addi a0, a0, 1\naddi a1, a1, 2\n.reloc ., R_RISCV_BRANCH, target\n.word 0x00060063\naddi a3, a3, 1\ntarget: ret' > "$out/rv64-local-left.s"
printf '%s\n' $'addi a1, a1, 2\naddi a0, a0, 1\n.word 0x00060063\naddi a3, a3, 1\nret' > "$out/rv64-local-right.s"
assemble riscv64-unknown-elf "$out/rv64-local-left" -march=rv64g -mno-relax
"$tool" equiv prove "$out/rv64-local-left.o:sample" "$out/rv64-local-right.s" \
    --in-place --patched "$out/rv64-local-patched.o" | tee "$out/rv64-local.json"
rg -q '"resolved_local_relocations":1' "$out/rv64-local.json"
"$tool" equiv prove "$out/rv64-local-left.o:sample" "$out/rv64-local-patched.o:sample" --in-place
llvm-ar rcsD "$out/rv64-local.a" "$out/rv64-local-left.o"
"$tool" equiv prove "$out/rv64-local.a:sample" "$out/rv64-local-right.s" \
    --in-place --patched "$out/rv64-local-patched.a"
llvm-ar p "$out/rv64-local-patched.a" rv64-local-left.o > "$out/rv64-local-member.o"
cmp "$out/rv64-local-member.o" "$out/rv64-local-patched.o"
sed 's/00060063/00060463/' "$out/rv64-local-right.s" > "$out/rv64-local-bad.s"
reject 'changes a local branch relocation field' "$tool" equiv prove "$out/rv64-local-left.o:sample" \
    "$out/rv64-local-bad.s" --in-place --patched "$out/rv64-local-bad.o"
test ! -e "$out/rv64-local-bad.o"
reject 'instruction boundary' "$tool" equiv prove "$out/rv64-local-left.o:sample" \
    "$out/rv64-local-left.o:sample" --in-place --object-offset 6 --object-size 4

asm_source riscv64-unknown-elf $'addi a0, a0, 1\naddi a1, a1, 2\njump_site:\n.reloc ., R_RISCV_JAL, jump_site + 4\n.word 0x0000006f\nret' > "$out/rv64-local-jal.s"
printf '%s\n' $'addi a1, a1, 2\naddi a0, a0, 1\n.word 0x0000006f\nret' > "$out/rv64-local-jal-right.s"
assemble riscv64-unknown-elf "$out/rv64-local-jal" -march=rv64g -mno-relax
"$tool" equiv prove "$out/rv64-local-jal.o:sample" "$out/rv64-local-jal-right.s" \
    --in-place --patched "$out/rv64-local-jal-patched.o" | tee "$out/rv64-local-jal.json"
rg -q '"resolved_local_relocations":1' "$out/rv64-local-jal.json"

asm_source aarch64-none-elf $'add x0, x0, #1\nadd x1, x1, #2\n.reloc ., R_AARCH64_CONDBR19, cond_end\n.inst 0xb4000002\nadd x3, x3, #3\ncond_end: ret' > "$out/a64-local-cond.s"
printf '%s\n' $'add x1, x1, #2\nadd x0, x0, #1\n.inst 0xb4000002\nadd x3, x3, #3\nret' > "$out/a64-local-cond-right.s"
assemble aarch64-none-elf "$out/a64-local-cond"
"$tool" equiv prove "$out/a64-local-cond.o:sample" "$out/a64-local-cond-right.s" \
    --in-place --patched "$out/a64-local-cond-patched.o" | tee "$out/a64-local-cond.json"
rg -q '"resolved_local_relocations":1' "$out/a64-local-cond.json"

asm_source aarch64-none-elf $'add x0, x0, #1\nadd x1, x1, #2\n.reloc ., R_AARCH64_JUMP26, target\n.inst 0x14000000\ntarget: ret' > "$out/a64-local-jump.s"
printf '%s\n' $'add x1, x1, #2\nadd x0, x0, #1\n.inst 0x14000000\nret' > "$out/a64-local-jump-right.s"
assemble aarch64-none-elf "$out/a64-local-jump"
llvm-ar rcsD "$out/a64-local.a" "$out/a64-local-jump.o"
"$tool" equiv prove "$out/a64-local.a:sample" "$out/a64-local-jump-right.s" \
    --in-place --patched "$out/a64-local-patched.a" | tee "$out/a64-local-jump.json"
rg -q '"resolved_local_relocations":1' "$out/a64-local-jump.json"
"$tool" equiv prove "$out/a64-local.a:sample" "$out/a64-local-patched.a:sample" --in-place

# ELF32 REL stores its signed addend in the two halfwords of B.W.
asm_source thumbv7em-none-eabi $'movs r1, #2\n.reloc ., R_ARM_THM_JUMP24, target\n.inst.w 0xf7ffbffe\nmovs r0, #3\ntarget: bx lr' > "$out/thumb-local-jump.s"
printf '%s\n' $'movs r1, #2\n.inst.w 0xf7ffbffe\nnop\nbx lr' > "$out/thumb-local-jump-right.s"
assemble thumbv7em-none-eabi "$out/thumb-local-jump" -mcpu=cortex-m7
llvm-ar rcsD "$out/thumb-local.a" "$out/thumb-local-jump.o"
"$tool" equiv prove "$out/thumb-local.a:sample" "$out/thumb-local-jump-right.s" \
    --in-place --patched "$out/thumb-local-patched.a" | tee "$out/thumb-local-jump.json"
rg -q '"resolved_local_relocations":1' "$out/thumb-local-jump.json"
"$tool" equiv prove "$out/thumb-local.a:sample" "$out/thumb-local-patched.a:sample" --in-place

# An ordinary JAL can start at a halfword boundary in a mixed-width function.
asm_source riscv64-unknown-elf $'c.addi a1, 1\n.reloc ., R_RISCV_JAL, target\n.word 0x0000006f\nc.addi a0, 5\ntarget: c.jr ra' > "$out/rvc-local-jump.s"
printf '%s\n' $'c.addi a1, 1\n.word 0x0000006f\nc.nop\nc.jr ra' > "$out/rvc-local-jump-right.s"
assemble riscv64-unknown-elf "$out/rvc-local-jump" -march=rv64gc -mno-relax
"$tool" equiv prove "$out/rvc-local-jump.o:sample" "$out/rvc-local-jump-right.s" \
    --in-place --patched "$out/rvc-local-jump-patched.o" | tee "$out/rvc-local-jump.json"
rg -q '"resolved_local_relocations":1' "$out/rvc-local-jump.json"

asm_source riscv64-unknown-elf $'c.addi a1, 1\n.reloc ., R_RISCV_RVC_JUMP, target\n.half 0xa001\nc.addi a0, 5\ntarget: c.jr ra' > "$out/rvc-local-cj.s"
printf '%s\n' $'c.addi a1, 1\n.half 0xa001\nc.nop\nc.jr ra' > "$out/rvc-local-cj-right.s"
assemble riscv64-unknown-elf "$out/rvc-local-cj" -march=rv64gc -mno-relax
llvm-ar rcsD "$out/rvc-local-cj.a" "$out/rvc-local-cj.o"
"$tool" equiv prove "$out/rvc-local-cj.a:sample" "$out/rvc-local-cj-right.s" \
    --in-place --patched "$out/rvc-local-cj-patched.a" | tee "$out/rvc-local-cj.json"
rg -q '"resolved_local_relocations":1' "$out/rvc-local-cj.json"

# The symbol address is supplied by the linker, and the proof runs through BL
# to callee entry with the relocated PC and the correct X30 on both sides.
asm_source aarch64-none-elf $'add x0, x0, #1\nadd x1, x1, #2\nbl external' > "$out/a64-terminal-call.s"
printf '%s\n' $'add x1, x1, #2\nadd x0, x0, #1\n.inst 0x94000000' > "$out/a64-terminal-call-right.s"
assemble aarch64-none-elf "$out/a64-terminal-call"
llvm-ar rcsD "$out/a64-terminal-call.a" "$out/a64-terminal-call.o"
"$tool" equiv prove "$out/a64-terminal-call.a:sample" "$out/a64-terminal-call-right.s" \
    --in-place --patched "$out/a64-terminal-call-patched.a" | tee "$out/a64-terminal-call.json"
rg -q '"terminal_call_relocation":true' "$out/a64-terminal-call.json"
"$tool" equiv prove "$out/a64-terminal-call.a:sample" "$out/a64-terminal-call-patched.a:sample" --in-place
rg -q 'l.vregs = r.vregs ∧ l.fpsr = r.fpsr' "$out/a64-terminal-call.json"
# The supported prefix must preserve SIMD state at entry to the callee.
asm_source aarch64-none-elf $'fmov d0, #1.0\nbl external' > "$out/simd-call.s"
printf 'fmov d0, #2.0\n.inst 0x94000000\n' > "$out/simd-call-right.s"
assemble aarch64-none-elf "$out/simd-call"
reject 'native_decide' "$tool" equiv prove "$out/simd-call.o:sample" "$out/simd-call-right.s" \
    --in-place --patched "$out/simd-call-bad.o"
test ! -e "$out/simd-call-bad.o"
# A callee may read x1 even when the enclosing function returns only x0.
asm_source aarch64-none-elf $'mov x1, #1\nbl external' > "$out/a64-call-input.s"
printf 'mov x1, #2\n.inst 0x94000000\n' > "$out/a64-call-input-right.s"
printf 'outs x0\n' > "$out/a64-call-input.rel"
assemble aarch64-none-elf "$out/a64-call-input"
reject 'external call observations require all general registers' "$tool" equiv prove \
    "$out/a64-call-input.o:sample" "$out/a64-call-input-right.s" --in-place \
    --cert "$out/a64-call-input.rel" --patched "$out/a64-call-input-patched.o"
test ! -e "$out/a64-call-input-patched.o"

sed 's/94000000/94000001/' "$out/a64-terminal-call-right.s" > "$out/a64-terminal-call-bad.s"
reject 'changes the terminal call relocation field' "$tool" equiv prove "$out/a64-terminal-call.o:sample" \
    "$out/a64-terminal-call-bad.s" --in-place --patched "$out/a64-terminal-call-bad.o"
test ! -e "$out/a64-terminal-call-bad.o"

# Keep the effective addresses and flags while moving an independent load.
asm_source thumbv7em-none-eabi $'ldr.w r2, [r11, #4]\nadds r5, #4\nldrsb.w lr, [r6, #3]' \
    > "$out/thumb-schedule.s"
printf '%s\n' $'adds r5, #4\nldrsb.w lr, [r6, #3]\nldr.w r2, [r11, #4]' > "$out/thumb-schedule-right.s"
assemble thumbv7em-none-eabi "$out/thumb-schedule" -mcpu=cortex-m7
"$tool" equiv prove "$out/thumb-schedule.o:sample" "$out/thumb-schedule-right.s" \
    --in-place --patched "$out/thumb-schedule-patched.o"

# A wide add can be followed by a register shift and by an independent load.
asm_source thumbv7em-none-eabi $'add.w r7, r10, r9, lsl #1\nldrh r2, [r6, #2]\nlsls r7, r1' \
    > "$out/thumb-shift-schedule.s"
printf '%s\n' $'add.w r7, r10, r9, lsl #1\nlsls r7, r1\nldrh r2, [r6, #2]' \
    > "$out/thumb-shift-schedule-right.s"
assemble thumbv7em-none-eabi "$out/thumb-shift-schedule" -mcpu=cortex-m7
"$tool" equiv prove "$out/thumb-shift-schedule.o:sample" "$out/thumb-shift-schedule-right.s" \
    --in-place --patched "$out/thumb-shift-schedule-patched.o"

# The second halfword (0xa008) of this LDR would decode as ADR if entered directly.
asm_source thumbv7em-none-eabi $'ldr.w r10, [r6, #8]\nadds r5, #4' > "$out/thumb-boundaries.s"
printf '%s\n' $'adds r5, #4\nldr.w r10, [r6, #8]' > "$out/thumb-boundaries-right.s"
assemble thumbv7em-none-eabi "$out/thumb-boundaries" -mcpu=cortex-m7
"$tool" equiv prove "$out/thumb-boundaries.o:sample" "$out/thumb-boundaries-right.s" \
    --in-place --patched "$out/thumb-boundaries-patched.o"

# A branch to the same halfword makes its ADR a reachable instruction.
asm_source thumbv7em-none-eabi $'movs r1, #1\nmovs r2, #2\n.hword 0xe000\nldr.w r10, [r6, #8]' \
    > "$out/thumb-interior-target.s"
printf '%s\n' $'movs r2, #2\nmovs r1, #1\n.hword 0xe000\nldr.w r10, [r6, #8]' \
    > "$out/thumb-interior-target-right.s"
assemble thumbv7em-none-eabi "$out/thumb-interior-target" -mcpu=cortex-m7
reject 'native_decide' "$tool" equiv prove "$out/thumb-interior-target.o:sample" \
    "$out/thumb-interior-target-right.s" --in-place --patched "$out/thumb-interior-target-patched.o"
test ! -e "$out/thumb-interior-target-patched.o"

# The terminal AUIPC/JALR pair uses whatever reachable target the linker chooses.
asm_source riscv64-unknown-elf $'addi a0, a0, 1\naddi a1, a1, 2\ncall rv64_external' \
    > "$out/rv64-terminal-call.s"
printf '%s\n' $'addi a1, a1, 2\naddi a0, a0, 1\n.word 0x00000097\n.word 0x000080e7' \
    > "$out/rv64-terminal-call-right.s"
assemble riscv64-unknown-elf "$out/rv64-terminal-call" -march=rv64g -mno-relax
llvm-ar rcsD "$out/rv64-terminal-call.a" "$out/rv64-terminal-call.o"
"$tool" equiv prove "$out/rv64-terminal-call.a:sample" "$out/rv64-terminal-call-right.s" \
    --in-place --patched "$out/rv64-terminal-call-patched.a" | tee "$out/rv64-terminal-call.json"
rg -q '"terminal_call_relocation":true' "$out/rv64-terminal-call.json"
"$tool" equiv prove "$out/rv64-terminal-call.a:sample" "$out/rv64-terminal-call-patched.a:sample" --in-place
sed 's/000080e7/004080e7/' "$out/rv64-terminal-call-right.s" > "$out/rv64-terminal-call-bad.s"
reject 'changes the terminal call relocation field' "$tool" equiv prove "$out/rv64-terminal-call.o:sample" \
    "$out/rv64-terminal-call-bad.s" --in-place --patched "$out/rv64-terminal-call-bad.o"
test ! -e "$out/rv64-terminal-call-bad.o"

asm_source riscv64-unknown-elf $'.word 0x0080006f\ncall rv64_external' > "$out/rv64-call-middle.s"
assemble riscv64-unknown-elf "$out/rv64-call-middle" -march=rv64g -mno-relax
reject 'native_decide' "$tool" equiv prove "$out/rv64-call-middle.o:sample" "$out/rv64-call-middle.o:sample" --in-place

# Also check the direct CALL relocation encoding, independent of the assembler's CALL_PLT choice.
asm_source riscv64-unknown-elf $'addi a0, a0, 1\naddi a1, a1, 2\n.reloc ., R_RISCV_CALL, rv64_external\n.word 0x00000097\n.word 0x000080e7' \
    > "$out/rv64-terminal-call-direct.s"
assemble riscv64-unknown-elf "$out/rv64-terminal-call-direct" -march=rv64g -mno-relax
"$tool" equiv prove "$out/rv64-terminal-call-direct.o:sample" "$out/rv64-terminal-call-right.s" \
    --in-place --patched "$out/rv64-terminal-call-direct-patched.o"

# Thumb BL uses a signed implicit addend in ELF32 REL and writes an odd LR.
asm_source thumbv7em-none-eabi $'add.w r0, r0, #1\nadd.w r1, r1, #2\nbl thumb_external' \
    > "$out/thumb-terminal-call.s"
printf '%s\n' $'add.w r1, r1, #2\nadd.w r0, r0, #1\n.inst.w 0xf7fffffe' \
    > "$out/thumb-terminal-call-right.s"
assemble thumbv7em-none-eabi "$out/thumb-terminal-call" -mcpu=cortex-m7
llvm-ar rcsD "$out/thumb-terminal-call.a" "$out/thumb-terminal-call.o"
"$tool" equiv prove "$out/thumb-terminal-call.a:sample" "$out/thumb-terminal-call-right.s" \
    --in-place --patched "$out/thumb-terminal-call-patched.a" | tee "$out/thumb-terminal-call.json"
rg -q '"terminal_call_relocation":true' "$out/thumb-terminal-call.json"
"$tool" equiv prove "$out/thumb-terminal-call.a:sample" "$out/thumb-terminal-call-patched.a:sample" --in-place
sed 's/f7fffffe/f7ffffff/' "$out/thumb-terminal-call-right.s" > "$out/thumb-terminal-call-bad.s"
reject 'changes the terminal call relocation field' "$tool" equiv prove "$out/thumb-terminal-call.o:sample" \
    "$out/thumb-terminal-call-bad.s" --in-place --patched "$out/thumb-terminal-call-bad.o"
test ! -e "$out/thumb-terminal-call-bad.o"

# The two page/low relocations resolve one address, including its RELA addend.
asm_source aarch64-none-elf $'add x1, x1, #1\nadd x2, x2, #2\nadrp x8, external_data+4\nadd x8, x8, :lo12:external_data+4' \
    > "$out/a64-terminal-data.s"
printf '%s\n' $'add x2, x2, #2\nadd x1, x1, #1\n.inst 0x90000008\n.inst 0x91000108' \
    > "$out/a64-terminal-data-right.s"
assemble aarch64-none-elf "$out/a64-terminal-data"
llvm-ar rcsD "$out/a64-terminal-data.a" "$out/a64-terminal-data.o"
"$tool" equiv prove "$out/a64-terminal-data.a:sample" "$out/a64-terminal-data-right.s" \
    --in-place --patched "$out/a64-terminal-data-patched.a" | tee "$out/a64-terminal-data.json"
rg -q '"terminal_data_relocation":true' "$out/a64-terminal-data.json"
"$tool" equiv prove "$out/a64-terminal-data.a:sample" "$out/a64-terminal-data-patched.a:sample" --in-place
sed 's/91000108/91000508/' "$out/a64-terminal-data-right.s" > "$out/a64-terminal-data-bad.s"
reject 'changes the terminal data relocation fields' "$tool" equiv prove "$out/a64-terminal-data.o:sample" \
    "$out/a64-terminal-data-bad.s" --in-place --patched "$out/a64-terminal-data-bad.o"
test ! -e "$out/a64-terminal-data-bad.o"
sed 's/:lo12:external_data+4/:lo12:external_data+8/' "$out/a64-terminal-data.s" > "$out/a64-terminal-data-mismatch.s"
assemble aarch64-none-elf "$out/a64-terminal-data-mismatch"
reject 'overlaps relocation' "$tool" equiv prove "$out/a64-terminal-data-mismatch.o:sample" \
    "$out/a64-terminal-data-mismatch.o:sample" --in-place

# LO12 names the local AUIPC anchor while HI20 names the data and its addend.
asm_source riscv64-unknown-elf $'addi a0, a0, 1\naddi a1, a1, 2\nlla a2, external_data+4' \
    > "$out/rv64-terminal-data.s"
printf '%s\n' $'addi a1, a1, 2\naddi a0, a0, 1\n.word 0x00000617\n.word 0x00060613' \
    > "$out/rv64-terminal-data-right.s"
assemble riscv64-unknown-elf "$out/rv64-terminal-data" -march=rv64g -mno-relax
"$tool" equiv prove "$out/rv64-terminal-data.o:sample" "$out/rv64-terminal-data-right.s" \
    --in-place --patched "$out/rv64-terminal-data-patched.o" | tee "$out/rv64-terminal-data.json"
rg -q '"terminal_data_relocation":true' "$out/rv64-terminal-data.json"
llvm-ar rcsD "$out/rv64-terminal-data.a" "$out/rv64-terminal-data.o"
"$tool" equiv prove "$out/rv64-terminal-data.a:sample" "$out/rv64-terminal-data-right.s" \
    --in-place --patched "$out/rv64-terminal-data-patched.a"
"$tool" equiv prove "$out/rv64-terminal-data.a:sample" "$out/rv64-terminal-data-patched.a:sample" --in-place
sed 's/00060613/00460613/' "$out/rv64-terminal-data-right.s" > "$out/rv64-terminal-data-bad.s"
reject 'changes the terminal data relocation fields' "$tool" equiv prove "$out/rv64-terminal-data.o:sample" \
    "$out/rv64-terminal-data-bad.s" --in-place --patched "$out/rv64-terminal-data-bad.o"
test ! -e "$out/rv64-terminal-data-bad.o"
asm_source riscv64-unknown-elf $'misplaced:\naddi a0, a0, 1\naddi a1, a1, 2\n.reloc ., R_RISCV_PCREL_HI20, external_data+4\n.word 0x00000617\n.reloc ., R_RISCV_PCREL_LO12_I, misplaced\n.word 0x00060613' \
    > "$out/rv64-terminal-data-mismatch.s"
assemble riscv64-unknown-elf "$out/rv64-terminal-data-mismatch" -march=rv64g -mno-relax
reject 'overlaps relocation' "$tool" equiv prove "$out/rv64-terminal-data-mismatch.o:sample" \
    "$out/rv64-terminal-data-mismatch.o:sample" --in-place

asm_source thumbv7em-none-eabi $'mov r1, lr\nsxth.w r2, r12' > "$out/thumb-move-extend.s"
printf '%s\n' $'sxth.w r2, r12\nmov r1, lr' > "$out/thumb-move-extend-right.s"
assemble thumbv7em-none-eabi "$out/thumb-move-extend" -mcpu=cortex-m7
"$tool" equiv prove "$out/thumb-move-extend.o:sample" "$out/thumb-move-extend-right.s" \
    --in-place --patched "$out/thumb-move-extend-patched.o"

# Both REL fields use the same symbol and their encoded addends are zero.
asm_source thumbv7em-none-eabi $'mov r0, r2\nmov r1, r3\nmovw r8, :lower16:external_data\nmovt r8, :upper16:external_data' \
    > "$out/thumb-terminal-data.s"
printf '%s\n' $'mov r1, r3\nmov r0, r2\n.inst.w 0xf2400800\n.inst.w 0xf2c00800' \
    > "$out/thumb-terminal-data-right.s"
assemble thumbv7em-none-eabi "$out/thumb-terminal-data" -mcpu=cortex-m7
"$tool" equiv prove "$out/thumb-terminal-data.o:sample" "$out/thumb-terminal-data-right.s" \
    --in-place --patched "$out/thumb-terminal-data-patched.o" | tee "$out/thumb-terminal-data.json"
rg -q '"terminal_data_relocation":true' "$out/thumb-terminal-data.json"
llvm-ar rcsD "$out/thumb-terminal-data.a" "$out/thumb-terminal-data.o"
"$tool" equiv prove "$out/thumb-terminal-data.a:sample" "$out/thumb-terminal-data-right.s" \
    --in-place --patched "$out/thumb-terminal-data-patched.a"
"$tool" equiv prove "$out/thumb-terminal-data.a:sample" "$out/thumb-terminal-data-patched.a:sample" --in-place
sed 's/f2c00800/f2c00801/' "$out/thumb-terminal-data-right.s" > "$out/thumb-terminal-data-bad.s"
reject 'changes the terminal data relocation fields' "$tool" equiv prove "$out/thumb-terminal-data.o:sample" \
    "$out/thumb-terminal-data-bad.s" --in-place --patched "$out/thumb-terminal-data-bad.o"
test ! -e "$out/thumb-terminal-data-bad.o"
sed 's/:upper16:external_data/:upper16:other_data/' "$out/thumb-terminal-data.s" > "$out/thumb-terminal-data-mismatch.s"
assemble thumbv7em-none-eabi "$out/thumb-terminal-data-mismatch" -mcpu=cortex-m7
reject 'overlaps relocation' "$tool" equiv prove "$out/thumb-terminal-data-mismatch.o:sample" \
    "$out/thumb-terminal-data-mismatch.o:sample" --in-place
asm_source thumbv7em-none-eabi $'b.n .Lhigh\nnop\nmovw r8, :lower16:external_data\n.Lhigh:\nmovt r8, :upper16:external_data' \
    > "$out/thumb-terminal-data-skip-low.s"
assemble thumbv7em-none-eabi "$out/thumb-terminal-data-skip-low" -mcpu=cortex-m7
# Allow the branch as a prefix exit so the terminal-pair edge check rejects it.
printf 'exit 0x8\n' > "$out/thumb-terminal-data-skip-low.rel"
reject 'native_decide' "$tool" equiv prove "$out/thumb-terminal-data-skip-low.o:sample" \
    "$out/thumb-terminal-data-skip-low.o:sample" --in-place --cert "$out/thumb-terminal-data-skip-low.rel"

# Saturation of a separate arithmetic shift and the fused SSAT form.
asm_source thumbv7em-none-eabi $'asrs r1, r5, #15\nssat r1, #16, r1' > "$out/thumb-saturate.s"
printf '%s\n' $'ssat r1, #16, r5, asr #15\nnop' > "$out/thumb-saturate-right.s"
assemble thumbv7em-none-eabi "$out/thumb-saturate" -mcpu=cortex-m7
"$tool" equiv prove "$out/thumb-saturate.o:sample" "$out/thumb-saturate-right.s" \
    --in-place --patched "$out/thumb-saturate-patched.o"

# A register-indexed load and independent LR write in a non-returning slice.
asm_source thumbv7em-none-eabi $'mov lr, r1\nldr.w r0, [r2, r3, lsl #2]\ncmp r0, r4' \
    > "$out/thumb-indexed-load.s"
printf '%s\n' $'ldr.w r0, [r2, r3, lsl #2]\ncmp r0, r4\nmov lr, r1' \
    > "$out/thumb-indexed-load-right.s"
assemble thumbv7em-none-eabi "$out/thumb-indexed-load" -mcpu=cortex-m7
"$tool" equiv prove "$out/thumb-indexed-load.o:sample" "$out/thumb-indexed-load-right.s" \
    --in-place --patched "$out/thumb-indexed-load-patched.o"

# Post-indexed load folds a non-flag-setting pointer advance.
asm_source thumbv7em-none-eabi $'ldr r2, [r5]\nadd.w r5, r5, #8' > "$out/thumb-post-load.s"
printf '%s\n' $'ldr.w r2, [r5], #8\nnop' > "$out/thumb-post-load-right.s"
assemble thumbv7em-none-eabi "$out/thumb-post-load" -mcpu=cortex-m7
"$tool" equiv prove "$out/thumb-post-load.o:sample" "$out/thumb-post-load-right.s" \
    --in-place --patched "$out/thumb-post-load-patched.o"

# Independent packed extension and dual-lane multiply-accumulate.
asm_source thumbv7em-none-eabi $'sxtab16 r2, r1, r0\nsmlad r6, r3, r4, r5' \
    > "$out/thumb-packed-dsp.s"
printf '%s\n' $'smlad r6, r3, r4, r5\nsxtab16 r2, r1, r0' \
    > "$out/thumb-packed-dsp-right.s"
assemble thumbv7em-none-eabi "$out/thumb-packed-dsp" -mcpu=cortex-m7
"$tool" equiv prove "$out/thumb-packed-dsp.o:sample" "$out/thumb-packed-dsp-right.s" \
    --in-place --patched "$out/thumb-packed-dsp-patched.o"

# Pre-indexed load folds a non-flag-setting advance before the access.
asm_source thumbv7em-none-eabi $'add.w r5, r5, #4\nldr r2, [r5]' > "$out/thumb-pre-load.s"
printf '%s\n' $'ldr.w r2, [r5, #4]!\nnop' > "$out/thumb-pre-load-right.s"
assemble thumbv7em-none-eabi "$out/thumb-pre-load" -mcpu=cortex-m7
"$tool" equiv prove "$out/thumb-pre-load.o:sample" "$out/thumb-pre-load-right.s" \
    --in-place --patched "$out/thumb-pre-load-patched.o"

# A register ORR whose shifted source can move past an independent extension.
asm_source thumbv7em-none-eabi $'orr.w r0, r1, r2, lsl #8\nuxtb16 r4, r3' > "$out/thumb-logic-dsp.s"
printf '%s\n' $'uxtb16 r4, r3\norr.w r0, r1, r2, lsl #8' > "$out/thumb-logic-dsp-right.s"
assemble thumbv7em-none-eabi "$out/thumb-logic-dsp" -mcpu=cortex-m7
"$tool" equiv prove "$out/thumb-logic-dsp.o:sample" "$out/thumb-logic-dsp-right.s" \
    --in-place --patched "$out/thumb-logic-dsp-patched.o"

# Independent product and bitfield operations feeding an indexed store.
asm_source thumbv7em-none-eabi $'mul r4, r1, r2\nmls r6, r0, r1, r3\nbfc r7, #8, #12\nstrh.w r4, [r5, r6]' \
    > "$out/thumb-product-store.s"
printf '%s\n' $'bfc r7, #8, #12\nmls r6, r0, r1, r3\nmul r4, r1, r2\nstrh.w r4, [r5, r6]' \
    > "$out/thumb-product-store-right.s"
assemble thumbv7em-none-eabi "$out/thumb-product-store" -mcpu=cortex-m7
"$tool" equiv prove "$out/thumb-product-store.o:sample" "$out/thumb-product-store-right.s" \
    --in-place --patched "$out/thumb-product-store-patched.o"

# Reorder packed halfword arithmetic before a post-indexed halfword store.
asm_source thumbv7em-none-eabi $'pkhbt r2, r3, r4, lsl #16\nsmuad r6, r0, r1\nstrh r2, [r5], #4' \
    > "$out/thumb-pack-post-store.s"
printf '%s\n' $'smuad r6, r0, r1\npkhbt r2, r3, r4, lsl #16\nstrh r2, [r5], #4' \
    > "$out/thumb-pack-post-store-right.s"
assemble thumbv7em-none-eabi "$out/thumb-pack-post-store" -mcpu=cortex-m7
"$tool" equiv prove "$out/thumb-pack-post-store.o:sample" "$out/thumb-pack-post-store-right.s" \
    --in-place --patched "$out/thumb-pack-post-store-patched.o"

# A signed long product and independent pre-indexed store.
asm_source thumbv7em-none-eabi $'smull r0, r1, r2, r3\nstr r4, [r5, #8]!' > "$out/thumb-q31-store.s"
printf '%s\n' $'str r4, [r5, #8]!\nsmull r0, r1, r2, r3' > "$out/thumb-q31-store-right.s"
assemble thumbv7em-none-eabi "$out/thumb-q31-store" -mcpu=cortex-m7
"$tool" equiv prove "$out/thumb-q31-store.o:sample" "$out/thumb-q31-store-right.s" \
    --in-place --patched "$out/thumb-q31-store-patched.o"

# A named hand goal is checked when compiling a Thumb object certificate.
asm_source thumbv7em-none-eabi 'mov r0, r1' > "$out/thumb-hand.s"
printf '%s\n' 'mov r0, r1' > "$out/thumb-hand-right.s"
assemble thumbv7em-none-eabi "$out/thumb-hand" -mcpu=cortex-m7
printf '%s\n' 'outs r0' > "$out/thumb-hand.rel"
cat > "$out/thumb-hand.lean" <<'LEAN'
theorem impossible : HandGoal [(.blit false, true)] := by
  intro valuation holds
  have impossible := holds (.blit false, true) (by simp)
  contradiction
LEAN
cat > "$out/thumb-hand.lem" <<'LEMMAS'
(goal sample_goal
  (lits [(.blit false, true)])
  (proof lean thumb-hand.lean impossible))
LEMMAS
"$tool" equiv prove "$out/thumb-hand.o:sample" "$out/thumb-hand-right.s" \
    --in-place --cert "$out/thumb-hand.rel" --lemmas "$out/thumb-hand.lem" \
    --patched "$out/thumb-hand-patched.o" --keep "$out/thumb-hand-proof"
test -s "$out/thumb-hand-proof/ObjectProof.lean"
test -s "$out/thumb-hand-proof/NcCheck/Proof.lean"
sed 's/false, true/true, true/' "$out/thumb-hand.lem" > "$out/thumb-hand-bad.lem"
reject 'type mismatch|Type mismatch' "$tool" equiv prove "$out/thumb-hand.o:sample" "$out/thumb-hand-right.s" \
    --in-place --cert "$out/thumb-hand.rel" --lemmas "$out/thumb-hand-bad.lem" \
    --patched "$out/thumb-hand-bad.o"
test ! -e "$out/thumb-hand-bad.o"

# Independent long multiplication and doubleword load in a Thumb schedule.
asm_source thumbv7em-none-eabi $'umull r0, r1, r2, r3\nldrd r4, r5, [r6, #8]' > "$out/thumb-wide.s"
printf '%s\n' $'ldrd r4, r5, [r6, #8]\numull r0, r1, r2, r3' > "$out/thumb-wide-right.s"
assemble thumbv7em-none-eabi "$out/thumb-wide" -mcpu=cortex-m7
"$tool" equiv prove "$out/thumb-wide.o:sample" "$out/thumb-wide-right.s" \
    --in-place --patched "$out/thumb-wide-patched.o"

# An independent move can cross an IT block without changing conditional execution.
asm_source thumbv7em-none-eabi $'mov r3, r4\ncmp r0, r1\nit ge\nmovge r0, r1' > "$out/thumb-it-slice.s"
printf '%s\n' $'cmp r0, r1\nit ge\nmovge r0, r1\nmov r3, r4' > "$out/thumb-it-slice-right.s"
assemble thumbv7em-none-eabi "$out/thumb-it-slice" -mcpu=cortex-m7
"$tool" equiv prove "$out/thumb-it-slice.o:sample" "$out/thumb-it-slice-right.s" \
    --in-place --patched "$out/thumb-it-slice-patched.o"

# The placement checker refuses packed halfword arithmetic until APSR.GE is modeled.
asm_source thumbv7em-none-eabi $'sadd16 r0, r1, r2\nmov r3, r4' > "$out/thumb-lanes.s"
printf '%s\n' $'mov r3, r4\nsadd16 r0, r1, r2' > "$out/thumb-lanes-right.s"
assemble thumbv7em-none-eabi "$out/thumb-lanes" -mcpu=cortex-m7
reject 'native_decide' "$tool" equiv prove "$out/thumb-lanes.o:sample" "$out/thumb-lanes-right.s" \
    --in-place --patched "$out/thumb-lanes-patched.o"
test ! -e "$out/thumb-lanes-patched.o"

# A Thumb immediate logical instruction can move across an independent register update.
asm_source thumbv7em-none-eabi $'bic r0, r1, #1\nmov r3, r4' > "$out/thumb-logic-imm.s"
printf '%s\n' $'mov r3, r4\nbic r0, r1, #1' > "$out/thumb-logic-imm-right.s"
assemble thumbv7em-none-eabi "$out/thumb-logic-imm" -mcpu=cortex-m7
"$tool" equiv prove "$out/thumb-logic-imm.o:sample" "$out/thumb-logic-imm-right.s" \
    --in-place --patched "$out/thumb-logic-imm-patched.o"

# The same instruction pair and certificate must survive the
# relocatable and linked path checks on RV64, AArch64 and Thumb. Only the deployment obligations differ.
function_pair() {
    local arch=$1 left=$2 right=$3 side body
    shift 3
    local prefix="$out/$arch-pair"
    for side in l r; do
        body=$left
        [[ $side == l ]] || body=$right
        asm_source "$arch" "$body" > "$prefix-$side.s"
        assemble "$arch" "$prefix-$side" "$@"
        ld.lld -e sample "$prefix-$side.o" -o "$prefix-$side.elf"
        ld.lld -shared "$prefix-$side.o" -o "$prefix-$side.so"
    done
    # Pin every GPR and a zero stack exclusion for all four inputs.
    local regs
    case "$arch" in
        thumb*) regs=$(printf ' r%s' {0..14}) ;;
        aarch64*) regs="$(printf ' x%s' {0..30}) sp" ;;
        riscv*) regs=$(printf ' x%s' {0..31}) ;;
    esac
    printf 'outs%s\nzone 0\n' "$regs" > "$prefix.rel"
    "$tool" equiv prove "$prefix-l.o:sample" "$prefix-r.o:sample" \
        --cert "$prefix.rel" --scope function --in-place |
        jq -e '.status == "function-proved" and .independent_placements and
            .redistribution_verified == false' >/dev/null
    llvm-ar rcsD "$prefix.a" "$prefix-l.o"
    "$tool" equiv prove "$prefix.a:sample" "$prefix-r.o:sample" --patched "$prefix-edited.a" \
        --cert "$prefix.rel" --scope function --in-place |
        jq -e '.status == "function-proved" and .independent_placements and
            .redistribution_verified == false' >/dev/null
    for ext in elf so; do
        "$tool" equiv prove "$prefix-l.$ext:sample" "$prefix-r.$ext:sample" --scope function --cert "$prefix.rel" |
            jq -e '.verdict == "accept"' >/dev/null
    done
    # Both bad translations use supported instructions and preserve size.
    # A parse error, timeout, crash or unsupported route is not a rejection.
    local saved changed ext rc
    case "$arch" in
        thumb*) saved='mov r4,r0' ;;
        aarch64*) saved='add x19,x19,#1' ;;
        riscv*) saved='addi s1,s1,1' ;;
    esac
    for changed in "${right/$'1\n'/$'3\n'}" "${right/nop/$saved}"; do
        [[ $changed != "$right" ]]
        asm_source "$arch" "$changed" > "$prefix-bad.s"
        assemble "$arch" "$prefix-bad" "$@"
        ld.lld -e sample "$prefix-bad.o" -o "$prefix-bad.elf"
        ld.lld -shared "$prefix-bad.o" -o "$prefix-bad.so"
        for ext in o a elf so; do
            local orig="$prefix-l.$ext" cand="$prefix-bad.$ext" args=()
            case "$ext" in
                o) args=(--in-place) ;;
                a) orig="$prefix.a"; cand="$prefix-bad.o"; args=(--in-place --patched "$prefix-bad.a") ;;
            esac
            rc=0
            "$tool" equiv prove "$orig:sample" "$cand:sample" --scope function --cert "$prefix.rel" \
                "${args[@]}" > "$out/reject.log" 2>&1 || rc=$?
            if [[ $rc != 1 ]] || ! grep -Eq 'evaluated that the proposition|result register [0-9]+;' "$out/reject.log"; then
                cat "$out/reject.log" >&2
                return 1
            fi
        done
    done
}
function_pair riscv64-unknown-elf $'addi a0,a0,1\naddi a1,a1,2\nnop\nret' \
    $'addi a1,a1,2\naddi a0,a0,1\nnop\nret' -march=rv64g -mno-relax
function_pair aarch64-none-elf $'add x0,x0,#1\nadd x1,x1,#2\nnop\nret' \
    $'add x1,x1,#2\nadd x0,x0,#1\nnop\nret'
function_pair thumbv7em-none-eabi $'movs r0,#1\nmovs r1,#2\nnop\nbx lr' \
    $'movs r1,#2\nmovs r0,#1\nnop\nbx lr' -mcpu=cortex-m7

# An ARM-mode function in an ELF32 shared object must not enter Thumb decoding.
asm_source armv7a-none-eabi $'mov r0,#1\nbx lr' > "$out/arm.s"
assemble armv7a-none-eabi "$out/arm" -marm
ld.lld -shared "$out/arm.o" -o "$out/arm.so"
reject 'expected a sized Thumb function' "$tool" equiv prove "$out/arm.so:sample" "$out/arm.so:sample"
