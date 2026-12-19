#!/usr/bin/env bash
# The same annotation pair, checker and contract across four containers.
set -euo pipefail
tool=${1:-target/release/nocompiler}
# NOCOMPILER_REL_PART selects what runs (CI: jobs rel-smoke, proof-integrity, rel-extended):
#   smoke      the Thumb plus pair and the AArch64 FP approximation, each proved from the object
#   integrity  the AArch64 plus proof bound to all four containers, a binding of the wrong image
#              pair, a tampered hand proof, and an archive proved against a shared object
#   full       every pair, re-proved in all four containers (the default)
part=${NOCOMPILER_REL_PART:-full}
case $part in smoke | integrity | full) ;; *) echo "unknown part $part" >&2; exit 2 ;; esac
# One ISA (riscv64, aarch64 or thumbv7em; CI runs them in parallel), or all of them.
isa=${NOCOMPILER_TYPED_IMAGES_ISA:-all}
case $isa in all | riscv64 | aarch64 | thumbv7em) ;; *) echo "unknown ISA $isa" >&2; exit 2 ;; esac
# want ISA PART: the pairs of this ISA that run in this part (and in full)
want() { [[ ($isa == all || $isa == "$1") && ($part == full || $part == "$2") ]]; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

typed_pair() {
    local arch=$1 fn=$2 l=$3 r=$4 kind=$5
    shift 5
    local placed=false
    if [[ $fn == plus || $fn == wide_mac ]]; then placed=true; set -- "$@" --property refinement; fi
    local tag src ext address triple=$arch-none-elf
    if [[ $arch == thumbv7em ]]; then triple=thumbv7em-none-eabi; fi
    for tag in left right; do
        src=$l
        if [[ $tag == right ]]; then src=$r; fi
        local flags=()
        if [[ $arch == riscv64 ]]; then flags=(-march=rv64g -mno-relax); fi
        clang --target="$triple" "${flags[@]}" -c "$src" -o "$tmp/$tag.o"
        llvm-ar rcsD "$tmp/$tag.a" "$tmp/$tag.o"
        ld.lld -shared "$tmp/$tag.o" -o "$tmp/$tag.so"
        ld.lld -e "$fn" "$tmp/$tag.o" -o "$tmp/$tag.elf"
    done
    export NOCOMPILER_ANNOTATIONS_SHA256=$(sha256sum "$l" | cut -d' ' -f1)
    if [[ $arch != thumbv7em && $fn == plus ]]; then
        "$tool" equiv prove "$tmp/left.o:plus" "$tmp/right.a:plus" > "$tmp/independent"
        jq -e '.status == "function-proved" and .outside_window_verified == false' "$tmp/independent"
    fi
    local -a formats=(o a elf so)
    if [[ $part != full ]]; then formats=(o); fi
    local -a reports=()
    for ext in "${formats[@]}"; do
        reports+=("$tmp/$ext.json")
        export NOCOMPILER_ORIGINAL_SHA256=$(sha256sum "$tmp/left.$ext" | cut -d' ' -f1)
        local -a prove=("$tool" equiv prove "$tmp/left.$ext:$fn" "$tmp/right.$ext:$fn"
            --annotations "$l,$r" "$@" --keep "$tmp/keep")
        if [[ $ext == o ]]; then
            local pin_rc=0
            env -u NOCOMPILER_ANNOTATIONS_SHA256 NOCOMPILER_AUDIT_HAND=1 \
                "${prove[@]}" > "$tmp/missing-pin" || pin_rc=$?
            [[ $pin_rc != 0 ]]
            jq -e '.error | contains("independent verification requires trusted NOCOMPILER_ANNOTATIONS_SHA256")' \
                "$tmp/missing-pin"
            env -u NOCOMPILER_ORIGINAL_SHA256 -u NOCOMPILER_ANNOTATIONS_SHA256 \
                -u NOCOMPILER_AUDIT_HAND "${prove[@]}" > "$tmp/$ext.json"
        else
            "${prove[@]}" > "$tmp/$ext.json"
        fi
        if [[ $placed == true && $ext == o && $part != smoke ]]; then
            # One audited object proof, no relational replay for the new images.
            local digest format rc=0
            digest=$(jq -er '.audited_module.olean_sha256' "$tmp/o.json")
            for format in o a elf so; do
                NOCOMPILER_PROOF_SHA256="$digest" "$tool" proof bind "$tmp/keep" \
                    "$tmp/left.$format:$fn" "$tmp/right.$format:$fn" > "$tmp/bound"
                jq -e --arg digest "$digest" '.status == "typed-code-bound" and
                    .module_sha256 == $digest and .conditional_loading_verified and
                    .redistribution_verified == false' "$tmp/bound"
            done
            NOCOMPILER_PROOF_SHA256="$digest" "$tool" proof bind "$tmp/keep" \
                "$tmp/left.a:$fn" "$tmp/left.so:$fn" > "$tmp/bad-binding" || rc=$?
            [[ $rc == 1 ]]
            jq -e '.status == "not-bound" and (.error | contains("native_decide"))' "$tmp/bad-binding"
        fi
        address=0
        if [[ $ext == elf || $ext == so ]]; then
            address=$(llvm-nm --defined-only "$tmp/left.$ext" | awk -v fn="$fn" '$3 == fn {print $1}')
            [[ -n $address ]]
            address=$((16#$address))
        fi
        jq -e --argjson placed "$placed" --argjson address "$address" --arg kind "$kind" '.status == "typed-code-proved" and
            .typed_image_binding.left.proof_entry == $address and .proof == $kind and .typed_image_binding.status == "tool-checked" and
            .typed_image_binding.artifact_bytes_verified and .typed_image_binding.placement_verified == $placed and
            (if $placed then .theorem == "RelCheck.placed_refinement" and
                (.typed_image_binding.placement_conditions | .signature_permissions and
                .artifact_bytes_verified and .symbol_selection_verified == false and .loaded_memory_verified == false) else true end) and
            .redistribution_verified == false and .optimization_verified == false' "$tmp/$ext.json"
    done
    # the checks below prove from the shared objects (full mode's last container)
    export NOCOMPILER_ORIGINAL_SHA256=$(sha256sum "$tmp/left.so" | cut -d' ' -f1)
    if [[ $fn == plus && $arch != riscv64 && $part != smoke ]]; then
        # A local proof cannot replace the approved typed contract.
        echo 'hand_goal taut := by goal_unfold; simp_all' > "$tmp/helper.lean.in"
        echo '(goal taut (lits [((.br NoCompiler.BrOp.beq (.lit 0x0#64) (.lit 0x0#64)), false)]) (proof lean helper.lean.in taut))' > "$tmp/helper.lem"
        : > "$tmp/empty.rel"
        "$tool" equiv prove "$tmp/left.so:$fn" "$tmp/right.so:$fn" --annotations "$l,$r" "$@" \
            --lemmas "$tmp/helper.lem" --cert "$tmp/empty.rel" --keep "$tmp/hand-proof" > "$tmp/receipt"
        digest=$(jq -er 'select(.theorem=="RelCheck.placed_refinement" and .audited_module.hand_sha256 != null) | .audited_module.bundle_sha256' "$tmp/receipt")
        NOCOMPILER_PROOF_SHA256="$digest" "$tool" proof bind "$tmp/hand-proof" "$tmp/left.o:$fn" "$tmp/right.a:$fn" > "$tmp/reused"
        printf x >> "$tmp/hand-proof/hand/NcCheck/Proof.olean"
        rc=0
        NOCOMPILER_PROOF_SHA256="$digest" "$tool" proof bind "$tmp/hand-proof" "$tmp/left.o:$fn" "$tmp/right.a:$fn" > "$tmp/tamper" || rc=$?
        [[ $rc == 1 ]]
        jq -e '.error | contains("digest")' "$tmp/tamper"
    fi
    if [[ $fn == wide_mac ]]; then
        # Failed validation must never leave an older module available for reuse.
        [[ -s $tmp/keep/Stage2.olean ]]
        local rc=0
        NOCOMPILER_ANNOTATIONS_SHA256=invalid "$tool" equiv prove "$tmp/left.so:$fn" "$tmp/right.so:$fn" \
            --annotations "$l,$r" "$@" --keep "$tmp/keep" > "$tmp/failed" || rc=$?
        [[ $rc != 0 && ! -e $tmp/keep/Stage2.olean ]]
        jq -e '(.error | contains("NOCOMPILER_ANNOTATIONS_SHA256")) and (.audited_module == null)' "$tmp/failed"
    fi
    if [[ $placed == true && $part != smoke ]]; then
        export NOCOMPILER_ORIGINAL_SHA256=$(sha256sum "$tmp/left.a" | cut -d' ' -f1)
        "$tool" equiv prove "$tmp/left.a:$fn" "$tmp/right.so:$fn" --annotations "$l,$r" "$@" |
            jq -e '.theorem == "RelCheck.placed_refinement" and .typed_image_binding.placement_verified
                and .typed_image_binding.left.proof_entry != .typed_image_binding.right.proof_entry'
    fi
    jq -e '.typed_image_binding.left.function_sha256 != .typed_image_binding.right.function_sha256' "$tmp/o.json"
    jq -se 'map([.typed_image_binding.left.function_sha256,
        .typed_image_binding.right.function_sha256, .proof, .fp_spec]) | unique | length == 1' "${reports[@]}"
}

cat > "$tmp/add.s" <<'EOF'
#: fn plus [x]
#:   in a0: int(x)
#:   out a0: int(x + 2)
#:   stack 0
.text
.globl plus
.type plus,@function
plus:
  addi a0,a0,1
  addi a0,a0,1
  ret
.size plus, .-plus
EOF
awk '/addi/ { if (!count++) print "  addi a0,a0,2"; next } { print }' "$tmp/add.s" > "$tmp/fused.s"
ex=examples/equivalence
if want riscv64 full; then
    # An explicit certificate must use the original-signature proof path too.
    : > "$tmp/rv64-plus.rel"
    typed_pair riscv64 plus "$tmp/add.s" "$tmp/fused.s" total --strategy path --cert "$tmp/rv64-plus.rel"
    sed 's/a2, a3, a2/a2, a2, a3/' "$ex/sum.s" > "$tmp/commute.s"
    typed_pair riscv64 sum "$ex/sum.s" "$tmp/commute.s" total --strategy path
fi
if want aarch64 integrity; then
    for src in add fused; do
        { echo '#! target aarch64'; sed 's/a0/x0/g;s/addi/add/g;s/,1/,#1/;s/,2/,#2/' "$tmp/$src.s"; } > "$tmp/$src-a64.s"
    done
    sed -i "s/stack 0/stack 16/" "$tmp/add-a64.s"
    typed_pair aarch64 plus "$tmp/add-a64.s" "$tmp/fused-a64.s" total-left --strategy path
fi
if want aarch64 full; then

    typed_pair aarch64 sum "$ex/a64/sum.s" "$ex/a64/sum_idx.s" total-left --strategy path
    # Swap the source but retain the candidate archive.
    export NOCOMPILER_ORIGINAL_SHA256=$(sha256sum "$tmp/left.o" | cut -d' ' -f1)
    rc=0
    "$tool" equiv prove "$tmp/left.o:sum" "$tmp/right.a:sum" \
        --annotations "$ex/a64/sum.s,$ex/a64/sum.s" > "$tmp/mismatch" || rc=$?
    [[ $rc != 0 ]]
    jq -e '(.error | contains("typed function bytes")) and .verdict != "accept"' "$tmp/mismatch"
fi
if want aarch64 smoke; then
    typed_pair aarch64 dotf "$ex/a64/fp_typed_c.s" "$ex/a64/fp_typed_r.s" approx-total --approx 1e-2 --outs ""

    # (the shared objects' pin: the loop above may have ended on another container)
    export NOCOMPILER_ORIGINAL_SHA256=$(sha256sum "$tmp/left.so" | cut -d' ' -f1)
    # A change confined to original annotations leaves machine bytes untouched.
    sed 's/n ≤ 256/n ≤ 0/' "$ex/a64/fp_typed_c.s" > "$tmp/narrow.s"
    rc=0
    "$tool" equiv prove "$tmp/left.so:dotf" "$tmp/right.so:dotf" \
        --annotations "$tmp/narrow.s,$ex/a64/fp_typed_r.s" --approx 1e-2 --outs "" > "$tmp/pin" || rc=$?
    [[ $rc != 0 ]]
    jq -e '.error | contains("NOCOMPILER_ANNOTATIONS_SHA256")' "$tmp/pin"
    rc=0
    "$tool" equiv prove "$tmp/left.so:dotf" "$tmp/right.so:dotf" \
        --annotations "$ex/a64/fp_typed_c.s,$ex/a64/fp_typed_r.s" > "$tmp/simd" || rc=$?
    [[ $rc != 0 ]]
    jq -e '.error | contains("FP/SIMD")' "$tmp/simd"
fi
if want thumbv7em smoke; then
    # Two encodings of adds followed by bx lr. The right symbol is six bytes.
    thumb=tests/corpus/typed/thumb/plus.s
    sed 's/adds r0/adds.w r0/' "$thumb" > "$tmp/wide.s"
    typed_pair thumbv7em plus "$thumb" "$tmp/wide.s" total-left --strategy path
    jq -e '.typed_image_binding.left.size == 4 and .typed_image_binding.right.size == 6' "$tmp/o.json"
fi
if want thumbv7em full; then
    # Check the DSP operations and LR save/restore used in CMSIS Q15 kernels.
    mac=tests/corpus/typed/thumb/wide_mac.s
    clang --target=thumbv7em-none-eabi -c "$mac" -o "$tmp/mac.o"
    ld.lld -e wide_mac "$tmp/mac.o" -o "$tmp/mac.elf"
    "${NOCOMPILER_TYPED:-target/release/nocompiler-typed}" check "$mac" --image "$tmp/mac.elf" \
        --export-lean "$tmp/mac.lean" --prove
    # Exercise typed execution, frame coverage and placement together with
    # a spilled LR used as the high accumulator and a borrowed result.
    sed 's/r4,/r4,r5,r6,/;s/stack 8/stack 16/' "$mac" > "$tmp/saved.s"
    sed 's/mov.w r12/mov.w tmp/;s/mov.w lr/mov.w r12/;s/mov.w tmp/mov.w lr/' "$tmp/saved.s" > "$tmp/swapped.s"
    cat > "$tmp/saved.rel" <<'EOF'
outs
zone 16
frame 16
cut L wide_mac+0xa R wide_mac+0xa
  vars x y z
  fact sp <=u 0xffffffff
  fact 16 <=u sp
  L sp = sp - 16
  R sp = sp - 16
  slot L 0xffffffff & (sp - 4) 4 = r14
  slot R 0xffffffff & (sp - 4) 4 = r14
  L r0 = x
  R r0 = x
  L r1 = y
  R r1 = y
  L r2 = z
  R r2 = z
  L r12 = 0
  R r12 = 0
  L r14 = 0
  R r14 = 0
EOF
    typed_pair thumbv7em wide_mac "$tmp/saved.s" "$tmp/swapped.s" total-left --cert "$tmp/saved.rel"
    jq -e '.frame_condition_verified and (.assumptions // [] | length == 0)' "$tmp/o.json"
    # Require a specific typed diagnostic, not just a failing exit status.
    reject_mac() {
        local insn=$1 diagnostic=$2
        sed "/pop/i\    $insn" "$mac" > "$tmp/mutant.s"
        if "${NOCOMPILER_TYPED:-target/release/nocompiler-typed}" check "$tmp/mutant.s" > "$tmp/reason" 2>&1; then
            echo "accepted $insn" >&2
            exit 1
        fi
        grep -Fq "$diagnostic" "$tmp/reason"
    }
    reject_mac 'str r0, [sp, #4]' 'popped pc does not hold the return address'
    reject_mac 'str r0, [sp]' 'r4 does not hold its entry value'
    reject_mac 'bx lr' 'lr does not hold the return address'
    reject_mac 'movs r5, #0' 'r5 does not hold its entry value'
    reject_mac '.Lspin: b .Lspin' 'expected one invariant per Thumb loop head'
    slot=tests/corpus/typed/thumb/restore_slot.s
    sed 's/movs r0, #0/movs r0, #1/' "$slot" > "$tmp/slot.s"
    printf 'outs r0\nzone 4\nframe 4\n' > "$tmp/slot.rel"
    typed_pair thumbv7em restore_slot "$slot" "$tmp/slot.s" total-left --cert "$tmp/slot.rel"
    jq -e '.frame_condition_verified and (.assumptions // [] | length == 0)' "$tmp/o.json"
    # The same frame cannot be assumed for an arbitrary store through r0.
    copy=tests/corpus/typed/thumb/copy_word.s
    clang --target=thumbv7em-none-eabi -c "$copy" -o "$tmp/copy.o"
    export NOCOMPILER_ORIGINAL_SHA256=$(sha256sum "$tmp/copy.o" | cut -d' ' -f1)
    export NOCOMPILER_ANNOTATIONS_SHA256=$(sha256sum "$copy" | cut -d' ' -f1)
    printf 'outs r0\nzone 0\nframe 4\n' > "$tmp/copy.rel"
    rc=0
    "$tool" equiv prove "$tmp/copy.o:copy_word" "$tmp/copy.o:copy_word" \
        --annotations "$copy,$copy" --cert "$tmp/copy.rel" > "$tmp/frame-rejected" || rc=$?
    [[ $rc == 1 ]]
    jq -e '.verdict == "not-proved" and (.error | contains("evaluated that the proposition"))
        and (.frame_condition_verified != true)' "$tmp/frame-rejected"
    # With a real frame, derive separation for the store through r0 from
    # the borrowed destination and the point type of sp.
    sed -e 's/stack 0/stack 8/' -e '/^copy_word:/a\    sub sp, #8' \
        -e '/bx lr/i\    add sp, #8' "$copy" > "$tmp/borrow.s"
    sed -e '/str r2/a\    movs r2, #0' -e '/add sp/i\    nop' "$tmp/borrow.s" > "$tmp/borrow-r.s"
    printf 'outs r0\nzone 8\nframe 8\n' > "$tmp/borrow.rel"
    typed_pair thumbv7em copy_word "$tmp/borrow.s" "$tmp/borrow-r.s" total-left --cert "$tmp/borrow.rel"
    jq -e '.frame_condition_verified and (.assumptions // [] | length == 0)' "$tmp/o.json"
fi
