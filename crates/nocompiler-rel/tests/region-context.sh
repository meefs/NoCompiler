#!/usr/bin/env bash
# Check whole-function replay of a patch, with the function ABI and loader held fixed.
set -euo pipefail
tool=${1:-${NOCOMPILER:-target/debug/nocompiler}}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
assemble() {
    local name=$1
    shift
    printf '%s\n' '.text' '.globl sample' '.type sample,%function' 'sample:' "$@" ret \
        '.size sample,.-sample' > "$tmp/$name.s"
    clang --target=aarch64-none-elf -c "$tmp/$name.s" -o "$tmp/$name.o"
    ld.lld -e sample "$tmp/$name.o" -o "$tmp/$name.elf"
}
assemble original 'mov x1,#0' 'add x2,x1,#2' 'add x0,x2,#3'
assemble valid 'mov x1,#0' 'mov x2,#2' 'add x0,x2,#3'
assemble changed 'mov x1,#0' 'mov x2,#4' 'add x0,x2,#3'
# Equal function results, but a second edit in the continuation.
assemble outside 'mov x1,#0' 'mov x2,#2' 'mov x0,#5'
# The proposed replacement assumes x1=0. This prefix sets it to 1.
assemble other 'mov x1,#1' 'add x2,x1,#2' 'add x0,x2,#3'
assemble unsound 'mov x1,#1' 'mov x2,#2' 'add x0,x2,#3'
addr=$(llvm-nm "$tmp/original.elf" | awk '$3 == "sample" { print "0x" $1 }')
test -n "$addr"
window="$((addr+4)):$((addr+8))"
pair() {
    local left=$1 right=$2
    shift 2
    "$tool" equiv prove "$tmp/$left.elf:$window" \
        "$tmp/$right.elf:$window" "$@"
}
pair original valid --scope function | jq -e '
    .status == "function-proved" and .scope == "function" and
    .entry_and_live_out_verified and .context.symbol == "sample" and
    .theorem == "RelCheck.contextual_equiv" and .observations.nzcv == "all" and
    .redistribution_verified == false and .total_function_equivalence == false' >/dev/null
for cases in 'other unsound' 'original changed' 'original outside'; do
    read -r left right <<< "$cases"
    rc=0
    pair "$left" "$right" --scope function > "$tmp/result" || rc=$?
    test "$rc" = 1
    jq -e '.verdict == "not-proved" and .checker_verdict != "accept" and .entry_and_live_out_verified == false and
        (.error | contains("evaluated that the proposition"))' "$tmp/result" >/dev/null
done
# A local proof must remain local, even when its entire observation matches.
printf "exit 0x%x\n" "$((addr+8))" > "$tmp/slice.rel"
pair original original --full-observations --cert "$tmp/slice.rel" | jq -e '
    .status == "region-proved" and .scope == "region" and
    .entry_and_live_out_verified == false and .optimization_verified == false' >/dev/null

# For ET_REL the writable bytes and the proof domain must stay distinct.
llvm-ar rcsD "$tmp/library.a" "$tmp/original.o"
printf 'mov x2,#2\n' > "$tmp/good.s"
printf 'mov x2,#4\n' > "$tmp/bad.s"
printf 'outs x0\npre x1 == 0\n' > "$tmp/narrow.rel"
object_pair() {
    local file=$1 snippet=$2 output=$3
    shift 3
    "$tool" equiv prove "$tmp/$file:sample" "$tmp/$snippet.s" --in-place \
        --scope function --object-offset 4 --object-size 4 --patched "$tmp/$output" "$@"
}
for file in original.o library.a; do
    object_pair "$file" good "patched-$file" | jq -e '
        .status == "function-proved" and .scope == "relocatable-function" and
        .offset == 4 and .size == 4 and .proof_domain == [0,16] and
        .checker == "relational-path" and .entry_and_live_out_verified and
        .total_function_equivalence == false and .redistribution_verified == false' >/dev/null
    test -s "$tmp/patched-$file"
done
reject_object() {
    local rc=0
    object_pair "$@" > "$tmp/result" 2>&1 || rc=$?
    test "$rc" = 1
    test ! -e "$tmp/rejected.o"
    grep -q 'evaluated that the proposition' "$tmp/result"
}
reject_object original.o bad rejected.o
reject_object other.o good rejected.o
reject_object original.o good rejected.o --cert "$tmp/narrow.rel"

pair original original --scope function | jq -e '
    .status == "unchanged" and .code_changed == false and .optimization_verified == false' >/dev/null
named() {
    "$tool" equiv prove "$tmp/original.elf:sample" "$tmp/valid.elf:sample" --scope function "$@"
}
named | jq -e '.status == "function-proved" and .theorem == "RelCheck.contextual_equiv" and
    .observations.nzcv == "all" and .original_run_implies_candidate_run == false' >/dev/null
rc=0
named --outs x0 > "$tmp/named" || rc=$?
test "$rc" = 3
jq -e '.error | contains("fixed input and output contract")' "$tmp/named" >/dev/null

# The stronger request must include an actual return on both sides and
# preserve FPSR. A candidate that loops cannot pass by vacuity.
pair original valid --scope function --property refinement | jq -e '
    .status == "function-proved" and .property == "refinement" and
    .theorem == "RelCheck.contextual_refinement" and .observations.fpsr == "all" and
    .total_function_equivalence and .original_run_implies_candidate_run and
    .context.termination_verified and .optimization_verified == false' >/dev/null
named --property refinement --kernel-only | jq -e '
    .mode == "kernel" and .theorem == "RelCheck.contextual_refinement" and
    .total_function_equivalence and .observations.fpsr == "all"' >/dev/null
assemble spinning 'mov x1,#0' 'b .' 'add x0,x2,#3'
rc=0
pair original spinning --scope function --property refinement > "$tmp/spin" || rc=$?
test "$rc" = 1
jq -e '.verdict == "not-proved" and .original_run_implies_candidate_run == false and
    .optimization_verified == false and .total_function_equivalence == false' "$tmp/spin" >/dev/null

# Replay one canonical function proof, then check the linker kept the
# certified bytes at two independent addresses. This is a link smoke test.
object_pair library.a good refined.a --property refinement --keep "$tmp" | jq -e '
    .status == "function-proved" and .independent_placements and
    .original_run_implies_candidate_run and .candidate_return_verified and
    .redistribution_verified == false' >/dev/null
llvm-objcopy --dump-section .text="$tmp/expected.bin" "$tmp/valid.o"
for base in 10000 20000; do
    ld.lld -z max-page-size=256 -e sample -u sample -Ttext="0x$base" "$tmp/refined.a" -o "$tmp/link-$base"
    llvm-nm "$tmp/link-$base" | grep -Eq "^0*$base T sample$"
    llvm-objcopy --dump-section .text="$tmp/linked.bin" "$tmp/link-$base"
    cmp "$tmp/expected.bin" "$tmp/linked.bin"
done
ld.lld -e sample -Ttext=0x30000 -z max-page-size=256 "$tmp/original.o" -o "$tmp/source"
ld.lld -shared -u sample -Ttext=0x40000 -z max-page-size=256 "$tmp/refined.a" -o "$tmp/link-40000"
# A direct comparison of two linked images carries the same memory and
# placement obligations as reuse of the relocatable proof below.
"$tool" equiv prove "$tmp/source:sample" "$tmp/link-40000:sample" \
    --scope function --property refinement | jq -e '
    .status == "function-proved" and .context.independent_load_biases and
    .context.separate_loaded_memories and .redistribution_verified == false' >/dev/null
# Compile the audited module once. All three link checks import the same declaration.
(
    cd "$(dirname "$0")/../../../lean"
    lake env lean --root="$tmp" -o "$tmp/ObjectProof.olean" "$tmp/ObjectProof.lean"
    for base in 10000 20000 40000; do
        cat > "$tmp/Linked.lean" <<LEAN
import ObjectProof
import NoCompiler.Deployment.ELF.FilePath
open NoCompiler NoCompiler.Deployment NoCompiler.Deployment.Binding
open AArch64Canonical ObjectProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
def linkedL := ELF.Image.parse (elf_file "source")
def linkedR := ELF.Image.parse (elf_file "link-$base")
theorem linked (lbL lbR : Nat) (mL mR : Arm64.Memory)
    (hL : Binding.Holds (linkedL.getD (ELF.Image.decode ByteArray.empty)) lbL (ISA.AArch64.Rel.view mL))
    (xL : HoldsExec (linkedL.getD (ELF.Image.decode ByteArray.empty)) lbL mL)
    (hR : Binding.Holds (linkedR.getD (ELF.Image.decode ByteArray.empty)) lbR (ISA.AArch64.Rel.view mR))
    (xR : HoldsExec (linkedR.getD (ELF.Image.decode ByteArray.empty)) lbR mR)
    (aL : aligned (BitVec.ofNat 64 (lbL + 0x30000)) 4)
    (aR : aligned (BitVec.ofNat 64 (lbR + 0x$base)) 4) :
    linkedL.isSome ∧ linkedR.isSome ∧
    Code.LoadedA ⟨BitVec.ofNat 64 (lbL + 0x30000), canonicalL.words⟩ mL ∧
    Code.LoadedA ⟨BitVec.ofNat 64 (lbR + 0x$base), canonicalR.words⟩ mR ∧
    LoadedRefinement canonicalL.words canonicalR.words
      (BitVec.ofNat 64 (lbL + 0x30000)) (BitVec.ofNat 64 (lbR + 0x$base)) mL mR :=
  ⟨by decide +kernel, by decide +kernel,
    linkRefinement wordsL wordsR (by decide) (by decide) canonical
      (vaL := 0x30000) (vaR := 0x$base) (by decide +kernel) (by decide +kernel)
      hL xL hR xR aL aR⟩
LEAN
        LEAN_PATH="$tmp:${LEAN_PATH:-}" lake env lean "$tmp/Linked.lean"
    done
)

# Compare complete symbols of unequal sizes, including vector structure
# transfers with explicit and implicit base updates.
assemble vecL 'ld4 {v0.8b,v1.8b,v2.8b,v3.8b},[x0],#32' 'st3 {v0.8b,v1.8b,v2.8b},[x1],#24'
assemble vecR 'ld4 {v0.8b,v1.8b,v2.8b,v3.8b},[x0]' 'add x0,x0,#32' 'st3 {v0.8b,v1.8b,v2.8b},[x1]' 'add x1,x1,#24'
"$tool" equiv prove "$tmp/vecL.elf:sample" "$tmp/vecR.elf:sample" --scope function | jq -e '.status == "function-proved" and .verdict == "accept"' >/dev/null
assemble vecBad 'ld4 {v0.8b,v1.8b,v2.8b,v3.8b},[x0],#32' 'st3 {v1.8b,v2.8b,v3.8b},[x1],#24'
rc=0
"$tool" equiv prove "$tmp/vecL.elf:sample" "$tmp/vecBad.elf:sample" --scope function > "$tmp/bad-store" || rc=$?
[[ $rc == 1 ]]
jq -e '.verdict == "not-proved" and (.error | contains("evaluated that the proposition"))' "$tmp/bad-store" >/dev/null
