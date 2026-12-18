#!/usr/bin/env bash
# Bind the input contract to a real ELF. Mutations must fail before proof search.
set -euo pipefail
tool=${1:-target/debug/nocompiler}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/sample.s" <<'ASM'
.text
.globl ref
.type ref,%function
ref:
fmul d0,d0,d1
fadd d0,d0,d2
ret
.size ref,.-ref
.globl cand
.type cand,%function
cand:
fmadd d0,d0,d1,d2
ret
.size cand,.-cand
.globl status0
.type status0,%function
status0:
str s0,[x1]
mov w0,#0
ret
.size status0,.-status0
.globl status1
.type status1,%function
status1:
str s0,[x1]
mov w0,#1
ret
.size status1,.-status1
ASM
elf=$tmp/sample.elf
clang --target=aarch64-none-elf -c "$tmp/sample.s" -o "$tmp/sample.o"
ld.lld -e ref "$tmp/sample.o" -o "$elf"
digest=$(sha256sum "$elf" | cut -c1-64)
contract=$tmp/ref.contract
jq -n --arg sha "$digest" '{original_sha256:$sha, function:"ref",
    options:"--outs none --approx 1e-6 --fp-in d0:1 --fp-in d1:1 --fp-in d2:1 --fp-out d0"}' > "$contract"
prove() {
    "$tool" equiv prove "$elf:ref" "$elf:cand" "$@"
}
prove --contract "$contract" --keep "$tmp/proof" > "$tmp/report"
jq -e --arg contract "$(sha256sum "$contract" | cut -c1-64)" \
    --arg proof "$(sha256sum "$tmp/proof/Stage2.lean" | cut -c1-64)" '
    .verdict == "accept" and .contract_sha256 == $contract and .proof_sha256 == $proof and
    .fixed_contract_verified and .pre_satisfiability_verified and .fp_spec.eps == "1e-6" and .fp_spec.outputs == ["d0"] and
    .optimization_verified == false and .original_run_implies_candidate_run == false' "$tmp/report"
# A zero witness fails the singleton predicate. Supplying the raw bits for
# binary64 1.0 discharges the same predicate without changing the spec.
jq '.options |= sub("d0:1 ";"d0:1..1 ")' "$contract" > "$tmp/one"
rc=0
prove --contract "$tmp/one" > "$tmp/failed" || rc=$?
[[ $rc == 1 ]]
jq -e '.verdict == "not-proved" and .pre_satisfiability_verified != true' "$tmp/failed"
jq '.witness = {simd:[[0,4607182418800017408,0]]}' "$tmp/one" > "$tmp/nonzero"
prove --contract "$tmp/nonzero" > "$tmp/pass"
jq -e '.verdict == "accept" and .pre_satisfiability_verified' "$tmp/pass"
reject() {
    local diagnostic=$1 rc=0
    shift
    prove "$@" > "$tmp/rejection" || rc=$?
    [[ $rc == 2 || $rc == 3 ]]
    jq -e --arg diagnostic "$diagnostic" '(.error | contains($diagnostic)) and .verdict != "accept"' "$tmp/rejection"
}
jq 'del(.options) | .spec={precision:"f64",absolute:"1e-6",exact_outputs:[],
    inputs:["d0:1","d1:1","d2:1"],outputs:["d0"]}' "$contract" > "$tmp/spec"
# The same fixed stack contract allows buffers on either side of entry SP.
jq '.spec.stack_disjoint={stack_bytes:16,buffers:[{register:"x0",bytes:128}]}
    | .witness={sp:4096,gpr:[[0,2048]]}' "$tmp/spec" > "$tmp/stack"
prove --contract "$tmp/stack" > "$tmp/stack-below"
jq -e '.verdict == "accept" and .fixed_contract_verified' "$tmp/stack-below"
jq '.witness.gpr=[[0,8192]]' "$tmp/stack" > "$tmp/above"
prove --contract "$tmp/above" > "$tmp/stack-above"
jq -e '.verdict == "accept" and .fixed_contract_verified' "$tmp/stack-above"
# A witness whose buffer intersects the spill cannot certify satisfiability.
jq '.witness.gpr=[[0,4088]]' "$tmp/stack" > "$tmp/overlap"
rc=0
prove --contract "$tmp/overlap" > "$tmp/stack-overlap" || rc=$?
[[ $rc == 1 ]]
jq -e '.verdict == "not-proved" and .pre_satisfiability_verified != true' "$tmp/stack-overlap"
echo 'hand_goal taut := by goal_unfold; simp_all' > "$tmp/helper.lean.in"
echo '(goal taut (lits [((.br NoCompiler.BrOp.beq (.lit 0x0#64) (.lit 0x0#64)), false)]) (proof lean helper.lean.in taut))' > "$tmp/helper.lem"
pin=$(sha256sum "$tmp/spec" | cut -d' ' -f1)
NOCOMPILER_CONTRACT_SHA256="$pin" prove --contract "$tmp/spec" --lemmas "$tmp/helper.lem" > "$tmp/structured"
jq -e '.contract_digest_matched and .hand_proof_check == "local"' "$tmp/structured"
rc=0
NOCOMPILER_CONTRACT_SHA256="$pin" prove --contract "$contract" > "$tmp/changed" || rc=$?
[[ $rc != 0 ]]
jq -e '.error | contains("NOCOMPILER_CONTRACT_SHA256")' "$tmp/changed"
jq -se '.[1].verdict == "accept" and .[0].fp_spec == .[1].fp_spec' "$tmp/report" "$tmp/structured"
# Independent verification requires an evaluator-approved contract digest.
(
    unset NOCOMPILER_CONTRACT_SHA256
    NOCOMPILER_AUDIT_HAND=1 reject 'independent verification requires trusted NOCOMPILER_CONTRACT_SHA256' --contract "$tmp/spec"
)
# A native-looking declaration does not authorize a user axiom.
cat > "$tmp/helper.lean.in" <<'EOF'
axiom forged._native.native_decide.ax_1_1 : (1 == (2 : Nat)) = true
hand_goal taut := by have h := forged._native.native_decide.ax_1_1; simp at h
EOF
rc=0
NOCOMPILER_CONTRACT_SHA256="$pin" NOCOMPILER_AUDIT_HAND=1 prove --contract "$tmp/spec" --lemmas "$tmp/helper.lem" > "$tmp/forged" || rc=$?
[[ $rc == 6 ]]
jq -e '(.error | contains("invalid_native_axiom")) and .verdict != "accept"' "$tmp/forged"
# The same declaration requires no Boolean replay when the theorem does not use it.
sed -i 's/^hand_goal taut .*/hand_goal taut := by goal_unfold; simp_all/' "$tmp/helper.lean.in"
NOCOMPILER_CONTRACT_SHA256="$pin" NOCOMPILER_AUDIT_HAND=1 \
    prove --contract "$tmp/spec" --lemmas "$tmp/helper.lem" > "$tmp/unused"
jq -e '.verdict == "accept" and .hand_proof_check == "independent"' "$tmp/unused"
jq '.spec.unroll = 4' "$tmp/spec" > "$tmp/search"
reject 'unknown field' --contract "$tmp/search"
jq '.spec.inputs[0] = "d0:1 --fp-in d3:0"' "$tmp/spec" > "$tmp/inject"
reject 'invalid operand' --contract "$tmp/inject"
reject '--pre' --contract "$contract" --pre 'x0 == 0' --pre 'x0 == 1'
reject '--pre' --contract "$contract" --pre 'x0 == 0'
reject 'conflicts' --contract "$contract" --approx 1
reject 'conflicts' --contract "$contract" --approx-rel 1
reject 'overlapping' --fp32 --approx 0 --fp-in '[x0]:1..1' --fp-in '[x0+1]:0..0' --fp-out s0
jq '.options = "--fp32 --outs none --approx 0 --fp-aout x2 --fp-trip x1:16"' "$contract" > "$tmp/array"
reject 'not declared' --contract "$tmp/array" --fp-out x4
jq '.original_sha256 = "bad"' "$contract" > "$tmp/bad"
reject 'does not match' --contract "$tmp/bad"
jq '.function = "cand"' "$contract" > "$tmp/wrong"
reject 'does not match' --contract "$tmp/wrong"

# Two input arrays produce two distinct membership cases in the witness.
neon=$(dirname "$0")/../../../benchmarks/equivalence/a64/neon
for side in l r; do
    clang --target=aarch64-none-elf -c "$neon/fp_vmap32_$side.s" -o "$tmp/$side.o"
done
ld.lld -e adds "$tmp/l.o" "$tmp/r.o" -o "$tmp/add.elf"
jq -n --arg sha "$(sha256sum "$tmp/add.elf" | cut -c1-64)" '{original_sha256:$sha,
    function:"adds", options:"--fp32 --outs none --approx 0 --fp-aout x2 --fp-trip x3:1000 --fp-array x0:1 --fp-array x1:1 --fp-trip-multiple 2"}' > "$tmp/add.contract"
"$tool" equiv prove "$tmp/add.elf:adds" "$tmp/add.elf:addd" --contract "$tmp/add.contract" \
    --fp-lanes 1:2 > "$tmp/add.report"
jq -e '.verdict == "accept" and .pre_satisfiability_verified and .positive_trip_verified' "$tmp/add.report"
# A witness restricted to zero iterations must not discharge the new obligation.
jq '.witness = {gpr:[[3,0]]}' "$tmp/add.contract" > "$tmp/zero.contract"
rc=0
"$tool" equiv prove "$tmp/add.elf:adds" "$tmp/add.elf:addd" --contract "$tmp/zero.contract" \
    --fp-lanes 1:2 > "$tmp/zero.report" || rc=$?
[[ $rc == 1 ]]
jq -e '.verdict == "not-proved" and .positive_trip_verified != true' "$tmp/zero.report"

prove --contract "$contract" --property refinement > "$tmp/refinement"
jq -e '.proof == "approx-refinement" and .property == "refinement" and .status == "proved"
    and .theorem == "RelCheck.bound_fp_refinement" and .original_run_implies_candidate_run
    and .candidate_return_verified and .termination_verified == false' "$tmp/refinement"
jq '.function="status0" | .options="--fp32 --outs x0 --fp-in s0:1 --fp-out x1 --approx 0"' "$contract" > "$tmp/status"
status_pair() {
    "$tool" equiv prove "$elf:status0" "$elf:$1" --contract "$tmp/status" "${@:2}"
}
status_pair status0 > "$tmp/statusok"
jq -e '.fp_spec.gpr == [0] and .verdict == "accept"' "$tmp/statusok"
rc=0
status_pair status1 > "$tmp/statusbad" || rc=$?
[[ $rc == 1 ]]
jq -e '.verdict == "reject" and .fp_spec.gpr == [0]' "$tmp/statusbad"
rc=0
status_pair status1 --outs "" > "$tmp/drop" || rc=$?
[[ $rc == 3 ]]
jq -e '.error | contains("matching GPR outputs")' "$tmp/drop"

# A positive trip and finite FP inputs alone do not witness a typed theorem.
examples=examples/equivalence/a64
for condition in valid alias unmapped; do
    case $condition in
        valid) cp "$examples/fp_typed_c.s" "$tmp/dot.s" ;;
        alias) sed 's/\[3,4096\]/[3,0]/' "$examples/fp_typed_c.s" > "$tmp/dot.s" ;;
        unmapped) sed 's/\[4096,4\]/[4096,3]/' "$examples/fp_typed_c.s" > "$tmp/dot.s" ;;
    esac
    rc=0
    "$tool" equiv prove "$tmp/dot.s:dotf" "$examples/fp_typed_r.s:dotf" \
        --require-typed --outs "" --approx 1e-2 > "$tmp/dot.json" || rc=$?
    if [[ $condition == valid ]]; then
        [[ $rc == 0 ]]
        jq -e '.proof == "approx-total" and .positive_trip_verified and
            .typed_pre_satisfiability_verified and .fixed_contract_verified' "$tmp/dot.json"
    else
        [[ $rc == 1 ]]
        jq -e '.verdict == "not-proved" and .pre_satisfiability_verified != true and
            .positive_trip_verified != true and .fixed_contract_verified != true' "$tmp/dot.json"
    fi
done
