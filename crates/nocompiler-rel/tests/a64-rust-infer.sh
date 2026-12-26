#!/usr/bin/env bash
# Run with a built nocompiler and a built Lean project.
# Usage: crates/nocompiler-rel/tests/a64-rust-infer.sh /path/to/nocompiler
set -euo pipefail
bin=$(realpath "${1:-target/release/nocompiler}")
root=$(cd "$(dirname "$0")/../../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export REL_MEM=${REL_MEM:-4G} REL_TIMEOUT=${REL_TIMEOUT:-60}
cd "$root"
# NOCOMPILER_REL_PART=smoke (CI job rel-smoke): a loop pair proved by the default (Rust)
# proposers, a stack-zone certificate, a cut-free FP pair and a rejected FP pair; full (the
# default, rel-extended) runs every case.
part=${NOCOMPILER_REL_PART:-full}
smoke=" pair-default spill-rust fp-path wrong-fp "

run() {
    local name=$1 expected=$2 assertion=$3
    shift 3
    if [[ $part == smoke && $smoke != *" $name "* ]]; then return 0; fi
    local rc=0
    local route=(--strategy path)
    if [[ $name == dag-* ]]; then
        route=()
    fi
    /usr/bin/time -f '%e' -o "$tmp/$name.time" "$bin" equiv prove "$@" \
        "${route[@]}" --kernel-only --keep "$tmp/$name" >"$tmp/$name.json" || rc=$?
    if [[ $rc != "$expected" ]] || ! jq -e "$assertion" "$tmp/$name.json" >/dev/null; then
        cat "$tmp/$name.json" >&2
        return 1
    fi
    jq --arg case "$name" --arg wall "$(tail -1 "$tmp/$name.time")" \
        '{case: $case, wall_seconds: ($wall | tonumber), status, proof, inference,
          candidates, inference_failure, buffer_pre_seconds, search_seconds: .search.seconds, propose_seconds, lean_search_seconds, infer_seconds, kernel_seconds}' \
        "$tmp/$name.json"
}

a64=examples/equivalence/a64
neon=benchmarks/equivalence/a64/neon
proved='.status == "proved" and .mode == "kernel"'
rust_loop="$proved and .inference == \"rust\" and .nodes > 0 and .candidates > 0"
# the default (no --infer) is the Rust proposers
run pair-default 0 "$rust_loop" \
    "$a64/pair_sum.s:sumL" "$a64/pair_sum.s:sumR" --target aarch64
run pair-lean 0 "$proved and .inference == \"lean\"" \
    "$a64/pair_sum.s:sumL" "$a64/pair_sum.s:sumR" --target aarch64 --infer lean
run spill-rust 0 "$rust_loop and .zone == 16" \
    "$a64/pair_spill.s:spill" "$a64/pair_spill.s:reg" --target aarch64 --infer rust --pre '16 <=u sp'
rg -q '^  slot L sp - 16 8 =' "$tmp/spill-rust/cert.txt"
run spill-lean 0 "$proved and .inference == \"lean\"" \
    "$a64/pair_spill.s:spill" "$a64/pair_spill.s:reg" --target aarch64 --infer lean --pre '16 <=u sp'
cat >"$tmp/cases.s" <<'ASM'
.text
.globl leaf
leaf:
    add x0, x0, #1
    ret
.size leaf, .-leaf

.globl stack_read
stack_read:
    ldr x0, [sp]
    ret
.size stack_read, .-stack_read

.globl spin
spin:
    b spin
.size spin, .-spin

.globl crc_loop
crc_loop:
    crc32cx w0, w0, x1
    b crc_loop
.size crc_loop, .-crc_loop

.globl unseeded_loop
unseeded_loop:
    ldr x0, [sp]
    cbnz x0, unseeded_loop
    ret
.size unseeded_loop, .-unseeded_loop

.globl count_up
count_up:
    mov x1, #2
1:
    add x0, x0, #1
    subs x1, x1, #1
    b.ne 1b
    ret
.size count_up, .-count_up

.globl count_down
count_down:
    mov x1, #2
1:
    sub x0, x0, #1
    subs x1, x1, #1
    b.ne 1b
    ret
.size count_down, .-count_down
ASM

# The FP expression must survive a register rename and a loop cut. Require
# symbolic discovery, so a fallback to sampling cannot mask a stuck FP step.
for reg in d0 d3; do
    cat >"$tmp/square-$reg.s" <<ASM
.text
.globl square
square:
    cbz x2, 2f
1:
    ldr $reg, [x0]
    fmul $reg, $reg, $reg
    str $reg, [x1]
    add x0, x0, #8
    add x1, x1, #8
    subs x2, x2, #1
    b.ne 1b
2:
    ret
.size square, .-square
ASM
done
run fp-loop 0 "$rust_loop and .search.found" \
    "$tmp/square-d0.s:square" "$tmp/square-d3.s:square" --target aarch64 --infer rust

leaf="$tmp/cases.s:leaf"
spin="$tmp/cases.s:spin"
# (an instruction without an integer lift: the sampler runs complete vector lifts)
crc_loop="$tmp/cases.s:crc_loop"
unseeded_loop="$tmp/cases.s:unseeded_loop"
# (the DAG checker takes no certificate: --infer does not reach it)
run dag-rust 0 "$proved and .checker == \"dag\" and .inference == null" \
    "$leaf" "$leaf" --target aarch64 --infer rust
cut_free="$proved and .inference == \"rust\" and .candidates == 1 and .nodes == 0"
run leaf-path 0 "$cut_free and .dag_seconds == null" \
    "$leaf" "$leaf" --target aarch64 --infer rust
# The sampler seeds below sp, so a read at sp would yield no usable pairs.
run stack-read-path 0 "$cut_free" \
    "$tmp/cases.s:stack_read" "$tmp/cases.s:stack_read" --target aarch64 --infer rust
run fp-path 0 "$cut_free" \
    "$neon/fp_O2.s:axpy3" "$neon/fp_a53.s:axpy3" --target aarch64 --infer rust --outs ''
run permute-path 0 "$cut_free" \
    "$neon/permute.s:perm_zip" "$neon/permute.s:perm_ext" --target aarch64 --infer rust
run ld1-lane-path 0 "$cut_free" \
    "$neon/ld1lane.s:lane_ld1" "$neon/ld1lane.s:lane_ins" --target aarch64 --infer rust

failure='.status == "unknown" and .verdict == "reject" and .inference == "rust"
    and .candidates == 0 and .infer_seconds == null and (.inference_failure.message | length > 0)'
run different-loops 1 "$failure and .inference_failure.code == \"different_loop_structures\"" \
    "$leaf" "$spin" --target aarch64 --infer rust
run unsupported-sampling 1 "$failure and .inference_failure.code == \"unsupported_sampling\"" \
    "$crc_loop" "$crc_loop" --target aarch64 --infer rust
# the ported search proves the never-returning loop partially equivalent to itself before the
# sampling proposer runs out of fuel
run sampling-fuel 0 "$proved and .search.found" \
    "$spin" "$spin" --target aarch64 --infer rust

run sampled-disagreement 1 "$failure and .inference_failure.code == \"insufficient_usable_samples\" and (has(\"counterexample\") | not)" \
    "$tmp/cases.s:count_up" "$tmp/cases.s:count_down" --target aarch64 --infer rust

reject='.status == "unknown" and .verdict == "reject" and .candidates == 1 and .inference == "rust"
    and .inference_failure == null and (.why | length > 0)'
# The typed observation includes x0 even with an empty explicit observation.
run wrong-typed 1 "$reject" \
    "$a64/const1.s:cst" "$a64/const2.s:cst" --target aarch64 --infer rust --outs ''
# The default (no --infer) is the Rust proposers only (the ported search, then the sampling
# candidates), no Lean search under check: the next two cases are the default's.
run insufficient-samples 1 "$failure and .inference_failure.code == \"insufficient_usable_samples\"" \
    "$unseeded_loop" "$unseeded_loop" --target aarch64
run wrong-fp 1 "$reject" \
    "$neon/fp_swap.s:axpy3" "$neon/fp_O2.s:axpy3" --target aarch64 --outs ''
run wrong-permute 1 "$reject" \
    "$neon/permute.s:perm_zip" "$neon/permute.s:perm_wrong" --target aarch64 --infer rust
run wrong-ld1-lane 1 "$reject" \
    "$neon/ld1lane.s:lane_ld1" "$neon/ld1lane.s:lane_wrong" --target aarch64 --infer rust
run rv64-default 0 "$proved and .candidates > 0" \
    examples/equivalence/sum.s:sum examples/equivalence/sum_endptr.s:sum_endptr --target riscv64
