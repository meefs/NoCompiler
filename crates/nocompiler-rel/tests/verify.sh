#!/usr/bin/env bash
# Replacement proof regressions. Build Lean (lake build NoCompiler) before running.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
if [[ -z ${NOCOMPILER_VERIFY_BIN:-} ]]; then
    cargo build --locked --release -p nocompiler-cli
fi
bin=${NOCOMPILER_VERIFY_BIN:-${CARGO_TARGET_DIR:-$root/target}/release/nocompiler}
export REL_MEM=${REL_MEM:-4G}
export REL_TIMEOUT=${REL_TIMEOUT:-120}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
# NOCOMPILER_REL_PART (CI: jobs rel-smoke, proof-integrity, rel-extended): smoke proves the RV64
# loop pair, integrity rejects an ELF changed after loading, full (the default) runs every case.
# The rejections of sorry, custom and native axioms are the shared audit's
# (crates/nocompiler-rel/tests/proof_audit.rs).
part=${NOCOMPILER_REL_PART:-full}
case $part in smoke | integrity | full) ;; *) echo "unknown part $part" >&2; exit 2 ;; esac
declare -A parts=([sum-endptr]=smoke [changed-elf]=integrity)

cat > "$tmp/original.s" <<'ASM'
#: fn identity [n]
#:   in a0: int(n)
#:   where 0 ≤ n
#:   out a1: int
#:   stack 0
    .text
    .globl identity
    .type identity,@function
identity:
    mv a1, a0
    nop
    ret
    .size identity, .-identity
ASM
sed '/#:.*where /d' "$tmp/original.s" > "$tmp/weaker.s"
sed 's/0 ≤ n/1 ≤ n/' "$tmp/original.s" > "$tmp/stronger.s"

run() {
    local name=$1 expect_code=$2 expect_status=$3
    shift 3
    if [[ $part != full && ${parts[$name]:-} != "$part" ]]; then
        verdict=skipped
        return 0
    fi
    local rc=0 json
    json=$("$bin" equiv prove "$@" --scope region --keep "$tmp/$name") || rc=$?
    if [[ $rc != "$expect_code" ]] ||
        ! jq -e --arg status "$expect_status" '.status == $status' <<< "$json" >/dev/null; then
        echo "FAIL $name (exit $rc): $json" >&2
        exit 1
    fi
    if [[ $rc == 0 ]]; then
        jq -e '.theorem == "RelCheck.verified_replacement" and .mode == "kernel"
            and (.axioms - ["Classical.choice", "propext", "Quot.sound"] | length == 0)' <<< "$json" >/dev/null
        local side elf hash
        for side in original replacement; do
            elf=$(jq -r --arg side "$side" '.images[$side].path' <<< "$json")
            hash=$(sha256sum "$elf")
            jq -e --arg side "$side" --arg hash "${hash%% *}" '.images[$side].sha256 == $hash' <<< "$json" >/dev/null
        done
    else
        jq -e 'has("theorem") | not' <<< "$json" >/dev/null
    fi
    verdict=$json
    echo "ok $name"
}

# a check of the last case's verdict (none when the part skipped it)
after() { [[ $verdict == skipped ]] || jq -e "$1" <<< "$verdict" >/dev/null; }
o="$tmp/original.s"
run same 0 proved "$o" "$o"
after '.observations == {"registers":[10,11],"stack_bytes":0}'
run weaker 0 proved "$o" "$tmp/weaker.s"
run sum-endptr 0 proved examples/equivalence/sum.s examples/equivalence/sum_endptr.s
# The dropped nop and the rejections (changed registers or contract, size, partial,
# non-terminating, wrong sum, AArch64) are negatives cases (tests/regression/negative/cases.toml);
# this one also checks pre_weaker.
run stronger 1 not-established "$o" "$tmp/stronger.s"
after '.pre_weaker == false'

# Run Lean with a missing or misdirected audit, a sorry dependency,
# or an ELF mutation after its words have already been captured.
export VERIFY_REAL_LAKE
VERIFY_REAL_LAKE=$(command -v lake)
mkdir "$tmp/bin"
cat > "$tmp/bin/lake" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
for file; do
    [[ $file == */Stage2.lean ]] || continue
    case "$VERIFY_TEST_MUTATION" in
        missing)
            sed -i 's/^  IO.println ("NOCOMPILER_AXIOMS " ++ report.compress)$/  pure ()/' "$file"
            ;;
        wrong)
            sed -i 's/let name := `RelCheck.verified_replacement/let name := `RelCheck.replacement_pre/' "$file"
            ;;
        sorry)
            sed -i 's/^    theorem replacement_pre : .*$/    theorem replacement_pre : sigWeaker fnL.sig fnR.sig = true := by sorry/' "$file"
            ;;
        elf)
            printf 'changed after loading' >> "${file%/*}/right.elf"
            ;;
    esac
done
exec "$VERIFY_REAL_LAKE" "$@"
SH
chmod +x "$tmp/bin/lake"
export PATH="$tmp/bin:$PATH"
export VERIFY_TEST_MUTATION=missing
run missing-audit 1 not-established "$o" "$o"
after '.error == "no axiom audit for the replacement theorem" and (has("axioms") | not)'
export VERIFY_TEST_MUTATION=wrong
run wrong-audit-target 1 not-established "$o" "$o"
after '.error == "no axiom audit for the replacement theorem" and (has("axioms") | not)'
export VERIFY_TEST_MUTATION=sorry
run sorry 1 not-established "$o" "$o"
after '.axioms | index("sorryAx") != null'
export VERIFY_TEST_MUTATION=elf
run changed-elf 6 tool-error "$o" "$o"
after '.error | contains("linked image changed during verification")'
