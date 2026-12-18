#!/usr/bin/env bash
# The typed checker's results as hints to Rust inference (docs/typed/relational.md, "Typed hints"):
# for each pair in tests/typed-hints, `cert infer` with the typed exports (`--left-typed`,
# `--right-typed`, the entry states drawn to meet the signatures) proposes a certificate; the
# pairs marked NEEDS produce a sampled divergence without them. Run the Rust proposer with the
# Lean checker and replay the resulting certificate. Budget per call: REL_CASE_SECS (default 60).
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
REL=$ROOT/target/release/nocompiler-rel
TY=$ROOT/target/release/nocompiler-typed
(cd "$ROOT" && cargo build --release -q -p nocompiler-rel -p nocompiler-typed) || exit 2
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
CASE=${REL_CASE_SECS:-60}
D=$ROOT/crates/nocompiler-rel/tests/typed-hints
ok=0
bad=0
fail() { bad=$((bad + 1)); echo "FAIL $*"; }

# NAME LEFT RIGHT NEEDS(1: rejected untyped) [RATIO: the loop ratio the trip counts predict]
pair() {
    local name=$1 l=$2 r=$3 needs=$4 ratio=${5:-} sides=() specs=()
    for s in L:"$l" R:"$r"; do
        local tag=${s%%:*} f=${s#*:}
        local fn
        fn=$(basename "$f" .s)
        local spec
        if ! spec=$("$REL" dev link "$D/$f" "$TMP" "$name$tag" 2> "$TMP/err"); then
            fail "$name: link $f: $(tail -1 "$TMP/err")"; return
        fi
        if ! "$TY" check "$TMP/$name$tag.s" --image "$TMP/$name$tag.elf" \
            --export-json "$TMP/$name$tag.json" > "$TMP/err" 2>&1; then
            fail "$name: typed check $f: $(tail -1 "$TMP/err")"; return
        fi
        sides+=("$spec")
        specs+=("$TMP/$name$tag.json:$fn")
    done
    local base=(cert infer --left "${sides[0]}" --right "${sides[1]}" --zone 0 --no-buffer-facts)
    if ! REL_DEBUG=1 timeout "$CASE" "$REL" "${base[@]}" --json --left-typed "${specs[0]}" \
        --right-typed "${specs[1]}" > "$TMP/typed" 2> "$TMP/err"; then
        fail "$name: no candidate with the typed exports: $(grep -v '^[a-z]' "$TMP/err" | tail -1)"
        return
    fi
    if [ -n "$ratio" ] && ! grep -q "^typed ratio hints .*, $ratio)" "$TMP/err"; then
        fail "$name: trip counts do not predict $ratio: $(grep '^typed ratio' "$TMP/err")"; return
    fi
    if ! jq -e '.status == "candidates" and (.candidates | length > 0)' "$TMP/typed" > /dev/null; then
        fail "$name: missing typed certificate in inference report"
        return
    fi
    local proving=(prove "$D/$l" "$D/$r" --strategy path)
    if ! timeout "$CASE" "$REL" "${proving[@]}" --infer rust --keep "$TMP/$name-proof" \
        > "$TMP/proof" 2> "$TMP/err" ||
        ! jq -e '.status == "proved" and .property == "equivalence" and .typed == true and
            .proof == "total" and .inference == "rust"' "$TMP/proof" > /dev/null; then
        fail "$name: Rust inference did not prove typed equivalence"
        jq -c '{status, property, typed, inference, proof, error, why}' "$TMP/proof"
        return
    fi
    local checked
    if ! checked=$(jq -er '.cert_text | strings' "$TMP/proof") ||
        ! timeout "$CASE" "$REL" "${proving[@]}" --cert "$checked" --keep "$TMP/$name-replay" \
        > "$TMP/replay" 2> "$TMP/err" ||
        ! jq -e '.status == "proved" and .property == "equivalence" and .typed == true and
            .proof == "total"' "$TMP/replay" > /dev/null; then
        fail "$name: the resulting certificate did not replay"
        test ! -s "$TMP/replay" || jq -c '{status, property, typed, proof, error, why}' "$TMP/replay"
        return
    fi
    if [ "$needs" = 1 ]; then
        local exit_code=0
        timeout "$CASE" "$REL" "${base[@]}" --json > "$TMP/untyped" 2> "$TMP/err" || exit_code=$?
        if [ "$exit_code" != 1 ] ||
            ! jq -e '.status == "sampled-divergence" and .candidates == [] and
                (.sampled_divergence != null)' "$TMP/untyped" > /dev/null; then
            fail "$name: expected sampled divergence without typed hints (exit $exit_code): $(cat "$TMP/untyped" "$TMP/err")"
            return
        fi
    fi
    ok=$((ok + 1))
}

pair sumrel sumrel_l.s sumrel_r.s 1
pair unroll unroll_l.s unroll_r.s 0 "2, 1"

echo "typed-hints: $ok ok, $bad failed"
[ $bad = 0 ]
