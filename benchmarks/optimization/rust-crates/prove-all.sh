#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${WORK:=$HOME/work/nc-rust-fp}"
failed=0
while read -r crate variant symbol eps; do
    log="$WORK/$crate/$variant-$symbol.proof"
    rc=0
    EPS="$eps" /usr/bin/time -p ./prove.sh "$crate" "$variant" "$symbol" "$@" > "$log.log" 2>&1 || rc=$?
    printf '%s\n' "$rc" > "$log.status"
    printf '%s %s %s exit=%s\n' "$crate" "$variant" "$symbol" "$rc"
    if ((rc != 0)); then failed=1; fi
done < cases.tsv
exit "$failed"
