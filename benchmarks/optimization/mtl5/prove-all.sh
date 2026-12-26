#!/usr/bin/env bash
# Prove every (variant, kernel) pair (SYMBOLS: only those kernels); log, report and exit status
# under $WORK/VARIANT/.
set -euo pipefail
cd "$(dirname "$0")"
source ./env.sh
failed=0
for variant in $VARIANTS; do
    for symbol in $(kernels "$variant"); do
        if [[ -n ${SYMBOLS:-} && " $SYMBOLS " != *" $symbol "* ]]; then continue; fi
        log="$WORK/$variant/$symbol.prove"
        rc=0
        /usr/bin/time -p ./prove.sh "$variant" "$symbol" "$@" > "$log.log" 2>&1 || rc=$?
        printf '%s\n' "$rc" > "$log.status"
        printf '%s %s exit=%s %s\n' "$variant" "$symbol" "$rc" "$(grep '^real' "$log.log" || true)"
        if ((rc != 0)); then failed=1; fi
    done
done
exit "$failed"
