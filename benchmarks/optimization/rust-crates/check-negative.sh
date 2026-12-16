#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${WORK:=$HOME/work/nc-rust-fp}"

reject() {
    local eps=$1 crate=$2 variant=$3 symbol=$4
    local log="$WORK/$crate/$variant-$symbol.negative.log"
    local rc=0
    EPS="$eps" ./prove.sh "$crate" "$variant" "$symbol" > "$log" 2>&1 || rc=$?
    if [[ $rc != 1 ]]; then
        cat "$log" >&2
        return 1
    fi
    # Demand a computed error bound above EPS, so an unsupported instruction
    # or a broken proof run cannot pass this test.
    python3 - "$log" "$eps" <<'PY'
import json
from pathlib import Path
import sys

reports = [json.loads(line) for line in Path(sys.argv[1]).read_text().splitlines()
           if line.startswith("{")]
if not reports or reports[-1].get("verdict") != "reject" or not (
        reports[-1].get("bound", 0) > float(sys.argv[2])):
    raise SystemExit("Expected rejection with a bound above the requested tolerance")
PY
    printf '%s %s %s rejected at %s\n' "$crate" "$variant" "$symbol" "$eps"
}

reject 5e-7 statrs optimized poly16
reject 1e-8 glam f32 matvec
