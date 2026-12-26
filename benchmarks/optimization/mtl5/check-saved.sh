#!/usr/bin/env bash
# Replay the exact candidate and entry contract emitted by equiv prove.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
dir=$(cd "${1:?expected proof directory}" && pwd)
cd "$here/../../../lean"
{
    echo 'import NoCompiler.ISA.AArch64.Rel.ExactVec'
    sed '/^theorem rel_ok /,$d' "$dir/Stage2.lean"
    cat "$here/SavedD.lean.inc"
} > "$dir/SavedD.lean"
lake --log-level=error lean "$dir/SavedD.lean"
