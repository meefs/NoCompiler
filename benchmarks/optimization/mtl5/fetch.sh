#!/usr/bin/env bash
# Shallow clones of the pinned upstream commits into $WORK/src (read only).
set -euo pipefail
cd "$(dirname "$0")"
source ./env.sh
fetch() {
    local repo=$1 commit=$2 dir="$WORK/src/$(basename "$1")"
    if [[ ! -d $dir/.git ]]; then
        git init -q "$dir"
        git -C "$dir" remote add origin "https://github.com/$repo.git"
    fi
    if [[ $(git -C "$dir" rev-parse -q --verify HEAD 2>/dev/null) != "$commit" ]]; then
        git -C "$dir" fetch -q --depth 1 origin "$commit"
        git -C "$dir" checkout -q --detach FETCH_HEAD
    fi
    printf '%s %s\n' "$repo" "$(git -C "$dir" rev-parse HEAD)"
}
mkdir -p "$WORK/src"
fetch stillwater-sc/mtl5 "$MTL5_COMMIT"
fetch google/highway "$HIGHWAY_COMMIT"
if [[ ${ALL:-0} == 1 ]]; then
    fetch stillwater-sc/mp-blas "$MP_BLAS_COMMIT"
    fetch branes-ai/synapse "$SYNAPSE_COMMIT"
fi
