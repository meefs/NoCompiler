#!/usr/bin/env bash
# Run from the repository root after building QuantLib.BoundRegions.
set -euo pipefail
theorems=(
  QuantLib.boundRegions
  QuantLib.ThomasDirectEquiv.orig_direct_overwrites_scratch
  QuantLib.ThomasIndirectEquiv.orig_indirect_overwrites_scratch
)
for name in sobol cache tbMult tbApply npApply thomasDirect thomasIndirect; do
  for claim in totalRefineFunction relSim regionRefines partialEquiv condTotalRefine; do
    theorems+=("QuantLib.${name^}Equiv.${name}_$claim")
  done
done
cargo run --locked -p nocompiler-proof --example audit_library -- QuantLib.BoundRegions "${theorems[@]}"
