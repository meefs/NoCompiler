#!/usr/bin/env python3
"""Compare each leave-one-out build against the fully patched library."""
import argparse
import csv
import json
import statistics
import tempfile
from pathlib import Path

from bind import parse_pt_loads, sha256_bytes, vaddr_to_off
from measure import bootstrap_ci, run_once
from patch import EXPECTED_ORIG_SHA256, JUMP_SITES, SOBOL_PATCH_C48, SOBOL_PATCH_D4C


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work", type=Path, default=Path("/tmp/ql-work"))
    ap.add_argument("--cpu", type=int, default=0)
    ap.add_argument("--pairs", type=int, default=12)
    ap.add_argument("--csv", type=Path, default=Path(__file__).with_name("ablation.csv"))
    args = ap.parse_args()
    w = args.work
    binary = w / "bench/price"
    lib = "libQuantLib.so.1.45.0"
    orig = (w / "install-orig/lib" / lib).read_bytes()
    full = (w / "opt" / lib).read_bytes()
    manifest = json.loads((w / "opt/manifest.json").read_text())
    if sha256_bytes(orig) != EXPECTED_ORIG_SHA256 or sha256_bytes(full) != manifest["patched_sha256"]:
        ap.error("ELF digest mismatch")
    loads = parse_pt_loads(orig)
    cases = {name: [(pc, 4)] for name, pc in JUMP_SITES}
    cases["sobol"] = [(SOBOL_PATCH_C48, 12), (SOBOL_PATCH_D4C, 4)]
    rows = []
    for name, edits in cases.items():
        test = {
            "nc_cache_get": "QuantLibTests/EuropeanOptionTests/testMcEngines",
            "sobol": "QuantLibTests/EuropeanOptionTests/testQmcEngines",
        }.get(name, "QuantLibTests/FdmLinearOpTests/testFdmHestonExpress")
        variant = bytearray(full)
        for pc, size in edits:
            off = vaddr_to_off(loads, pc)
            variant[off:off+size] = orig[off:off+size]
        with tempfile.TemporaryDirectory(dir=w) as directory:
            minus = Path(directory)
            (minus / "libQuantLib.so.1").write_bytes(variant)
            dirs = [minus, w / "opt"]
            for d in dirs:
                run_once(binary, d, test, args.cpu)
            ratios = []
            for k in range(args.pairs):
                order = dirs if k % 2 == 0 else dirs[::-1]
                times = {d: run_once(binary, d, test, args.cpu) for d in order}
                ratios.append(times[minus] / times[w / "opt"])
            lo, hi = bootstrap_ci(ratios)
            rows.append(dict(omitted=name, benchmark=test.split("/")[-1], pairs=args.pairs,
                             minus_over_full=f"{statistics.median(ratios):.4f}",
                             ci95_low=f"{lo:.4f}", ci95_high=f"{hi:.4f}",
                             full_wins=sum(r > 1 for r in ratios)))
            print(rows[-1])
    with args.csv.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
