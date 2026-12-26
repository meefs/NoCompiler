#!/usr/bin/env python3
"""Probe certificate inference on the linked ranges. Never report a proof."""
import argparse
import json
from pathlib import Path
import subprocess

# Original half-open regions. The indirect solver has a separate shared tail.
ENDS = {
    "nc_cache_get": 0xd2d64c, "nc_tb_mult": 0xa3afac, "nc_tb_apply": 0xa3b514,
    "nc_np_apply": 0xa35be0, "nc_solve_direct": 0xa3bd74, "nc_solve_indirect": 0xa3ba64,
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, default=Path("/tmp/ql-work"))
    parser.add_argument("--cli", default="nocompiler")
    parser.add_argument("--strategy", default="path")
    parser.add_argument("--infer", choices=["lean", "rust"])
    args = parser.parse_args()
    opt = args.work / "opt"
    manifest = json.loads((opt / "manifest.json").read_text())
    lib = "libQuantLib.so.1.45.0"
    orig, patched = args.work / "install-orig/lib" / lib, opt / lib
    ranges = [("sobol", 0x9fe69c, 0x9fe7a4, 0x9fe69c, 0x9fe7a4)]
    sites = sorted(manifest["jump_sites"], key=lambda s: s["dst"])
    limits = [s["dst"] for s in sites[1:]] + [manifest["new_vaddr"] + manifest["code_size"]]
    for site, limit in zip(sites, limits, strict=True):
        name = site["name"]
        ranges.append((name, site["src"], ENDS[name], site["dst"], limit))
    output = args.work / ("probe-" + args.strategy + "-" + (args.infer or "default"))
    output.mkdir(exist_ok=True)
    for name, a, b, c, d in ranges:
        cmd = [args.cli, "equiv", "check", f"{orig}:{a:#x}:{b:#x}", f"{patched}:{c:#x}:{d:#x}",
               "--strategy", args.strategy, "--timeout", "120"]
        if args.infer:
            cmd.extend(["--infer", args.infer])
        result = subprocess.run(cmd, capture_output=True, text=True)
        if result.stderr:
            print(result.stderr, flush=True)
        report = json.loads(result.stdout)
        (output / (name + ".json")).write_text(json.dumps(report, indent=2) + "\n")
        print(name, report["status"], report.get("why", report.get("error")), flush=True)


if __name__ == "__main__":
    main()
