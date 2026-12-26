#!/usr/bin/env python3
"""Replay the four-element TbMult cut on AArch64 with GNU as and ld."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from bind import parse_pt_loads, read_words

CERT = Path(__file__).with_name("tb_mult.cert")


def wrapper(tmp, name, words):
    stem = tmp / name
    asm = [
        ".text", ".global test", "test:",
        "mov x9, #0", "mov x8, #4", "mov x0, #0", "mov x1, #32",
        *(f"add x{r}, x2, #{32 * (r - 10)}" for r in range(10, 17)),
        *(f".inst {w:#x}" for w in words),
        "ret", ".size test, .-test",
    ]
    subprocess.run(["as", "-o", stem.with_suffix(".o")], input="\n".join(asm) + "\n",
                   text=True, check=True)
    elf = stem.with_suffix(".elf")
    subprocess.run(["ld", "-Ttext=0x400000", "-e", "test", stem.with_suffix(".o"),
                    "-o", elf], check=True)
    return f"{elf}:test"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, default=Path("/tmp/ql-work"))
    parser.add_argument("--cli", default="target/release/nocompiler")
    args = parser.parse_args()
    lib = "libQuantLib.so.1.45.0"
    orig = (args.work / "install-orig/lib" / lib).read_bytes()
    opt = (args.work / "opt" / lib).read_bytes()
    scalar = read_words(orig, parse_pt_loads(orig), 0xa3af74, 0xa3afac)
    vector = read_words(opt, parse_pt_loads(opt), 0x1f002e4, 0x1f00318)
    if vector[2] != 0x6e61dc01:
        raise ValueError("expected fmul v1.2d, v0.2d, v1.2d")
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        left = wrapper(tmp, "scalar", scalar)
        for name, words in [("vector", vector), ("fadd", vector[:2] + [0x4e61d401] + vector[3:])]:
            right = wrapper(tmp, name, words)
            result = subprocess.run([args.cli, "equiv", "prove", left, right, "--strategy", "path",
                                     "--cert", CERT, "--outs", "x18,x30", "--kernel-only",
                                     "--keep", tmp / name], stdout=subprocess.PIPE, text=True)
            report = json.loads(result.stdout)
            print(name, report["status"], report.get("proof") or report.get("why"))
            if name == "vector":
                valid = (result.returncode == 0 and report["status"] == "proved" and
                         report["proof"] == "partial" and report["nodes"] == 1 and
                         report["mode"] == "kernel" and report["zone"] == 0)
            else:
                valid = (result.returncode == 1 and report["status"] == "unknown" and
                         report["verdict"] == "reject" and
                         any("invariant fails" in why for why in report.get("why", [])))
            if not valid:
                raise SystemExit(result.stdout[:1000])


if __name__ == "__main__":
    main()
