"""Pairwise Heston American timings of the original and cached shared libraries."""
import csv
import os
import re
from pathlib import Path
from statistics import median
import subprocess
import sys


def run(arch, root, out, native, exp, cpu):
    if arch in ("native", "single"):
        original = native / "ql"
        runner = [native / "profile-price"]
        test = "profileFdm"
        repeats = 50
        if arch == "single":
            runner = [exp / "native/price"]
            test = "QuantLibTests/FdmLinearOpTests/testFdmHestonAmerican"
            repeats = 1
    else:
        original = out / "original/lib"
        runner = ["qemu-aarch64-static", "-L", root]
        test = "QuantLibTests/FdmLinearOpTests/testFdmHestonAmerican"
        repeats = 1

    ratios = []
    with (exp / (arch + ".csv")).open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["pair", "first", "repeats", "original_us", "cached_us"])
        for pair in range(13):
            elapsed = {}
            for variant in (("original", "cached") if pair % 2 else ("cached", "original")):
                lib = original if variant == "original" else exp / ("native" if arch == "single" else arch)
                if not (lib / "libQuantLib.so.1").is_file():
                    raise FileNotFoundError(lib)
                cmd = ["taskset", "-c", cpu, *runner]
                env = os.environ.copy()
                if arch != "arm":
                    env["LD_LIBRARY_PATH"] = str(lib)
                else:
                    cmd += ["-E", f"LD_LIBRARY_PATH={lib}", out / "tests/price"]
                cmd += ["--run_test=" + test, "--log_level=test_suite", "--color_output=no",
                        "--report_level=short"]
                p = subprocess.run(cmd, env=env, text=True, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT)
                times = re.findall(r'Leaving test case ".*?"; testing time: (\d+)us', p.stdout)
                if p.returncode or len(times) != 1 or "has passed" not in p.stdout:
                    raise RuntimeError(p.stdout)
                elapsed[variant] = int(times[0])
            writer.writerow([pair, next(iter(elapsed)), repeats, elapsed["original"], elapsed["cached"]])
            f.flush()
            if pair:
                ratios.append(elapsed["original"] / elapsed["cached"])
    print(arch, median(ratios), sorted(ratios)[2], sorted(ratios)[-3])


if __name__ == "__main__":
    if sys.argv[1] not in ("arm", "native", "single"):
        raise ValueError("expected arm, native or single")
    run(sys.argv[1], *(Path(p).resolve() for p in sys.argv[2:6]), sys.argv[6])
