"""Compare the original and packaged QuantLib shared libraries under QEMU."""
import argparse
import csv
import hashlib
import json
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from statistics import median

CASES = {
    "testFdmHestonAmerican": "FdmLinearOpTests",
    "testMcEngines": "EuropeanOptionTests",
    "testQmcEngines": "EuropeanOptionTests",
}
PAIRS = 12
FIELDS = ("test", "cpu", "pair", "first", "original_us", "dist_us")


def build(ql, root, out):
    tests = out / "tests"
    dist = out / "dist"
    shared = "libQuantLib.so.1.45.0"
    info = json.loads((dist / "proofs/manifest.json").read_text())["libraries"][shared]
    for variant, key in [("original", "original_sha256"), ("dist", "sha256")]:
        library = out / variant / "lib/libQuantLib.so.1"
        if hashlib.sha256(library.read_bytes()).hexdigest() != info[key]:
            raise ValueError(f"unexpected library {library}")
    cxx = ["clang++", "--target=aarch64-linux-gnu", f"--sysroot={root}",
           f"--gcc-toolchain={root}/usr", "-std=c++17", "-O2", "-I../dist/include"]
    subprocess.run([*cxx, "-c", ql / "test-suite/europeanoption.cpp"], cwd=tests, check=True)
    # Reuse the Boost.Test runner and upstream units built by test.sh.
    subprocess.run([*cxx, "-fuse-ld=lld", "tests.o", "utilities.o", "europeanoption.o",
                    "fdmlinearop.o", "../dist/lib/libQuantLib.so", "-o", "price"],
                   cwd=tests, check=True)


def measure(root, out, case, cpu):
    rows = []
    for pair in range(PAIRS + 1):
        order = ("original", "dist") if pair % 2 else ("dist", "original")
        row = dict(test=case, cpu=cpu, pair=pair, first=order[0])
        for variant in order:
            cmd = ["taskset", "-c", str(cpu), "qemu-aarch64-static", "-L", root,
                   "-E", f"LD_LIBRARY_PATH={out}/{variant}/lib", "tests/price",
                   f"--run_test=QuantLibTests/{CASES[case]}/{case}",
                   "--log_level=test_suite", "--color_output=no", "--report_level=short"]
            result = subprocess.run(cmd, cwd=out, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            times = re.findall(rf'Leaving test case "{case}"; testing time: (\d+)us', result.stdout)
            if result.returncode or len(times) != 1 or "has passed" not in result.stdout:
                raise RuntimeError(result.stdout)
            row[variant + "_us"] = int(times[0])
        rows.append(row)
    return rows


def summarize(path):
    with path.open() as src:
        rows = list(csv.DictReader(src))
    if not rows:
        raise ValueError("no samples")
    for case, cpu in dict.fromkeys((r["test"], r["cpu"]) for r in rows):
        sample = [r for r in rows if r["test"] == case and r["cpu"] == cpu
                  and int(r["pair"]) > 0]
        if sorted(int(r["pair"]) for r in sample) != list(range(1, PAIRS + 1)):
            raise ValueError(f"incomplete data for {case}")
        before = [int(r["original_us"]) for r in sample]
        after = [int(r["dist_us"]) for r in sample]
        ratios = sorted(a / b for a, b in zip(before, after))
        # 3rd and 10th order statistics for 12 independent continuous pairs.
        print(f"{case} (CPU {cpu}): {median(before)/1000:.2f} -> {median(after)/1000:.2f} ms, "
              f"paired median {median(ratios):.4f}x "
              f"[{ratios[2]:.4f}, {ratios[-3]:.4f}], "
              f"{sum(r > 1 for r in ratios)}/{PAIRS} faster")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", type=Path)
    parser.add_argument("--run", nargs=3, metavar=("QUANTLIB", "SYSROOT", "OUT"), type=Path)
    parser.add_argument("--cpus", nargs=3, type=int, default=[4, 6, 8])
    parser.add_argument("--only", choices=CASES, help="run just this test on its assigned CPU")
    args = parser.parse_args()
    if args.run:
        source, sysroot, output = (p.resolve() for p in args.run)
        build(source, sysroot, output)
        with ThreadPoolExecutor(max_workers=3) as pool:
            jobs = [pool.submit(measure, sysroot, output, test, core)
                    for test, core in zip(CASES, args.cpus) if not args.only or test == args.only]
            results = [job.result() for job in jobs]
        with args.csv.open("w", newline="") as dest:
            writer = csv.DictWriter(dest, FIELDS, lineterminator="\n")
            writer.writeheader()
            for result in results:
                writer.writerows(result)
    summarize(args.csv)
