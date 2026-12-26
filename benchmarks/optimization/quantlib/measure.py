#!/usr/bin/env python3
"""Paired, interleaved native AArch64 benchmark runner for QuantLib 1.45.0.
Pins execution to CPU 0 (taskset -c 0), alternates A/B and B/A order across pairs,
and reports median latency, speedup, 95% bootstrap CI, and win count.
"""
import argparse
import csv
import os
import random
import statistics
import subprocess
import time
from pathlib import Path


def run_once(bin_path: Path, lib_dir: Path, test_name: str, cpu: int) -> float:
    env = os.environ.copy()
    env["LD_LIBRARY_PATH"] = str(lib_dir)
    cmd = ["taskset", "-c", str(cpu), str(bin_path), f"--run_test={test_name}"]
    t0 = time.perf_counter()
    res = subprocess.run(cmd, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    t1 = time.perf_counter()
    if res.returncode != 0:
        raise RuntimeError(f"Benchmark {test_name} failed with code {res.returncode}")
    return (t1 - t0) * 1000.0


def bootstrap_ci(ratios: list[float], n_boot: int = 5000) -> tuple[float, float]:
    rng = random.Random(42)
    meds = []
    n = len(ratios)
    for _ in range(n_boot):
        sample = [ratios[rng.randrange(n)] for _ in range(n)]
        meds.append(statistics.median(sample))
    meds.sort()
    return meds[int(0.025 * n_boot)], meds[int(0.975 * n_boot)]


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--bin", type=Path, default=Path("/tmp/ql-work/bench/price"))
    ap.add_argument("--orig-lib", type=Path, default=Path("/tmp/ql-work/install-orig/lib"))
    ap.add_argument("--opt-lib", type=Path, default=Path("/tmp/ql-work/opt"))
    ap.add_argument("--cpu", type=int, default=0)
    ap.add_argument("--pairs", type=int, default=12)
    ap.add_argument("--repeat-pairs", type=int, default=6)
    ap.add_argument("--csv", type=Path, default=Path(__file__).resolve().parent / "results.csv")
    ap.add_argument("--raw-csv", type=Path, default=Path(__file__).resolve().parent / "raw_runs.csv")
    args = ap.parse_args()

    single_cases = [
        ("testFdmHestonAmerican", "QuantLibTests/FdmLinearOpTests/testFdmHestonAmerican", args.pairs, 1),
        ("testFdmHestonBarrier", "QuantLibTests/FdmLinearOpTests/testFdmHestonBarrier", args.pairs, 1),
        ("testFdmHestonExpress", "QuantLibTests/FdmLinearOpTests/testFdmHestonExpress", args.pairs, 1),
        ("testQmcEngines", "QuantLibTests/EuropeanOptionTests/testQmcEngines", args.pairs, 1),
        ("testMcEngines", "QuantLibTests/EuropeanOptionTests/testMcEngines", args.pairs, 1),
    ]
    repeat_cases = [
        ("profileFdm (50x)", "profileFdm", args.repeat_pairs, 50),
        ("profileQmc (100x)", "profileQmc", args.repeat_pairs, 100),
        ("profileMc (10x)", "profileMc", args.repeat_pairs, 10),
    ]

    rows = []
    raw_rows = []
    for label, test_id, n_pairs, div in single_cases + repeat_cases:
        # 1 warmup per side
        run_once(args.bin, args.orig_lib, test_id, args.cpu)
        run_once(args.bin, args.opt_lib, test_id, args.cpu)

        orig_ms = []
        opt_ms = []
        for k in range(n_pairs):
            order = "AB" if k % 2 == 0 else "BA"
            if k % 2 == 0:
                a = run_once(args.bin, args.orig_lib, test_id, args.cpu) / div
                b = run_once(args.bin, args.opt_lib, test_id, args.cpu) / div
            else:
                b = run_once(args.bin, args.opt_lib, test_id, args.cpu) / div
                a = run_once(args.bin, args.orig_lib, test_id, args.cpu) / div
            orig_ms.append(a)
            opt_ms.append(b)
            raw_rows.append({
                "benchmark": label,
                "pair": k + 1,
                "order": order,
                "divisor": div,
                "orig_ms": f"{a:.4f}",
                "opt_ms": f"{b:.4f}",
                "speedup": f"{a / b:.6f}",
            })

        ratios = [a / b for a, b in zip(orig_ms, opt_ms)]
        med_orig = statistics.median(orig_ms)
        med_opt = statistics.median(opt_ms)
        med_ratio = statistics.median(ratios)
        ci_lo, ci_hi = bootstrap_ci(ratios)
        wins = sum(1 for r in ratios if r > 1.0)
        print(
            f"{label:24s} | orig {med_orig:7.2f} ms | opt {med_opt:7.2f} ms | "
            f"speedup {med_ratio:.3f}x [{ci_lo:.3f}, {ci_hi:.3f}] | wins {wins}/{n_pairs}"
        )
        rows.append({
            "benchmark": label,
            "pairs": n_pairs,
            "orig_median_ms": f"{med_orig:.3f}",
            "opt_median_ms": f"{med_opt:.3f}",
            "speedup_median": f"{med_ratio:.4f}",
            "ci95_low": f"{ci_lo:.4f}",
            "ci95_high": f"{ci_hi:.4f}",
            "wins": f"{wins}/{n_pairs}",
        })

    with args.csv.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
    with args.raw_csv.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(raw_rows[0].keys()), lineterminator="\n")
        w.writeheader()
        w.writerows(raw_rows)
    print(f"Saved {args.csv} and {args.raw_csv}")


if __name__ == "__main__":
    main()
