"""Aggregate perf script output for native and QEMU QuantLib runs."""
import argparse
import csv
import json
import re
import subprocess
from bisect import bisect_right
from collections import Counter
from functools import lru_cache
from pathlib import Path

from pricing import CASES

MMAP = re.compile(r"PERF_RECORD_MMAP2 .*?\[(0x\w+)\((0x\w+)\) @ (\w+) .*?\]: .... (/.*)")
SAMPLE = re.compile(r"\s*[0-9a-f]+ (\S+) \((.+)\)$")


@lru_cache(None)
def symbols(path):
    # The non-PIE test executable has absolute addresses. The shared objects
    # in the Linux package and sysroot have a zero-based first PT_LOAD.
    flags = [] if path.name.startswith("libQuantLib") or path.name in ("price", "profile-price") else ["-D"]
    data = subprocess.check_output(["llvm-nm", "-n", "-S", "--defined-only", *flags, path],
                                   text=True)
    addrs, functions = [], []
    for line in data.splitlines():
        parts = line.split()
        if len(parts) == 4 and parts[2] in ("T", "t", "W", "w", "i") and int(parts[1], 16):
            addrs.append(int(parts[0], 16))
            functions.append((int(parts[1], 16), parts[3].split("@")[0]))
    return addrs, functions


def resolve(maps, pc):
    for start, end, image in maps:
        if start <= pc < end:
            addrs, functions = symbols(image)
            addr = pc if image.name == "price" else pc - start
            i = bisect_right(addrs, addr) - 1
            if i >= 0 and addr < addrs[i] + functions[i][0]:
                return image.name, functions[i][1]
            return image.name, "[unknown]"
    return "[guest]", "[unmapped]"


def guest(path, offsets):
    counts, maps = Counter(), []
    for line in path.read_text().splitlines():
        mapping = MMAP.match(line)
        if mapping:
            start, length, offset, image = mapping.groups()
            start = int(start, 16)
            if Path(image).name == "price" or (
                    offset == "0" and Path(image).name.startswith(("lib", "ld-linux"))):
                maps.append((start, start + int(length, 16), Path(image)))
        elif match := SAMPLE.fullmatch(line):
            name, dso = match.groups()
            if name.startswith("guest-0x"):
                pc = int(name[6:], 16)
                image, function = resolve(maps, pc)
                counts[image, function] += 1
                if image.startswith("libQuantLib"):
                    base = next(start for start, _, file in maps if file.name == image)
                    offsets[pc - base] += 1
            else:
                counts["host", Path(dso).name] += 1
    if not any(image.startswith("libQuantLib") for image, _ in counts):
        raise ValueError(f"missing guest symbols in {path}")
    return counts


def source_lines(path, prefix):
    # Use the symbol start plus perf's offset, independent of ASLR.
    locations = {}
    local = None
    pcs = Counter()
    for line in path.read_text().splitlines():
        match = SAMPLE.fullmatch(line)
        if not match or not match[1].startswith(prefix):
            continue
        symbol, _, offset = match[1].partition("+0x")
        if symbol not in locations:
            image = Path(match[2])
            if local and local.name != image.name:
                raise ValueError(f"multiple images for {prefix}")
            local = path.parent / ("ql" if image.name.startswith("libQuantLib") else "") / image.name
            addrs, functions = symbols(local)
            locations[symbol] = next(a for a, (_, fn) in zip(addrs, functions) if fn == symbol)
        pcs[locations[symbol] + int(offset or "0", 16)] += 1
    if local is None or not pcs:
        raise ValueError(f"no samples in {prefix}")
    output = subprocess.check_output(["llvm-addr2line", "-e", local], text=True,
                                     input="".join(f"{pc:#x}\n" for pc in pcs))
    lines = Counter()
    if len(output.splitlines()) != len(pcs):
        raise ValueError(f"incomplete source locations for {prefix}")
    for count, line in zip(pcs.values(), output.splitlines()):
        lines[Path(line).name] += count
    return lines


def native(path):
    counts = Counter()
    for line in path.read_text().splitlines():
        if match := SAMPLE.fullmatch(line):
            name, image = match.groups()
            counts[Path(image).name, name.split("+0x")[0]] += 1
    return counts


def edit_hits(folder, offsets):
    manifest = json.loads((folder.parent / "dist/proofs/manifest.json").read_text())
    lib = folder.parent / "original/lib/libQuantLib.so.1.45.0"
    addrs, functions = symbols(lib)
    locations = {fn: addr for addr, (_, fn) in zip(addrs, functions)}
    result = {}
    for edit in manifest["libraries"][lib.name]["edits"]:
        name = edit["symbol"]
        start = locations[name] + edit["edit_offset"]
        length = len(bytes.fromhex(edit["original"]))
        result[name] = sum(offsets[pc] for pc in range(start, start + length, 4))
    return result


def report(writer, case, mode, counts, edits):
    total = sum(counts.values())
    mapped = total - sum(n for (image, _), n in counts.items() if image == "host")
    if not mapped:
        raise ValueError(f"no samples for {case}")
    top = [(key, n) for i, (key, n) in enumerate(counts.most_common())
           if i < 15 or "UniformRng5twist" in key[1] or "SobolRsg17nextInt" in key[1]]
    names = subprocess.check_output(["c++filt"], text=True,
                                    input="".join(name + "\n" for (_, name), _ in top))
    for ((image, raw), count), name in zip(top, names.splitlines()):
        share = "" if image == "host" else f"{100*count/mapped:.2f}"
        writer.writerow([case, mode, total, mapped, image, count, f"{100*count/total:.2f}", share, edits.get(raw, ""), name])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("qemu", type=Path)
    parser.add_argument("native", type=Path)
    parser.add_argument("csv", type=Path)
    args = parser.parse_args()
    with args.csv.open("w", newline="") as dest:
        writer = csv.writer(dest, lineterminator="\n")
        writer.writerow(["test", "mode", "total", "non_host", "image", "samples",
                         "pct_total", "pct_non_host", "edit_hits", "symbol"])
        for case, suffix in zip(CASES, ["Fdm", "Mc", "Qmc"]):
            offsets = Counter()
            runs = [guest(args.qemu / f"{case}-{i}.txt", offsets) for i in (1, 2, 3)]
            report(writer, case, "qemu", sum(runs, Counter()), edit_hits(args.qemu, offsets))
            path = args.native / f"profile{suffix}.txt"
            report(writer, case, "native", native(path), {})
            prefix = ("_ZNK8QuantLib18TripleBandLinearOp15solve_splitting" if suffix == "Fdm"
                      else "_ZNK8QuantLib20InverseCumulativeRsg")
            print(case, source_lines(path, prefix).most_common(12))
