#!/usr/bin/env python3
"""Executed instructions and llvm-mca cycle estimates under QEMU user mode.

QEMU runs the guest program with one instruction per translation block
(`-one-insn-per-tb -d in_asm,exec,nochain`). The log gives every executed guest
PC and its encoding, and the executed instructions of the measured region form
its dynamic trace (loop iterations unrolled, branches to placed code included).
The trace is disassembled with llvm-mc and given to llvm-mca as one block.

  mca.py kernel ONCE LIBRARY SYMBOL [KP]
                                      one call of a kernel (harness/once.c), from its
                                      entry to its return, repeated back to back
                                      (100 iterations) and once (cold); KP: the panel
                                      depth of mtl5_quad_i8i32
  mca.py gemm BACKENDS DIR SYMBOL N PATH...
                                      one GEMM of harness/backends.cpp's path PATH
                                      between its two mtl5_bench_mark calls, once
  mca.py prefill PREFILL DIR SHAPE PATH...
                                      the same for harness/prefill.cpp's path PATH at
                                      SHAPE (MxKxN)

Branches are taken as predicted and every access as an L1 hit (llvm-mca's model).
A GEMM trace longer than MCA_MAX instructions (default 600,000) is counted but not
kept, and not given to llvm-mca.
"""
import argparse
import os
import re
import shlex
import subprocess

PC = re.compile(r"^0x([0-9a-f]+):")
OBJD = re.compile(r"^OBJD-T: ([0-9a-f]+)")
EXEC = re.compile(r"^Trace \d+: 0x[0-9a-f]+ \[[0-9a-f]+/([0-9a-f]+)/")
RET = "c0035fd6"  # ret, as the bytes in memory


def runner():
    # Without address randomization, so that two runs load the code at the same addresses.
    return ["setarch", "-R"] + shlex.split(os.environ.get("RUNNER") or "qemu-aarch64-static")


def address(argv, env=None):
    """The first word the program prints: the address of the function that bounds the region."""
    out = subprocess.run(runner() + argv, check=True, capture_output=True, text=True, env=env).stdout
    return int(out.split()[0], 16)


def trace(argv, start, stop, env=None, keep=None):
    """The number of instructions executed from the first execution of `start` through the
    first later instruction for which `stop(pc, encoding)` holds, and their encodings (the
    first `keep` of them; all without `keep`).

    The QEMU log is read from a pipe as it is written; only the region is kept. QEMU user
    mode, run without address randomization, loads the program at the same addresses on
    every run, which is checked.
    """
    proc = subprocess.Popen(runner() + ["-one-insn-per-tb", "-d", "in_asm,exec,nochain"] + argv,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env)
    code, words, count, pc, inside, done = {}, [], 0, None, False, False
    for line in proc.stderr:
        if done:
            continue
        if line.startswith("Trace "):
            # Most lines: one per executed instruction.
            at = int(line.split("/", 2)[1], 16)
            if inside:
                count += 1
                if keep is None or count <= keep:
                    words.append(code[at])
                done = stop(at, code[at])
            elif at == start:
                inside, count = True, 1
                words.append(code[at])
        elif m := PC.match(line):
            pc = int(m.group(1), 16)
        elif (m := OBJD.match(line)) and pc is not None:
            code[pc], pc = m.group(1), None
    out = proc.stdout.read()
    if proc.wait() != 0 or int(out.split()[0], 16) != start or not done:
        raise SystemExit(f"trace of {argv} failed")
    return count, words


def mca(words, mcpu, iterations):
    hexes = " ".join(f"0x{w[i:i + 2]}" for w in words for i in range(0, 8, 2))
    asm = subprocess.run(["llvm-mc", "--disassemble", "-triple=aarch64", "-mattr=+v8.2a,+dotprod"],
                         input=hexes, check=True, capture_output=True, text=True).stdout
    out = subprocess.run([os.environ.get("LLVM_MCA", "llvm-mca"), "-mtriple=aarch64", f"-mcpu={mcpu}",
                          f"-iterations={iterations}", "-instruction-info=false", "-resource-pressure=false",
                          # MTL5's GEMV path takes a static-initialization guard (casa), which
                          # has no scheduling model; it is left out of the estimate.
                          "-skip-unsupported-instructions=lack-sched"],
                         input=asm, check=True, capture_output=True, text=True).stdout
    return int(re.search(r"Total Cycles:\s+(\d+)", out).group(1)) / iterations


def kernel(a):
    argv = [a.once, a.library, a.symbol] + ([str(a.kp)] if a.kp else [])
    # From the entry to the first return (the kernels are leaf functions); `ret` included.
    _, words = trace(argv, address(argv), lambda pc, word: word == RET)
    name = f"{a.symbol} kp={a.kp}" if a.kp else a.symbol
    print(f"{name} {os.path.basename(a.library)}: {len(words)} instructions, "
          f"{mca(words, a.mcpu, 100):.1f} cycles/call back to back, {mca(words, a.mcpu, 1):.0f} cold ({a.mcpu})")


def region(argv, env, label, mcpu):
    """Count (and estimate, up to MCA_MAX instructions) the region between the two marks."""
    limit = int(os.environ.get("MCA_MAX", "600000"))
    mark = address(argv, env)
    count, words = trace(argv, mark, lambda pc, word: pc == mark, env, keep=limit + 1)
    count -= 1  # the second mark's first instruction
    cycles = (f"{mca(words[:-1], mcpu, 1):.0f} cycles ({mcpu})" if count <= limit else "cycles not estimated")
    print(f"{label}: {count} instructions, {cycles}", flush=True)


def gemm(a):
    for path in a.paths:
        env = dict(os.environ, MTL5_BENCH_ONLY=path, MTL5_BENCH_KERNEL=a.symbol)
        region([a.backends, a.dir, "1", str(a.n)], env, f"{a.symbol} n={a.n} {path}", a.mcpu)


def prefill(a):
    for path in a.paths:
        env = dict(os.environ, MTL5_BENCH_ONLY=path, MTL5_BENCH_SHAPE=a.shape)
        region([a.prefill, a.dir, "1", a.shape], env, f"prefill {a.shape} {path}", a.mcpu)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--mcpu", default="cortex-a78ae")
    sub = p.add_subparsers(dest="mode", required=True)
    k = sub.add_parser("kernel")
    k.add_argument("once")
    k.add_argument("library")
    k.add_argument("symbol")
    k.add_argument("kp", nargs="?", type=int)
    g = sub.add_parser("gemm")
    for name in ("backends", "dir", "symbol"):
        g.add_argument(name)
    g.add_argument("n", type=int)
    g.add_argument("paths", nargs="+")
    f = sub.add_parser("prefill")
    for name in ("prefill", "dir", "shape"):
        f.add_argument(name)
    f.add_argument("paths", nargs="+")
    a = p.parse_args()
    {"kernel": kernel, "gemm": gemm, "prefill": prefill}[a.mode](a)


if __name__ == "__main__":
    main()
