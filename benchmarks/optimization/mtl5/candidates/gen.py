#!/usr/bin/env python3
"""Write the straight-line AArch64 candidates for the kernels of kernels.cpp.

Each candidate keeps the C ABI and the memory layout of its MTL5 instantiation and
performs, for every output element, the same arithmetic in the same order as the
compiled original. Only the instruction selection and the schedule change:

* i8i32 rows: sixteen A bytes and the panel rows are sign-extended to int16 with
  full-width loads, then SMLAL/SMLAL2 by element add A(k) * P(k, 0..7) into the two
  int32 accumulators, k ascending, as the original's loop does (ldrsb + dup + sshll +
  smlal per k).
* f32f64 rows: four A values are widened with one FCVTL/FCVTL2 pair, and FMLA by element
  accumulates from +0.0 with k ascending, operands in the original's order
  (accumulator, panel, A).
* gemv (Cortex-A78AE build only): the original's SDOT per row, with x loaded once for
  all eight rows and the eight sums stored with two vector stores.
* quad (Cortex-A78AE build only, quad.cpp): MTL5's 8 x 8 SDOT micro-kernel, any panel
  depth. The original broadcasts each of the eight A quads of a k group with its own LD1R
  (eight loads and their address arithmetic per group); the candidate loads the 32 bytes
  of A with one LDP and uses SDOT by element (`Vm.4b[i]`): the same sixteen dot products
  per group, k ascending, in the same loop, then the tile added into C row by row in the
  original's order.

No candidate uses v8-v15 (callee-saved under the AAPCS64; see prove.sh), except for the
quad loop's save and restore of d8, which only copies the original's.

Usage: gen.py OUTDIR
"""
import sys
from pathlib import Path


def function(name, body, comment):
    head = [f"// {line}" if line else "//" for line in comment]
    return "\n".join(head + [
        "\t.text", "\t.p2align\t2", f"\t.globl\t{name}", f"\t.type\t{name},%function", f"{name}:"]
        + [i if i.endswith(":") else f"\t{i}" for i in body] + [f"\t.size\t{name}, .-{name}", ""])


def row_i8(k_total):
    """C(0, 0..7) int32 = A(0, 0..K-1) int8 x P[K x 8] int8 (k-major); x0 = A, x1 = P, x2 = C.

    v0, v1: A(0, 16c .. 16c+15) as int16; v16-v19: raw panel bytes (two k per register);
    v20-v23: panel rows as int16; v24, v25: the accumulators of columns 0-3 and 4-7.
    The panel pointer x1 advances by 32 bytes per load pair (post-index).
    """
    out = []
    for c in range(k_total // 16):
        out += [f"ldr\tq16, [x0, #{16 * c}]", "sxtl\tv0.8h, v16.8b", "sxtl2\tv1.8h, v16.16b"]
        for h in range(2):
            out += ["ldp\tq16, q17, [x1], #32", "ldp\tq18, q19, [x1], #32"]
            for i in range(4):
                pr = 20 + 2 * (i % 2)
                out += [f"sxtl\tv{pr}.8h, v{16 + i}.8b", f"sxtl2\tv{pr + 1}.8h, v{16 + i}.16b"]
                for j in range(2):
                    k = 16 * c + 8 * h + 2 * i + j
                    op = "smull" if k == 0 else "smlal"
                    out += [f"{op}\tv24.4s, v{pr + j}.4h, v{h}.h[{2 * i + j}]",
                            f"{op}2\tv25.4s, v{pr + j}.8h, v{h}.h[{2 * i + j}]"]
    return out + ["stp\tq24, q25, [x2]", "ret"]


def row_f32(k_total):
    """C(0, 0..7) f64 = A(0, 0..K-1) f32 x P[K x 8] f32 (k-major); x0 = A, x1 = P, x2 = C.

    v1, v2: A(0, 4c .. 4c+3) as f64; v18-v21: panel row k as f64; v24-v27: the accumulators
    (columns 0-1, 2-3, 4-5, 6-7), from +0.0. The panel pointer x1 advances by one panel
    row per k (post-index).
    """
    out = [f"movi\tv{24 + q}.2d, #0000000000000000" for q in range(4)]
    for c in range(k_total // 4):
        out += [f"ldr\tq0, [x0, #{16 * c}]", "fcvtl\tv1.2d, v0.2s", "fcvtl2\tv2.2d, v0.4s"]
        for j in range(4):
            out += ["ldp\tq16, q17, [x1], #32",
                    "fcvtl\tv18.2d, v16.2s", "fcvtl2\tv19.2d, v16.4s",
                    "fcvtl\tv20.2d, v17.2s", "fcvtl2\tv21.2d, v17.4s"]
            out += [f"fmla\tv{24 + q}.2d, v{18 + q}.2d, v{1 + j // 2}.d[{j % 2}]" for q in range(4)]
    return out + ["stp\tq24, q25, [x2]", "stp\tq26, q27, [x2, #32]", "ret"]


def gemv_dot():
    """The same GEMV with SDOT (Armv8.2-A dot product, as in the Cortex-A78AE build)."""
    out = ["ldp\tq16, q17, [x1]", "ldp\tq18, q19, [x1, #32]"]
    for r in range(8):
        out += [f"ldp\tq0, q1, [x0, #{64 * r}]", f"ldp\tq2, q3, [x0, #{64 * r + 32}]",
                "movi\tv4.2d, #0000000000000000", "movi\tv5.2d, #0000000000000000",
                "sdot\tv4.4s, v16.16b, v0.16b", "sdot\tv5.4s, v17.16b, v1.16b",
                "sdot\tv4.4s, v18.16b, v2.16b", "sdot\tv5.4s, v19.16b, v3.16b",
                "add\tv4.4s, v4.4s, v5.4s", "addv\ts4, v4.4s",
                f"mov\tv{28 + r // 4}.s[{r % 4}], v4.s[0]"]
    return out + ["stp\tq28, q29, [x2]", "ret"]


# The compiled original's accumulators (cortex_a78ae build of mtl5_quad_i8i32): tile row i,
# columns 0-3 and 4-7. The loop candidate keeps them, so that the loop-head cut of
# certs/quad-loop.rel binds each register to itself.
QUAD_ACC = [(23, 22), (21, 20), (19, 18), (17, 16), (7, 6), (5, 4), (3, 2), (1, 0)]


def quad_loop():
    """MTL5's micro-kernel with its own arguments: x0 = kp, x1 = Ap, x2 = Bp, x3 = C, x4 = ldc.

    The original's loop (one k group per iteration: eight LD1R, two loads of B, sixteen
    SDOT) with one LDP of the eight A quads and SDOT by element; the same trip count
    (kp / 4, none when kp < 4) and the same flush. x9, x10: the A and B pointers.
    The original saves d8 (its eighth broadcast register) below sp around the loop; the
    candidate, which does not use v8, keeps that save and restore, so that both sides
    have the same memory at the loop head (two instructions per call).
    """
    out = [f"movi\tv{r}.2d, #0000000000000000" for pair in QUAD_ACC for r in pair]
    out += ["cmp\tx0, #4", "b.lo\t.Lquad_flush", "str\td8, [sp, #-16]!", "lsr\tx8, x0, #2", "mov\tx9, x1",
            "mov\tx10, x2",
            ".Lquad_loop:", "ldp\tq24, q25, [x9], #32", "ldp\tq26, q27, [x10], #32"]
    for jb in range(2):
        for i in range(8):
            out.append(f"sdot\tv{QUAD_ACC[i][jb]}.4s, v{26 + jb}.16b, v{24 + i // 4}.4b[{i % 4}]")
    out += ["subs\tx8, x8, #1", "b.ne\t.Lquad_loop", "ldr\td8, [sp], #16", ".Lquad_flush:", "lsl\tx11, x4, #2", "mov\tx8, x3"]
    for i, (lo, hi) in enumerate(QUAD_ACC):
        out += ["ldp\tq24, q25, [x8]", f"add\tv{lo}.4s, v24.4s, v{lo}.4s", f"add\tv{hi}.4s, v25.4s, v{hi}.4s",
                f"stp\tq{lo}, q{hi}, [x8]"]
        if i < 7:
            out.append("add\tx8, x8, x11")
    return out + ["ret"]


def main():
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    cases = {
        "mtl5_row_i8i32_k64": (row_i8(64), "int8 x int8 -> int32 panel row, K = 64"),
        "mtl5_row_i8i32_k256": (row_i8(256), "int8 x int8 -> int32 panel row, K = 256"),
        "mtl5_row_f32f64_k64": (row_f32(64), "float x float -> double panel row, K = 64"),
        "mtl5_gemv_i8i32_8x64": (gemv_dot(), "int8 GEMV 8 x 64 with SDOT (Armv8.2-A dot product)"),
    }
    cases["mtl5_quad_i8i32"] = (quad_loop(), "int8 quad GEMM micro-kernel, 8 x 8 tile, any kp, SDOT by element")
    for name, (body, what) in cases.items():
        (out / f"{name}.s").write_text(function(name, body, [f"{name}: {what}", "Generated by gen.py."]))


if __name__ == "__main__":
    main()
