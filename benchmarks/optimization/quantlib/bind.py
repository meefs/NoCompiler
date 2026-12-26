#!/usr/bin/env python3
"""Bind actual original and patched QuantLib 1.45.0 ELF binaries into
benchmarks/optimization/quantlib/lean/QuantLib/Code.lean as `NoCompiler.Code`
slices and audit byte-level `SameOutside` across the full 39.2 MB shared library.

Usage:
  python3 bind.py <orig.so> <opt_dir>
"""
import argparse
import hashlib
import json
import struct
from pathlib import Path


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def parse_pt_loads(data: bytes) -> list[tuple[int, int, int, int]]:
    e_phoff = struct.unpack_from("<Q", data, 32)[0]
    e_phentsize, e_phnum = struct.unpack_from("<HH", data, 54)
    loads = []
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        p_type, p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_align = (
            struct.unpack_from("<IIQQQQQQ", data, off)
        )
        if p_type == 1:
            loads.append((p_vaddr, p_offset, p_filesz, p_memsz))
    return loads


def vaddr_to_off(loads: list[tuple[int, int, int, int]], va: int) -> int:
    for p_vaddr, p_offset, p_filesz, _ in loads:
        if p_vaddr <= va < p_vaddr + p_filesz:
            return p_offset + (va - p_vaddr)
    raise ValueError(f"vaddr {hex(va)} not in PT_LOAD")


def read_words(data: bytes, loads: list[tuple[int, int, int, int]], start: int, end: int) -> list[int]:
    assert (end - start) % 4 == 0 and end > start
    off = vaddr_to_off(loads, start)
    n = (end - start) // 4
    return list(struct.unpack_from(f"<{n}I", data, off))


def fmt_code(name: str, base: int, words: list[int], doc: str) -> str:
    lines = [f"/-- {doc} ({len(words)} words at `0x{base:x}`). -/", f"def {name} : Code := ⟨0x{base:x}#64, #["]
    for i in range(0, len(words), 8):
        chunk = ", ".join(f"0x{w:08x}#32" for w in words[i : i + 8])
        comma = "," if i + 8 < len(words) else ""
        lines.append(f"  {chunk}{comma}")
    lines.append("]⟩")
    return "\n".join(lines)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("orig_so", type=Path)
    ap.add_argument("opt_dir", type=Path)
    args = ap.parse_args()

    patched_so = args.opt_dir / "libQuantLib.so.1.45.0"
    manifest = json.loads((args.opt_dir / "manifest.json").read_text())

    orig_bytes = args.orig_so.read_bytes()
    patched_bytes = patched_so.read_bytes()
    orig_loads = parse_pt_loads(orig_bytes)
    patched_loads = parse_pt_loads(patched_bytes)

    orig_sha = sha256_bytes(orig_bytes)
    patched_sha = sha256_bytes(patched_bytes)
    assert orig_sha == manifest["orig_sha256"], "orig_sha256 mismatch"
    assert patched_sha == manifest["patched_sha256"], "patched_sha256 mismatch"

    # Audit SameOutside across the entire original ELF file
    e_phoff = struct.unpack_from("<Q", orig_bytes, 32)[0]
    e_phentsize, e_phnum = struct.unpack_from("<HH", orig_bytes, 54)
    allowed_orig_offs: set[int] = set()
    # Converted PT_NOTE -> PT_LOAD program header (56 bytes)
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        if struct.unpack_from("<I", orig_bytes, off)[0] == 4:
            allowed_orig_offs.update(range(off, off + e_phentsize))
            break
    # 6 jump hooks (4 bytes each)
    for site in manifest["jump_sites"]:
        foff = vaddr_to_off(orig_loads, site["src"])
        allowed_orig_offs.update(range(foff, foff + 4))
    # Sobol in-place edits (12 bytes at 0x9fe69c + 4 bytes at 0x9fe7a0)
    for va, sz in [(0x9fe69c, 12), (0x9fe7a0, 4)]:
        foff = vaddr_to_off(orig_loads, va)
        allowed_orig_offs.update(range(foff, foff + sz))

    diffs = [i for i in range(len(orig_bytes)) if orig_bytes[i] != patched_bytes[i]]
    unexpected = [i for i in diffs if i not in allowed_orig_offs]
    assert not unexpected, f"Unexpected ELF diffs at {unexpected[:10]}"
    print(f"SameOutside audit PASS: {len(diffs)} modified bytes in {len(orig_bytes)}-byte orig ELF, 0 unexpected")

    syms = manifest["symbols"]
    new_vaddr = manifest["new_vaddr"]
    code_end = new_vaddr + manifest["code_size"]

    # Compute exact kernel end addresses (sorted by symbol address)
    sym_order = sorted(syms.items(), key=lambda kv: kv[1])
    sym_ranges = {}
    for idx, (name, addr) in enumerate(sym_order):
        nxt = sym_order[idx + 1][1] if idx + 1 < len(sym_order) else code_end
        sym_ranges[name] = (addr, nxt)
        print(f"  {name:20s}: 0x{addr:x}..0x{nxt:x} ({(nxt - addr)//4} words)")

    blocks = []

    # 1. Sobol (in-place)
    blocks.append(fmt_code("sobolOrigCode", 0x9fe69c, read_words(orig_bytes, orig_loads, 0x9fe69c, 0x9fe7a4),
                           "Original `SobolRsg::nextInt32Sequence` trailing-ones region"))
    blocks.append(fmt_code("sobolOptCode", 0x9fe69c, read_words(patched_bytes, patched_loads, 0x9fe69c, 0x9fe7a4),
                           "Patched `SobolRsg::nextInt32Sequence` branchless `mvn; rbit; b; clz` region"))

    # 2. PathIndependentCache<double>::get
    blocks.append(fmt_code("cacheOrigCode", 0xd2d598, read_words(orig_bytes, orig_loads, 0xd2d598, 0xd2d64c),
                           "Original `PathIndependentCache<double>::get` fast path"))
    blocks.append(fmt_code("cacheHookCode", 0xd2d598, read_words(patched_bytes, patched_loads, 0xd2d598, 0xd2d64c),
                           "Patched `PathIndependentCache<double>::get` entry hook + untouched body"))
    s, e = sym_ranges["nc_cache_get"]
    blocks.append(fmt_code("cacheOptCode", s, read_words(patched_bytes, patched_loads, s, e),
                           "Placed `nc_cache_get` shrink-wrapped kernel"))

    # 3. TripleBandLinearOp::mult
    blocks.append(fmt_code("tbMultOrigCode", 0xa3af70, read_words(orig_bytes, orig_loads, 0xa3af70, 0xa3afac),
                           "Original `TripleBandLinearOp::mult` loop"))
    blocks.append(fmt_code("tbMultHookCode", 0xa3af70, read_words(patched_bytes, patched_loads, 0xa3af70, 0xa3afac),
                           "Patched `TripleBandLinearOp::mult` hook + untouched fallback loop"))
    s, e = sym_ranges["nc_tb_mult"]
    blocks.append(fmt_code("tbMultOptCode", s, read_words(patched_bytes, patched_loads, s, e),
                           "Placed `nc_tb_mult` 2-way NEON kernel"))

    # 4. TripleBandLinearOp::apply
    blocks.append(fmt_code("tbApplyOrigCode", 0xa3b4b0, read_words(orig_bytes, orig_loads, 0xa3b4b0, 0xa3b514),
                           "Original `TripleBandLinearOp::apply` main loop"))
    blocks.append(fmt_code("tbApplyHookCode", 0xa3b4b0, read_words(patched_bytes, patched_loads, 0xa3b4b0, 0xa3b514),
                           "Patched `TripleBandLinearOp::apply` hook + untouched fallback loop"))
    s, e = sym_ranges["nc_tb_apply"]
    blocks.append(fmt_code("tbApplyOptCode", s, read_words(patched_bytes, patched_loads, s, e),
                           "Placed `nc_tb_apply` 2-way NEON kernel"))

    # 5. NinePointLinearOp::apply
    blocks.append(fmt_code("npApplyOrigCode", 0xa35b3c, read_words(orig_bytes, orig_loads, 0xa35b3c, 0xa35be0),
                           "Original `NinePointLinearOp::apply` pre-loop load + scalar loop"))
    blocks.append(fmt_code("npApplyHookCode", 0xa35b3c, read_words(patched_bytes, patched_loads, 0xa35b3c, 0xa35be0),
                           "Patched `NinePointLinearOp::apply` pre-loop hook + untouched fallback loop"))
    s, e = sym_ranges["nc_np_apply"]
    blocks.append(fmt_code("npApplyOptCode", s, read_words(patched_bytes, patched_loads, s, e),
                           "Placed `nc_np_apply` 2-way NEON kernel"))

    # 6. TripleBandLinearOp::solve_splitting (direct)
    blocks.append(fmt_code("solveDirectOrigCode", 0xa3bc84, read_words(orig_bytes, orig_loads, 0xa3bc84, 0xa3bd74),
                           "Original `TripleBandLinearOp::solve_splitting` direct loop"))
    blocks.append(fmt_code("solveDirectHookCode", 0xa3bc84, read_words(patched_bytes, patched_loads, 0xa3bc84, 0xa3bd74),
                           "Patched `TripleBandLinearOp::solve_splitting` direct hook + untouched fallback loop"))
    s, e = sym_ranges["nc_solve_direct"]
    blocks.append(fmt_code("solveDirectOptCode", s, read_words(patched_bytes, patched_loads, s, e),
                           "Placed `nc_solve_direct` 4-way Thomas kernel"))

    # 7. TripleBandLinearOp::solve_splitting (indirect)
    blocks.append(fmt_code("solveIndirectOrigCode", 0xa3b968, read_words(orig_bytes, orig_loads, 0xa3b968, 0xa3ba64),
                           "Original `TripleBandLinearOp::solve_splitting` indirect loop"))
    blocks.append(fmt_code("solveIndirectTailCode", 0xa3bd60, read_words(orig_bytes, orig_loads, 0xa3bd60, 0xa3bd74),
                           "Shared final back-sub tail (`0xa3bd60..0xa3bd74`) for indirect solver"))
    blocks.append(fmt_code("solveIndirectHookCode", 0xa3b968, read_words(patched_bytes, patched_loads, 0xa3b968, 0xa3ba64),
                           "Patched `TripleBandLinearOp::solve_splitting` indirect hook + untouched fallback loop"))
    s, e = sym_ranges["nc_solve_indirect"]
    blocks.append(fmt_code("solveIndirectOptCode", s, read_words(patched_bytes, patched_loads, s, e),
                           "Placed `nc_solve_indirect` 4-column Thomas kernel"))

    # Full placed segment
    placed_words = read_words(patched_bytes, patched_loads, new_vaddr, code_end)
    blocks.append(fmt_code("placedSegmentCode", new_vaddr, placed_words,
                           "Complete placed `PT_LOAD` executable segment"))

    out_path = Path(__file__).resolve().parent / "lean" / "QuantLib" / "Code.lean"
    lean_src = f'''import NoCompiler.ISA.AArch64.Model.Machine

/-!
# Actual ELF Machine-Code Slices (`NoCompiler.Code`) for QuantLib 1.45.0

Auto-generated by `bind.py` directly from `libQuantLib.so.1.45.0` (original and patched)
after auditing byte-level `SameOutside` ({len(diffs)} modified bytes in {len(orig_bytes)} bytes;
all outside bytes identical).

- `orig_sha256`:    `{orig_sha}`
- `patched_sha256`: `{patched_sha}`
-/
namespace QuantLib.Code

open NoCompiler Arm64

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def origSha256 : String := "{orig_sha}"
def patchedSha256 : String := "{patched_sha}"
def origElfSize : Nat := {len(orig_bytes)}
def patchedElfSize : Nat := {len(patched_bytes)}
def origDiffBytes : Nat := {len(diffs)}

{"\n\n".join(blocks)}

/-- Every instruction in the placed `PT_LOAD` segment ({len(placed_words)} words) decodes cleanly. -/
theorem placedSegment_decode_ok :
    placedSegmentCode.words.toList.all (fun w => (Arm64.decode w).isSome) = true := by
  decide

end QuantLib.Code
'''
    # Shared epilogues are checked on both sides, including the solver result store.
    tails = []
    for name, start, end in [
        ("sobolJoin", 0x9fe7a4, 0x9fe7b0),
        ("multReturn", 0xa3afac, 0xa3afc0),
        ("tripleReturn", 0xa3b57c, 0xa3b59c),
        ("nineReturn", 0xa35be0, 0xa35bf8),
        ("solverReturn", 0xa3bd74, 0xa3bd9c),
    ]:
        words = read_words(orig_bytes, orig_loads, start, end)
        if words != read_words(patched_bytes, patched_loads, start, end):
            raise ValueError(f"continuation mismatch at {start:#x}")
        tails.append(fmt_code(name, start, words, "Shared function continuation"))
    context = "import NoCompiler.ISA.AArch64.Model.Machine\n\nnamespace QuantLib.Code\nopen NoCompiler\n\n"
    context += "\n\n".join(tails) + "\n\nend QuantLib.Code\n"
    out_path.with_name("ContextCode.lean").write_text(context)
    out_path.write_text(lean_src)
    print(f"Wrote {out_path} ({len(lean_src)} bytes)")


if __name__ == "__main__":
    main()
