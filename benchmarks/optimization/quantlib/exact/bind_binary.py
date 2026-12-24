#!/usr/bin/env python3
"""Verify ELF SameOutside integrity between original and patched libQuantLib.so.1.45.0
and generate QuantLibExact/VerifyBinary.lean binding the actual ELF machine words
into Lean's kernel-checked Arm64.decode proofs.

Usage:
  python3 bind_binary.py <orig.so> <patched_dir>
"""
import argparse
import hashlib
import json
import struct
from pathlib import Path


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def parse_phdrs(data: bytes):
    e_phoff = struct.unpack_from("<Q", data, 32)[0]
    e_phentsize, e_phnum = struct.unpack_from("<HH", data, 54)
    phdrs = []
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        fields = struct.unpack_from("<IIQQQQQQ", data, off)
        phdrs.append((i, off, fields))
    return e_phoff, e_phentsize, phdrs


def vaddr_to_off(phdrs, va: int) -> int:
    for _, _, (p_type, _p_flags, p_offset, p_vaddr, _p_paddr, p_filesz, _p_memsz, _p_align) in phdrs:
        if p_type == 1 and p_vaddr <= va < p_vaddr + p_filesz:
            return p_offset + (va - p_vaddr)
    raise ValueError(f"vaddr {hex(va)} not mapped in PT_LOAD")


def read_words(data: bytes, phdrs, start_va: int, count: int) -> list[int]:
    off = vaddr_to_off(phdrs, start_va)
    return [struct.unpack_from("<I", data, off + 4 * i)[0] for i in range(count)]


def fmt_word_list(words: list[int], indent: str = "  ") -> str:
    lines = []
    for i in range(0, len(words), 8):
        chunk = ", ".join(f"0x{w:08x}#32" for w in words[i : i + 8])
        lines.append(f"{indent}{chunk}")
    return "[\n" + ",\n".join(lines) + "\n]"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("orig_so", type=Path)
    ap.add_argument("patched_dir", type=Path)
    args = ap.parse_args()

    orig_bytes = args.orig_so.read_bytes()
    patched_so = args.patched_dir / "libQuantLib.so.1.45.0"
    patched_bytes = patched_so.read_bytes()
    manifest = json.loads((args.patched_dir / "manifest.json").read_text())

    assert sha256_bytes(orig_bytes) == manifest["orig_sha256"]
    assert sha256_bytes(patched_bytes) == manifest["patched_sha256"]

    _, e_phentsize, orig_phdrs = parse_phdrs(orig_bytes)
    _, _, patched_phdrs = parse_phdrs(patched_bytes)

    # 1. Exact SameOutside audit over the entire original file extent
    note_off = None
    for _, off, (p_type, *_rest) in orig_phdrs:
        if p_type == 4:
            note_off = off
            break
    assert note_off is not None

    allowed_orig_ranges = [
        (note_off, note_off + e_phentsize),  # PT_NOTE -> PT_LOAD header
    ]
    for site in manifest["jump_sites"]:
        foff = vaddr_to_off(orig_phdrs, site["src"])
        allowed_orig_ranges.append((foff, foff + 4))
    sobol_c48_off = vaddr_to_off(orig_phdrs, 0x1A24C48)
    sobol_d4c_off = vaddr_to_off(orig_phdrs, 0x1A24D4C)
    allowed_orig_ranges.append((sobol_c48_off, sobol_c48_off + 12))
    allowed_orig_ranges.append((sobol_d4c_off, sobol_d4c_off + 4))

    def in_allowed(idx: int) -> bool:
        return any(lo <= idx < hi for lo, hi in allowed_orig_ranges)

    diff_count = 0
    for i in range(len(orig_bytes)):
        if orig_bytes[i] != patched_bytes[i]:
            assert in_allowed(i), f"Unexpected byte change at file offset {hex(i)}!"
            diff_count += 1

    print(
        f"SameOutside ELF audit PASSED: {diff_count} modified bytes inside original "
        f"{len(orig_bytes):,}-byte ELF (all within PT_NOTE header + 6 jump hooks + 4 Sobol words)."
    )

    # 2. Extract actual machine words from original & patched ELFs
    placed_bin = (args.patched_dir / "kernels.bin").read_bytes()
    assert len(placed_bin) % 4 == 0
    placed_words = list(struct.unpack(f"<{len(placed_bin) // 4}I", placed_bin))

    # Verify placed segment bytes in patched ELF match kernels.bin identically
    new_vaddr = manifest["new_vaddr"]
    seg_off = vaddr_to_off(patched_phdrs, new_vaddr)
    assert patched_bytes[seg_off : seg_off + len(placed_bin)] == placed_bin

    sobol_orig_c48 = read_words(orig_bytes, orig_phdrs, 0x1A24C48, 3)
    sobol_orig_d3c = read_words(orig_bytes, orig_phdrs, 0x1A24D3C, 5)
    sobol_opt_c48 = read_words(patched_bytes, patched_phdrs, 0x1A24C48, 3)
    sobol_opt_d4c = read_words(patched_bytes, patched_phdrs, 0x1A24D4C, 1)

    cache_orig_pro = read_words(orig_bytes, orig_phdrs, 0x16C56A8, 6)
    cache_orig_epi = read_words(orig_bytes, orig_phdrs, 0x16C5744, 5)
    cache_opt_75c = read_words(patched_bytes, patched_phdrs, 0x1F00084, 8)
    cache_opt_8a8_1 = read_words(patched_bytes, patched_phdrs, 0x1F000A4, 8)
    cache_opt_8a8_0 = read_words(patched_bytes, patched_phdrs, 0x1F000C4, 7)

    # Original hot loop slices (all decoded in Lean!)
    orig_tb_mult = read_words(orig_bytes, orig_phdrs, 0x19E32F4, 15)
    orig_tb_apply = read_words(orig_bytes, orig_phdrs, 0x19EF468, 25)
    orig_np_apply = read_words(orig_bytes, orig_phdrs, 0x19EB1CC, 40)
    orig_solve_dir = read_words(orig_bytes, orig_phdrs, 0x19E6E5C, 60)
    orig_solve_ind = read_words(orig_bytes, orig_phdrs, 0x19E6B40, 63)

    # 3. Emit QuantLibExact/VerifyBinary.lean
    here = Path(__file__).resolve().parent
    out_lean = here / "lean" / "QuantLibExact" / "VerifyBinary.lean"

    hook_entries = []
    for site in manifest["jump_sites"]:
        hook_entries.append(
            f"  (\"{site['name']}\", 0x{site['src']:x}#64, 0x{site['dst']:x}#64, 0x{site['new_word']:08x}#32)"
        )

    lean_src = f'''import NoCompiler.ISA.AArch64.Model.Machine
import QuantLibExact.IEEE
import QuantLibExact.Guards
import QuantLibExact.Sobol
import QuantLibExact.Cache
import QuantLibExact.Stencils
import QuantLibExact.Thomas

/-!
# Kernel-Checked Binary Word Binding for QuantLib 1.45.0 (`libQuantLib.so.1.45.0`)

Auto-generated by `bind_binary.py` from the actual original and patched ELF binaries.
Verifies directly inside the Lean 4 kernel (`by decide` / `rfl`, ZERO `sorry`, ZERO
`native_decide`):

1. All {len(placed_words)} instructions of the placed executable `PT_LOAD` segment at `0x{new_vaddr:x}`
   decode cleanly under `Arm64.decode`.
2. All 6 patched branch hooks decode under `Arm64.decode` to the exact `Instr.b` targeting
   each verified kernel symbol (`nc_cache_get`, `nc_tb_mult`, `nc_tb_apply`, `nc_np_apply`,
   `nc_solve_direct`, `nc_solve_indirect`).
3. Every original & patched machine word verified in `QuantLibExact.Sobol` and
   `QuantLibExact.Cache` matches the actual ELF bytes identically.
4. All original hot-loop machine words (`TB::mult`, `TB::apply`, `NP::apply`,
   `solve_splitting` direct & indirect) decode cleanly under `Arm64.decode`.
-/
namespace QuantLibExact.VerifyBinary

open Arm64

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def origSha256 : String := "{manifest['orig_sha256']}"
def patchedSha256 : String := "{manifest['patched_sha256']}"
def origElfSize : Nat := {len(orig_bytes)}
def patchedElfSize : Nat := {len(patched_bytes)}
def origDiffBytes : Nat := {diff_count}

/-- All {len(placed_words)} 32-bit machine words in the placed executable `PT_LOAD` segment (`0x{new_vaddr:x}`). -/
def placedSegmentWords : List (BitVec 32) := {fmt_word_list(placed_words)}

/-- The 6 patched jump hooks `(name, src_va, dst_va, patched_word)` from `libQuantLib.so.1.45.0`. -/
def jumpHooks : List (String × BitVec 64 × BitVec 64 × BitVec 32) := [
{",\n".join(hook_entries)}
]

/-- Original hot-loop machine words extracted from `libQuantLib.so.1.45.0`. -/
def origTbMultWords : List (BitVec 32) := {fmt_word_list(orig_tb_mult)}
def origTbApplyWords : List (BitVec 32) := {fmt_word_list(orig_tb_apply)}
def origNpApplyWords : List (BitVec 32) := {fmt_word_list(orig_np_apply)}
def origSolveDirectWords : List (BitVec 32) := {fmt_word_list(orig_solve_dir)}
def origSolveIndirectWords : List (BitVec 32) := {fmt_word_list(orig_solve_ind)}

/-- Every single instruction word in the placed `PT_LOAD` segment (`{len(placed_words)}` words)
    decodes cleanly under `Arm64.decode` (verified by the Lean kernel!). -/
theorem all_placed_words_decode_ok :
    placedSegmentWords.all (fun w => (decode w).isSome) = true := by
  decide

/-- Every single patched jump hook decodes under `Arm64.decode` to the exact branch
    `Instr.b (dst - src)` targeting the placed kernel entry address. -/
theorem all_jump_hooks_exact :
    jumpHooks.all (fun (_, src, dst, w) => decode w == some (.b (dst - src))) = true := by
  decide

/-- Sobol original and patched words extracted from the actual ELF files match
    `QuantLibExact.Sobol.origWord` and `QuantLibExact.Sobol.optWord` identically. -/
theorem sobol_elf_words_bound :
    QuantLibExact.Sobol.origWord 0x1a24c48#64 = some 0x{sobol_orig_c48[0]:08x}#32 ∧
    QuantLibExact.Sobol.origWord 0x1a24c4c#64 = some 0x{sobol_orig_c48[1]:08x}#32 ∧
    QuantLibExact.Sobol.origWord 0x1a24c50#64 = some 0x{sobol_orig_c48[2]:08x}#32 ∧
    QuantLibExact.Sobol.origWord 0x1a24d3c#64 = some 0x{sobol_orig_d3c[0]:08x}#32 ∧
    QuantLibExact.Sobol.origWord 0x1a24d40#64 = some 0x{sobol_orig_d3c[1]:08x}#32 ∧
    QuantLibExact.Sobol.origWord 0x1a24d44#64 = some 0x{sobol_orig_d3c[2]:08x}#32 ∧
    QuantLibExact.Sobol.origWord 0x1a24d48#64 = some 0x{sobol_orig_d3c[3]:08x}#32 ∧
    QuantLibExact.Sobol.origWord 0x1a24d4c#64 = some 0x{sobol_orig_d3c[4]:08x}#32 ∧
    QuantLibExact.Sobol.optWord 0x1a24c48#64 = some 0x{sobol_opt_c48[0]:08x}#32 ∧
    QuantLibExact.Sobol.optWord 0x1a24c4c#64 = some 0x{sobol_opt_c48[1]:08x}#32 ∧
    QuantLibExact.Sobol.optWord 0x1a24c50#64 = some 0x{sobol_opt_c48[2]:08x}#32 ∧
    QuantLibExact.Sobol.optWord 0x1a24d4c#64 = some 0x{sobol_opt_d4c[0]:08x}#32 := by
  decide

/-- `PathIndependentCache<double>::get` prologue, epilogue, and cold trampoline words
    extracted from the actual ELF files match `QuantLibExact.Cache` identically. -/
theorem cache_elf_words_bound :
    QuantLibExact.Cache.origPrologueWords = {fmt_word_list(cache_orig_pro, "      ")} ∧
    QuantLibExact.Cache.origEpilogueWords = {fmt_word_list(cache_orig_epi, "      ")} ∧
    QuantLibExact.Cache.cold75cWords = {fmt_word_list(cache_opt_75c, "      ")} ∧
    QuantLibExact.Cache.cold8a8_1Words = {fmt_word_list(cache_opt_8a8_1, "      ")} ∧
    QuantLibExact.Cache.cold8a8_0Words = {fmt_word_list(cache_opt_8a8_0, "      ")} := by
  decide

/-- All original hot-loop instructions extracted from `libQuantLib.so.1.45.0` decode cleanly. -/
theorem all_orig_loops_decode_ok :
    origTbMultWords.all (fun w => (decode w).isSome) = true ∧
    origTbApplyWords.all (fun w => (decode w).isSome) = true ∧
    origNpApplyWords.all (fun w => (decode w).isSome) = true ∧
    origSolveDirectWords.all (fun w => (decode w).isSome) = true ∧
    origSolveIndirectWords.all (fun w => (decode w).isSome) = true := by
  decide

#print axioms all_placed_words_decode_ok
#print axioms all_jump_hooks_exact
#print axioms sobol_elf_words_bound
#print axioms cache_elf_words_bound
#print axioms all_orig_loops_decode_ok

end QuantLibExact.VerifyBinary
'''
    out_lean.write_text(lean_src)
    print(f"Wrote {out_lean} ({len(placed_words)} placed words + 6 jump hooks + 5 orig loop slices).")


if __name__ == "__main__":
    main()
