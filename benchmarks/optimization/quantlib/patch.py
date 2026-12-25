#!/usr/bin/env python3
"""Assemble and patch QuantLib 1.45.0 AArch64 libQuantLib.so.1.45.0 with
stateless, formally verified bit-exact kernels.

Usage:
  python3 patch.py <orig.so> <out_dir> [--lld /path/to/ld.lld]
"""
import argparse
import hashlib
import json
import shutil
import struct
import subprocess
from pathlib import Path

EXPECTED_ORIG_SHA256 = "d34bda77a860b02037cd5b3ffb3a488b4406499d69fad666ca1456d8d0552da3"

ORIG_SYMS = [
    0x16c575c, 0x16c58a8,
    0x19e32f8, 0x19e3330,
    0x19ef4cc, 0x19ef4fc, 0x19ef478, 0x19ef534,
    0x19eb1cc, 0x19eb26c,
    0x19e6e60, 0x19e6f4c,
    0x19e6b48,
]

NEW_VADDR = 0x1f00000

JUMP_SITES = [
    ("nc_cache_get", 0x16c56a8),
    ("nc_tb_mult", 0x19e32f4),
    ("nc_tb_apply", 0x19ef468),
    ("nc_np_apply", 0x19eb1c8),
    ("nc_solve_direct", 0x19e6e5c),
    ("nc_solve_indirect", 0x19e6b40),
]

SOBOL_PATCH_C48 = 0x1a24c48
SOBOL_PATCH_D4C = 0x1a24d4c


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def encode_b(src: int, dst: int) -> bytes:
    delta = dst - src
    assert delta % 4 == 0 and -(1 << 27) <= delta < (1 << 27), (
        f"b out of range: {hex(src)} -> {hex(dst)}"
    )
    imm26 = (delta >> 2) & 0x3FFFFFF
    return struct.pack("<I", 0x14000000 | imm26)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("orig_so", type=Path)
    ap.add_argument("out_dir", type=Path)
    ap.add_argument("--clang", default="clang-15")
    ap.add_argument("--lld", default=None)
    ap.add_argument("--objcopy", default="llvm-objcopy-15")
    ap.add_argument("--nm", default="llvm-nm-15")
    args = ap.parse_args()

    lld = args.lld or shutil.which("ld.lld") or "/tmp/ql-work/lld-root/usr/bin/ld.lld"
    here = Path(__file__).resolve().parent
    kernels_s = here / "kernels.s"
    args.out_dir.mkdir(parents=True, exist_ok=True)

    obj = args.out_dir / "kernels.o"
    linked = args.out_dir / "kernels.elf"
    raw_bin = args.out_dir / "kernels.bin"
    out_so = args.out_dir / "libQuantLib.so.1.45.0"

    subprocess.run([args.clang, "-c", str(kernels_s), "-o", str(obj)], check=True)

    defsyms = [f"--defsym=orig_0x{a:x}=0x{a:x}" for a in ORIG_SYMS]
    subprocess.run(
        [lld, "-Ttext", f"0x{NEW_VADDR:x}", "--oformat=elf", "-o", str(linked), str(obj), *defsyms],
        check=True,
    )
    subprocess.run(
        [args.objcopy, "-O", "binary", "-j", ".text", str(linked), str(raw_bin)],
        check=True,
    )
    code_bytes = raw_bin.read_bytes()

    syms = {}
    nm_out = subprocess.check_output([args.nm, str(linked)], text=True)
    for line in nm_out.splitlines():
        parts = line.split()
        if len(parts) == 3:
            syms[parts[2]] = int(parts[0], 16)

    orig_bytes = args.orig_so.read_bytes()
    orig_sha = sha256_bytes(orig_bytes)
    if orig_sha != EXPECTED_ORIG_SHA256:
        raise SystemExit(
            f"Refusing to patch mismatched binary: expected SHA-256 "
            f"{EXPECTED_ORIG_SHA256}, got {orig_sha}"
        )
    data = bytearray(orig_bytes)

    e_phoff = struct.unpack_from("<Q", data, 32)[0]
    e_phentsize, e_phnum = struct.unpack_from("<HH", data, 54)

    loads = []
    note_idx = None
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        p_type, p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_align = (
            struct.unpack_from("<IIQQQQQQ", data, off)
        )
        if p_type == 1:
            loads.append((p_vaddr, p_offset, p_filesz, p_memsz))
        elif p_type == 4 and note_idx is None:
            note_idx = i
    assert note_idx is not None, "No PT_NOTE program header available"

    def vaddr_to_off(va: int) -> int:
        for p_vaddr, p_offset, p_filesz, _ in loads:
            if p_vaddr <= va < p_vaddr + p_filesz:
                return p_offset + (va - p_vaddr)
        raise ValueError(f"vaddr {hex(va)} not in PT_LOAD")

    pad = (-len(data)) & 0xFFFF
    data.extend(b"\x00" * pad)
    seg_file_off = len(data)
    data.extend(code_bytes)
    seg_pad = (-len(code_bytes)) & 0xFFF
    data.extend(b"\x00" * seg_pad)
    seg_sz = len(code_bytes) + seg_pad

    note_off = e_phoff + note_idx * e_phentsize
    struct.pack_into(
        "<IIQQQQQQ",
        data,
        note_off,
        1, 5, seg_file_off, NEW_VADDR, NEW_VADDR, seg_sz, seg_sz, 0x10000,
    )

    patched_sites = []
    for name, src in JUMP_SITES:
        dst = syms[name]
        foff = vaddr_to_off(src)
        orig_word = struct.unpack_from("<I", orig_bytes, foff)[0]
        new_bytes = encode_b(src, dst)
        new_word = struct.unpack_from("<I", new_bytes, 0)[0]
        data[foff : foff + 4] = new_bytes
        patched_sites.append({
            "name": name,
            "src": src,
            "dst": dst,
            "orig_word": orig_word,
            "new_word": new_word,
        })

    # In-place SobolRsg::nextInt32Sequence edit
    sobol_c48_off = vaddr_to_off(SOBOL_PATCH_C48)
    sobol_d4c_off = vaddr_to_off(SOBOL_PATCH_D4C)
    data[sobol_c48_off : sobol_c48_off + 12] = (
        struct.pack("<II", 0x2A2803E9, 0x5AC00129)
        + encode_b(SOBOL_PATCH_C48 + 8, SOBOL_PATCH_D4C)
    )
    data[sobol_d4c_off : sobol_d4c_off + 4] = struct.pack("<I", 0x5AC01129)

    out_bytes = bytes(data)
    out_so.write_bytes(out_bytes)
    for link_name, target in [("libQuantLib.so.1", "libQuantLib.so.1.45.0"), ("libQuantLib.so", "libQuantLib.so.1")]:
        lp = args.out_dir / link_name
        lp.unlink(missing_ok=True)
        lp.symlink_to(target)

    manifest = {
        "orig_sha256": sha256_bytes(orig_bytes),
        "patched_sha256": sha256_bytes(out_bytes),
        "new_vaddr": NEW_VADDR,
        "code_size": len(code_bytes),
        "symbols": {k: v for k, v in sorted(syms.items()) if k.startswith("nc_")},
        "jump_sites": patched_sites,
    }
    (args.out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"Patched {out_so} ({len(code_bytes)} bytes in new segment at {hex(NEW_VADDR)})")
    print("orig_sha256:   ", manifest["orig_sha256"])
    print("patched_sha256:", manifest["patched_sha256"])


if __name__ == "__main__":
    main()
