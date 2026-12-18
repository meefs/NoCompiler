#!/usr/bin/env python3
"""Replace exported AArch64 function bodies inside a little-endian ELF64 DSO."""

import argparse
from pathlib import Path
import struct
import subprocess
import tempfile


def command(*args):
    return subprocess.check_output(args, text=True)


def load_segments(image):
    if image[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<HH", image, 16) != (3, 183):
        raise ValueError("Expected a little-endian AArch64 ELF64 shared object")
    phoff, = struct.unpack_from("<Q", image, 32)
    phsize, phcount = struct.unpack_from("<HH", image, 54)
    segments = [struct.unpack_from("<IIQQQQQQ", image, phoff + i * phsize)
                for i in range(phcount)]
    return [(flags, offset, vaddr, filesz)
            for kind, flags, offset, vaddr, _, filesz, _, _ in segments if kind == 1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("patches", nargs="+", help="symbol=source.S")
    args = parser.parse_args()
    if args.original.resolve() == args.output.resolve():
        raise SystemExit("Original and output must be different files")
    image = bytearray(args.original.read_bytes())
    segments = load_segments(image)
    symbols = {}
    for row in command("llvm-nm", "--dynamic", "--defined-only", "--print-size",
                       str(args.original)).splitlines():
        address, size, kind, name = row.split()
        if kind == "T":
            symbols[name] = (int(address, 16), int(size, 16))
    patched_ranges = []
    with tempfile.TemporaryDirectory(dir=args.output.parent) as temp:
        obj = str(Path(temp) / "patch.o")
        raw = Path(temp) / "patch.bin"
        for spec in args.patches:
            name, source = spec.split("=", 1)
            address, size = symbols[name]
            subprocess.run(["clang", "--target=aarch64-linux-gnu", "-c", source, "-o", obj],
                           check=True)
            if "There are no relocations" not in command("llvm-readelf", "-r", obj):
                raise SystemExit(f"{name}: replacement contains relocations")
            subprocess.run(["llvm-objcopy", "-O", "binary", "--only-section=.text", obj, str(raw)],
                           check=True)
            body = raw.read_bytes()
            if not body or len(body) > size or len(body) % 4 or size % 4 or address % 4:
                raise SystemExit(f"{name}: replacement is {len(body)} bytes, slot is {size}")
            matches = [offset + address - vaddr
                       for flags, offset, vaddr, filesz in segments
                       if flags & 1 and vaddr <= address
                       and address + size <= vaddr + filesz]
            if len(matches) != 1:
                raise SystemExit(f"{name}: expected one executable segment")
            offset, = matches
            # The matrix patches branch to the original unwind epilogue.
            if name == "mat4" and (len(body) != size or body[:4] != image[offset:offset + 4]
                                   or body[-8:] != image[offset + size - 8:offset + size]):
                raise SystemExit("mat4: original frame layout differs from the patch")
            if any(offset < end and start < offset + size for start, end in patched_ranges):
                raise SystemExit(f"{name}: patch overlaps another replacement")
            patched_ranges.append((offset, offset + size))
            image[offset:offset + size] = body + b"\x1f\x20\x03\xd5" * ((size - len(body)) // 4)
            instructions = sum(word != 0xd503201f for (word,) in struct.iter_unpack("<I", body))
            print(f"{name}: {size // 4} -> {instructions} instructions")
    args.output.write_bytes(image)
    names = ",".join(spec.split("=", 1)[0] for spec in args.patches)
    disassembly = command("llvm-objdump", "-d", f"--disassemble-symbols={names}", str(args.output))
    args.output.with_suffix(".dis").write_text(disassembly)


if __name__ == "__main__":
    main()
