#!/usr/bin/env python3
"""Find the zero accumulator loaded by the compiled ndarray dot8."""

from pathlib import Path
import re
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from patch import command, load_segments


def main():
    original, patched = map(Path, sys.argv[1:])
    dis = command("llvm-objdump", "-d", "--disassemble-symbols=dot8", str(original))
    pages = re.findall(r"\badrp\s+(x\d+),\s+(0x[0-9a-f]+)\b", dis)
    if len(pages) != 1:
        raise SystemExit("Expected one dot8 ADRP")
    reg, page = pages[0]
    offsets = re.findall(rf"\bldr\s+q\d+,\s+\[{reg}(?:,\s+#(0x[0-9a-f]+|\d+))?\]", dis)
    if len(offsets) != 1:
        raise SystemExit("Expected one dot8 vector load from its constant pool")
    address = int(page, 16) + int(offsets[0] or "0", 0)
    words = []
    for path in (original, patched):
        data = path.read_bytes()
        offsets = [offset + address - base for flags, offset, base, size in load_segments(data)
                   if flags == 4 and base <= address and address + 16 <= base + size]
        if len(offsets) != 1 or address % 8:
            raise SystemExit(f"{path}: zero pool outside a file-backed read-only LOAD segment")
        bits = struct.unpack_from("<QQ", data, offsets[0])
        if any(word not in (0, 1 << 63) for word in bits):
            raise SystemExit(f"{path}: constant pool is not a pair of signed zeros")
        words.append(bits)
    if words[0] != words[1]:
        raise SystemExit("Constant pool bytes differ between images")
    print(f"[{address:#x}]:0")
    print(f"[{address + 8:#x}]:0")


if __name__ == "__main__":
    main()
