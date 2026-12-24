"""Transplant or replay the six edits on Linux QuantLib binaries."""
import argparse
import hashlib
import json
import os
import subprocess
import tempfile
from io import BytesIO
from pathlib import Path

from elftools.elf.elffile import ELFFile
from elftools.elf.relocation import RelocationSection

from bind import WINDOWS
from whole import BLOCKS, emit

HERE = Path(__file__).resolve().parent
PIN = "c7690e5a88017fce0ce806832256fcab92e676c3"
SHARED = "libQuantLib.so.1.45.0"
STATIC = "libQuantLib.a"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def assemble(name, variant):
    folder = HERE / "linux" if name == "inverse" else HERE
    with tempfile.TemporaryDirectory() as tmp:
        obj = Path(tmp) / "kernel.o"
        raw = Path(tmp) / "kernel.bin"
        subprocess.run(["clang", "--target=aarch64-linux-gnu", "-c",
                        folder / f"{name}.{variant}.s", "-o", obj], check=True)
        subprocess.run(["llvm-objcopy", "-O", "binary", "-j", ".text", obj, raw], check=True)
        return raw.read_bytes()


def members(path):
    table = subprocess.check_output(["llvm-ar", "tO", path], text=True)
    result = {}
    for line in table.splitlines():
        name, offset = line.split()
        if name in result:
            raise ValueError(f"duplicate member {name}")
        result[name] = int(offset, 16)
    return result


def functions(elf, shared, symbols):
    if (elf["e_machine"] != "EM_AARCH64" or not elf.little_endian or
            elf["e_type"] != ("ET_DYN" if shared else "ET_REL")):
        raise ValueError("unexpected ELF target")
    table = elf.get_section_by_name(".dynsym" if shared else ".symtab")
    found = {}
    for fn in table.iter_symbols():
        if fn.name not in symbols:
            continue
        if fn.name in found or fn["st_info"]["type"] != "STT_FUNC":
            raise ValueError(f"invalid symbol {fn.name}")
        section = elf.get_section(fn["st_shndx"])
        start = fn["st_value"] - section["sh_addr"]
        size = fn["st_size"]
        if (not section["sh_flags"] & 4 or start < 0 or start % 4 or size <= 0
                or size % 4 or start + size > section["sh_size"]):
            raise ValueError(f"invalid function bounds {fn.name}")
        found[fn.name] = (section["sh_offset"] + start, size, fn)
    return found


def relocations(elf):
    for section in elf.iter_sections():
        if isinstance(section, RelocationSection):
            for entry in section.iter_relocations():
                yield section["sh_info"], entry["r_offset"], entry["r_info_type"]


def process(path, windows, verify):
    shared = path.name == SHARED
    binary = path.read_bytes()
    changed = bytearray(binary)
    details, instances = [], []
    if shared:
        elf = ELFFile(BytesIO(binary))
        funcs = functions(elf, True, {sym for _, sym, *_ in windows.values()})
        relocs = list(relocations(elf))
    else:
        offsets = members(path)
    for name, (stem, sym, offset, _) in windows.items():
        proof, skip, length = BLOCKS[name]
        if name == "inverse":
            proof = "Pic.horner"
        base = 0
        if not shared:
            base = offsets[stem + ".cpp.o"]
            # llvm-ar tO reports the payload offset. The GNU ar header ends
            # with the ten-byte decimal length and a two-byte terminator.
            size = int(binary[base-12:base-2])
            elf = ELFFile(BytesIO(binary[base:base+size]))
            funcs = functions(elf, False, {sym})
            relocs = relocations(elf)
        pos, size, fn = funcs[sym]
        pos += base
        start = offset + 4 * skip
        end = start + 4 * length
        for index, address, kind in relocs:
            rel = address - fn["st_value"]
            if not shared and index != fn["st_shndx"]:
                continue
            if 0 <= rel < size and (shared or rel % 4 or start <= rel < end
                                    or kind not in (275, 277, 283, 286, 311, 312)):
                raise ValueError(f"{name}: unexpected relocation at {rel:#x}")
        old, new = (assemble(name, v)[skip*4:skip*4+length*4] for v in ("clang", "opt"))
        wanted, replacement = (new, old) if verify else (old, new)
        code = binary[pos:pos+size]
        if (len(old) != length*4 or len(new) != len(old) or code[start:end] != wanted
                or changed[pos:pos+size] != code):
            raise ValueError(f"{name}: instruction mismatch or overlapping edits")
        changed[pos+start:pos+end] = replacement
        other = changed[pos:pos+size]
        left, right = (other, code) if verify else (code, other)
        instances.append(emit(name, proof, start//4, length, left, right))
        details.append(dict(symbol=sym, file_offset=pos, function_size=size,
                            edit_offset=start, original=old.hex(), optimized=new.hex()))
    left, right = (changed, binary) if verify else (binary, changed)
    return right, dict(original_sha256=digest(left), sha256=digest(right), edits=details), instances


def package(dist, verify, original):
    lib = dist / "lib"
    for link, target in [("libQuantLib.so", "libQuantLib.so.1"), ("libQuantLib.so.1", SHARED)]:
        if Path(os.readlink(lib / link)) != Path(target):
            raise ValueError("unexpected SONAME link")
    windows = dict(WINDOWS, inverse=("nc_inverse", "nc_quantlib_inverse", 0xe4, None))
    lean = [(HERE / "Whole.lean").read_text(), (HERE / "linux/Pic.lean.in").read_text()]
    manifest = dict(quantlib_commit=PIN, target="aarch64-linux-gnu", libraries={})
    for file, ns in [(STATIC, "Archive"), (SHARED, "Shared")]:
        path = lib / file
        data, info, instances = process(path, windows, verify)
        if original and digest((original / "lib" / file).read_bytes()) != info["original_sha256"]:
            raise ValueError(f"{file}: difference outside the six edits")
        manifest["libraries"][file] = info
        lean.extend([f"namespace {ns}", *instances, f"end {ns}"])
        if not verify:
            path.write_bytes(data)
    proof = "\n".join([*lean, "end QuantLib\n"]).encode()
    manifest["proof_sha256"] = digest(proof)
    metadata = (json.dumps(manifest, indent=2) + "\n").encode()
    for name, data in [("QuantLib.lean", proof), ("manifest.json", metadata)]:
        path = dist / "proofs" / name
        if verify:
            if path.read_bytes() != data:
                raise ValueError(f"{name} differs from binary replay")
        else:
            path.write_bytes(data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dist", type=Path)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--original", type=Path, help="also compare against the pristine install")
    args = parser.parse_args()
    package(args.dist, args.verify, args.original)
