"""Check the two compiler baselines and transplant the proved Clang slice."""
import sys
from io import BytesIO
from pathlib import Path

from elftools.elf.elffile import ELFFile
from elftools.elf.relocation import RelocationSection

# Offsets from the function symbol, in Clang and GCC order.
WINDOWS = {
    "sobol": ("sobolrsg", "_ZNK8QuantLib8SobolRsg17nextInt32SequenceEv", 0x150, 0x4C),
    "apply": ("triplebandlinearop", "_ZNK8QuantLib18TripleBandLinearOp5applyERKNS_5ArrayE",
              0xB8, 0x1C4),
    "solve": ("triplebandlinearop", "_ZNK8QuantLib18TripleBandLinearOp15solve_splittingERKNS_5ArrayEdd",
              0x460, 0xA1C),
    "twist": ("mt19937uniformrng", "_ZNK8QuantLib25MersenneTwisterUniformRng5twistEv",
              0x10, 0x28),
    "inverse": ("inverse", "inverse", 0xB0, 0xA4),
    "tri": ("tridiagonaloperator", "_ZNK8QuantLib19TridiagonalOperator8solveForERKNS_5ArrayERS1_",
            0x110, 0x100),
}


def body(path):
    """Remove only the proof harness return from the linked kernel."""
    elf = ELFFile(BytesIO(path.read_bytes()))
    symbol, = elf.get_section_by_name(".symtab").get_symbol_by_name("kernel")
    section = elf.get_section(symbol["st_shndx"])
    start = symbol["st_value"] - section["sh_addr"]
    code = section.data()[start:start + symbol["st_size"]]
    if not code.endswith(bytes.fromhex("c0035fd6")):
        raise ValueError(f"{path}: missing final ret")
    return code[:-4]


def locate(data, symbol, offset, expected):
    elf = ELFFile(BytesIO(data))
    if elf["e_type"] != "ET_REL" or elf["e_machine"] != "EM_AARCH64":
        raise ValueError("expected an AArch64 object")
    fn, = elf.get_section_by_name(".symtab").get_symbol_by_name(symbol)
    index = fn["st_shndx"]
    section = elf.get_section(index)
    start = fn["st_value"] + offset
    end = start + len(expected)
    if offset + len(expected) > fn["st_size"] or section.data()[start:end] != expected:
        raise ValueError(f"{symbol}+{offset:#x}: compiler bytes differ")
    for rel in elf.iter_sections():
        if isinstance(rel, RelocationSection) and rel["sh_info"] == index:
            for entry in rel.iter_relocations():
                if start <= entry["r_offset"] < end:
                    raise ValueError("relocation inside kernel")
    return section["sh_offset"] + start


def patched_path(out, name):
    # Keep the two independent edits to triplebandlinearop.o separate.
    stem = WINDOWS[name][0]
    suffix = "-solve" if name == "solve" else ""
    return out / f"{stem}{suffix}-patched.o"


def bind(name, out, objects):
    stem, symbol, clang_offset, gcc_offset = WINDOWS[name]
    for compiler, offset in (("gcc", gcc_offset), ("clang", clang_offset)):
        data = (objects / f"{stem}-{compiler}.o").read_bytes()
        original = body(out / f"{name}.{compiler}.elf")
        pos = locate(data, symbol, offset, original)
        print(f"Matched {compiler} {symbol}+{offset:#x} ({len(original)} bytes)")
        if compiler == "clang":
            replacement = body(out / f"{name}.opt.elf")
            if len(replacement) != len(original):
                raise ValueError("patch changes window size")
            patched = data[:pos] + replacement + data[pos + len(original):]
            locate(patched, symbol, offset, replacement)
            patched_path(out, name).write_bytes(patched)


if __name__ == "__main__":
    bind(sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3]))
