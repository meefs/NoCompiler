"""Instantiate Whole.lean on the complete original and patched ELF symbols."""
import struct
import sys
from io import BytesIO
from pathlib import Path

from elftools.elf.elffile import ELFFile
from elftools.elf.relocation import RelocationSection

from bind import WINDOWS, body, locate, patched_path


def extract(data, symbol):
    elf = ELFFile(BytesIO(data))
    fn, = elf.get_section_by_name(".symtab").get_symbol_by_name(symbol)
    section = elf.get_section(fn["st_shndx"])
    start, size = fn["st_value"], fn["st_size"]
    if start % 4 or not size or size % 4 or start + size > section["sh_size"]:
        raise ValueError("invalid AArch64 function extent")
    for rel in elf.iter_sections():
        if isinstance(rel, RelocationSection) and rel["sh_info"] == fn["st_shndx"]:
            for entry in rel.iter_relocations():
                offset = entry["r_offset"] - start
                if 0 <= offset < size:
                    # ADR_PREL_PG_HI21, ADD_ABS_LO12_NC, CALL26, LDST64_ABS_LO12_NC
                    if offset % 4 or entry["r_info_type"] not in (275, 277, 283, 286):
                        raise ValueError(f"unexpected relocation at {offset:#x}")
    return section.data()[start:start + size]


def instance(name, out, objects):
    stem, symbol, offset, _ = WINDOWS[name]
    old = (objects / f"{stem}-clang.o").read_bytes()
    new = patched_path(out, name).read_bytes()
    original = body(out / f"{name}.clang.elf")
    replacement = body(out / f"{name}.opt.elf")
    pos = locate(old, symbol, offset, original)
    if len(original) != len(replacement) or new != old[:pos] + replacement + old[pos + len(original):]:
        raise ValueError("unexpected object difference")
    # For composition, decode a straight-line subrange of the timed code,
    # then prove equality of both surroundings.
    proof, skip, length = BLOCKS[name]
    return emit(name, proof, offset // 4 + skip, length, extract(old, symbol), extract(new, symbol))


BLOCKS = {
    "sobol": ("lookup", 0, 6),
    "apply": ("grid", 0, 15),
    "solve": ("back", 0, 4),
    "twist": ("pair", 10, 6),
    "inverse": ("horner", 0, 3),
    "tri": ("triIndex", 0, 3),
}


def emit(name, proof, start, length, old, new):
    lines = [f"namespace {name}"]
    for side, code in (("L", old), ("R", new)):
        words = [f"0x{w:08x}" for w, in struct.iter_unpack("<I", code)]
        lines.append(f"def code{side} : Binary := #[{', '.join(words)}]")
        lines.append(f"def fn{side} := splitAt code{side} {start} {length}")
        lines.append(f"theorem edges{side} : checkEdges code{side} {start} {length} = true := by native_decide")
    lines.append(f"""
theorem whole (env : Environment) (fuel : Nat) (s : State) :
    execute env fnL fuel s = execute env fnR fuel s :=
  compose (l := fnL) (r := fnR) (a := {proof}L) (b := {proof}R)
    (by native_decide) (by native_decide) (by native_decide) {proof} env fuel s
#print axioms whole
end {name}
""")
    return "\n".join(lines)


if __name__ == "__main__":
    dest, inputs = map(Path, sys.argv[1:])
    template = Path(__file__).with_name("Whole.lean").read_text()
    instances = [instance(name, dest, inputs) for name in WINDOWS]
    smoke = Path(__file__).with_name("Smoke.lean.in").read_text()
    (dest / "QuantLib.lean").write_text(
        "\n".join([template, *instances, smoke, "end QuantLib\n"])
    )
