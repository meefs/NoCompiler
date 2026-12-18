"""Execute the smoke test ELF with the ROM and RAM layout from test_thumb_archive_link.sh."""
import struct
import sys
from pathlib import Path

from unicorn import UC_ARCH_ARM, UC_HOOK_INTR, UC_MODE_MCLASS, UC_MODE_THUMB, Uc
from unicorn.arm_const import UC_ARM_REG_PC, UC_ARM_REG_R0, UC_ARM_REG_R1, UC_ARM_REG_SP, UC_CPU_ARM_CORTEX_M7

image = Path(sys.argv[1]).read_bytes()
phoff, stride, count = struct.unpack_from("<I10xHH", image, 28)
cpu = Uc(UC_ARCH_ARM, UC_MODE_THUMB | UC_MODE_MCLASS)
cpu.ctl_set_cpu_model(UC_CPU_ARM_CORTEX_M7)
cpu.mem_map(0, 1024 * 1024)
cpu.mem_map(0x20000000, 64 * 1024)
for i in range(count):
    kind, offset, vaddr, _, filesz, _, _, _ = struct.unpack_from("<8I", image, phoff + i * stride)
    if kind == 1 and filesz:
        cpu.mem_write(vaddr, image[offset:offset + filesz])
sp, reset = struct.unpack("<2I", cpu.mem_read(0, 8))
cpu.reg_write(UC_ARM_REG_SP, sp)
result = []


def semihost(uc, interrupt, _):
    pc = uc.reg_read(UC_ARM_REG_PC)
    if uc.mem_read(pc & ~1, 2) != b"\xab\xbe" or uc.reg_read(UC_ARM_REG_R0) != 0x20:
        raise RuntimeError(f"unexpected interrupt {interrupt} at {pc:#x}")
    block = uc.reg_read(UC_ARM_REG_R1)
    reason, exit_code = struct.unpack("<2I", uc.mem_read(block, 8))
    if reason != 0x20026:
        raise RuntimeError(f"unexpected semihost reason {reason:#x}")
    result.append(exit_code)
    uc.emu_stop()


cpu.hook_add(UC_HOOK_INTR, semihost)
cpu.emu_start(reset, 0x100000, count=20000000)
if not result:
    raise RuntimeError("no semihost exit")
print(f"{sys.argv[1]} Cortex-M7 semihost exit={result[0]}")
sys.exit(result[0])
