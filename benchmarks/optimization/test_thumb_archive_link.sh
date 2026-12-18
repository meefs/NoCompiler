#!/usr/bin/env bash
# Usage: test_thumb_archive_link.sh ARCHIVE_DIR CMSIS_NN_INCLUDE OUTPUT_DIR
# Runs freshly linked Cortex-M7 firmware for both sets of archives.
set -euo pipefail

archives=$(realpath "$1")
includes=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
here=$(cd "$(dirname "$0")" && pwd)
support="$here/cmsis-nn/cortex-m/support"
compiler=${CLANG:-clang}
emulator=${QEMU_SYSTEM_ARM:-qemu-system-arm}
flags=(--target=thumbv7em-none-eabihf -mcpu=cortex-m7 -mthumb -mfloat-abi=hard -mfpu=fpv5-d16)

cat > "$out/smoke.ld" <<'LINK'
ENTRY(Reset_Handler)
MEMORY {
  ROM (rx)  : ORIGIN = 0x00000000, LENGTH = 1M
  RAM (rwx) : ORIGIN = 0x20000000, LENGTH = 64K
}
__stack_top = ORIGIN(RAM) + LENGTH(RAM);
SECTIONS {
  .vectors : { KEEP(*(.isr_vector)) } > ROM
  .text : { *(.text .text.*) *(.rodata .rodata.*) } > ROM
  .data : { *(.data .data.*) } > RAM
  .bss (NOLOAD) : { *(.bss .bss.* COMMON) } > RAM
  ASSERT(SIZEOF(.data) == 0 && SIZEOF(.bss) == 0, "smoke test requires no initialized RAM")
  /DISCARD/ : { *(.ARM.exidx* .ARM.extab*) }
}
LINK

"$compiler" "${flags[@]}" -Oz -ffreestanding -ffunction-sections -fdata-sections \
    -I "$includes" -isystem "$support" \
    -c "$here/harness/thumb_archive_smoke.c" -o "$out/smoke.o"
"$compiler" "${flags[@]}" -Oz -ffreestanding -ffunction-sections -fdata-sections \
    -DReset_Handler=unused_runtime_reset -Dvectors=unused_runtime_vectors \
    -c "$support/rt.c" -o "$out/rt.o"

for flavor in original patched; do
    suffix=
    if [[ $flavor == patched ]]; then suffix=-patched; fi
    inputs=()
    for library in cmsis-nn cmsis-dsp tflm-signal; do
        inputs+=("$archives/lib$library$suffix.a")
    done
    "$compiler" "${flags[@]}" -fuse-ld=lld -nostdlib \
        "-Wl,-T,$out/smoke.ld,--gc-sections,-Map,$out/$flavor.map" \
        "$out/smoke.o" "$out/rt.o" "${inputs[@]}" -o "$out/$flavor.elf"
done

for flavor in original patched; do
    if [[ $emulator == unicorn ]]; then
        timeout "${ARCHIVE_SMOKE_SECS:-30}" python3 "$here/harness/thumb_archive_unicorn.py" "$out/$flavor.elf"
    else
        timeout "${ARCHIVE_SMOKE_SECS:-30}" "$emulator" -M mps2-an500 -cpu cortex-m7 \
            -nographic -semihosting-config enable=on,target=native -kernel "$out/$flavor.elf"
    fi
    echo "$flavor: Cortex-M7 archive firmware passed"
done
