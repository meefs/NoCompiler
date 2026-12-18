//! Conservative screening of entries from the rest of the selected function.
//! This is a rejection filter, not a theorem about all possible linked callers.
use super::{Isa, Located};
use crate::deployment::analysis::rv64::cjump;
use nocompiler_arch::{Flow, arm};
use nocompiler_core::Addr;
use nocompiler_rv::isa::{Instr, decode};
use std::ops::Range;

fn rv_target(bytes: &[u8], pc: u64) -> Result<Option<u64>, String> {
    let half = u16::from_le_bytes([bytes[0], bytes[1]]);
    if half & 3 != 3 {
        if bytes.len() != 2 {
            return Err("invalid compressed instruction in non-RVC code".into());
        }
        // C.JR / C.JALR (including ret) and C.EBREAK have no static successor.
        if half & 0xe07f == 0x8002 {
            return Err("unresolved compressed transfer outside the region".into());
        }
        return Ok(cjump(half.into(), pc));
    }
    let word = u32::from_le_bytes(
        bytes
            .try_into()
            .map_err(|_| "invalid RV instruction width")?,
    );
    match decode(word) {
        Some(Instr::Jal(_, imm) | Instr::Branch(_, _, _, imm)) => {
            Ok(Some(pc.wrapping_add_signed(imm.signed())))
        }
        Some(Instr::Jalr(..) | Instr::Ecall) | None => {
            Err("unresolved RV transfer or instruction outside the region".into())
        }
        _ => Ok(None),
    }
}

pub(super) fn check(found: &Located<'_>, region: Range<usize>) -> Result<(), String> {
    let f = &found.function;
    let starts = found.object.instruction_starts(f, region.clone())?;
    if region == (0..f.bytes.len()) {
        return Ok(());
    }
    // Relocations may change an apparent direct edge or place data in the
    // instruction stream. Do not reason from placeholder displacements.
    for r in &f.relocations {
        if r.kind != 0
            && let Some(off) = r.offset.checked_sub(f.offset)
            && off < f.bytes.len() as u64
            && !region.contains(&(off as usize))
        {
            return Err("unresolved relocation outside the selected region".into());
        }
    }
    let mut it = arm::ItState::default();
    for step in starts.windows(2) {
        let pc = step[0];
        if region.contains(&pc) {
            continue;
        }
        let bytes = &f.bytes[pc..step[1]];
        let addr = Addr(pc as u64);
        let target = if found.object.isa == Isa::Rv64 {
            rv_target(bytes, addr.0)?
        } else {
            let insn = if found.object.isa == Isa::Thumb {
                arm::decode_thumb(bytes, addr, it).map(|(insn, next)| {
                    it = next;
                    insn
                })
            } else {
                nocompiler_arch::aarch64::decode(bytes, addr)
            }
            .ok_or_else(|| format!("unknown instruction outside the region at {pc:#x}"))?;
            match insn.flow {
                Flow::Branch(a) | Flow::CondBranch(a) | Flow::Call(a) => Some(a.0),
                Flow::Next | Flow::Trap => None,
                _ => return Err(format!("unresolved transfer outside the region at {pc:#x}")),
            }
        };
        if let Some(target) = target {
            let target = usize::try_from(target).map_err(|_| "branch target overflow")?;
            if target != region.start && region.contains(&target) {
                return Err(format!(
                    "branch from {pc:#x} enters the region interior at {target:#x}"
                ));
            }
            if target >= f.bytes.len() || starts.binary_search(&target).is_err() {
                return Err(format!("unverified branch target {target:#x} from {pc:#x}"));
            }
        }
    }
    Ok(())
}
