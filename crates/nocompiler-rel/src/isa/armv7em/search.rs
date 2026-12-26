//! Thumb-2 data for the ported certificate search (`crate::search`), as Lean's
//! `ISA/Armv7EM/Rel/Infer.lean`: mixed 16/32-bit instructions, branch targets of `b`, `b<cond>`
//! and `cbz`/`cbnz` for loop heads (no latch shift), invariants over r0–r14 on low words
//! (`strip32`, `lowMask`), the ratios 1:1, 2:1, 1:2, signed and unsigned candidate facts. The
//! symbolic step runs the instruction's `nocompiler_ir` lifting (`search::ir`), 32-bit registers
//! zero-extended as Lean's `zx32T`.

use crate::equivalence::Side as Func;
use crate::isa::aarch64::search::{FRAME, add_fact, disj_t};
use crate::search::ir::{Layout, step};
use crate::search::{Isa, Res, Side};
use crate::symbolic::term::{LdOp, P, ROp, ShOp, lit, rop, sh};
use nocompiler_arch::{AddrMode, Flow, Insn, Operand};
use nocompiler_core::Addr;
use nocompiler_ir::lift::arm::{flag_c, flag_n, flag_v, flag_z, gpr_offset, lift_mode};
use nocompiler_ir::op::{IrOp, Op};
use std::collections::BTreeMap;
use std::sync::atomic::Ordering;

struct Ins {
    insn: Insn,
    target: Option<u64>,
    /// `None`: not lifted completely
    ops: Option<Vec<IrOp>>,
}

pub(crate) struct Thumb {
    code: BTreeMap<u64, Ins>,
}

/// r0–r14 at 8-byte offsets (the lifter writes the low word and clears the high one).
fn slot_of(off: u64) -> Option<(usize, u64, u8)> {
    (0..15u8)
        .find(|&r| {
            let b = gpr_offset(r);
            b <= off && off < b + 8
        })
        .map(|r| (r as usize, gpr_offset(r), 8))
}

fn layout() -> Layout {
    Layout {
        slot_of,
        flags: [
            (flag_n().offset, 32),
            (flag_z().offset, 33),
            (flag_c().offset, 34),
            (flag_v().offset, 35),
        ],
        code_mask: !1,
        fp_term: None,
    }
}

/// The address and width of a `str`/`strh`/`strb`/`strd` through a base other than sp (Lean
/// `frameWrT`: `evalAddrModeT`'s 32-bit address). `None` also for a form the port does not build
/// (Lean then has a fact the port lacks: the port only decides less).
fn frame_wr(insn: &Insn, s: &Side) -> Option<(P, u64)> {
    if !insn.mnemonic.starts_with("str") || insn.mnemonic.starts_with("strex") {
        return None;
    }
    let m = insn.operands().iter().find_map(|o| match o {
        Operand::Mem(m) => Some(m),
        _ => None,
    })?;
    let b = m.base?;
    // through sp: none (Lean `frameWrT`); lr is an ordinary base (`strb r1, [lr], #1`)
    if b.num == 13 || b.num == 15 {
        return None;
    }
    let base = s.get(b.num as usize);
    let ea = match (m.mode, m.index) {
        // post-index: the base itself (masked below, as the address the store uses)
        (AddrMode::PostIndex, _) => base,
        (_, None) => rop(ROp::Add, &base, &lit(m.disp as u64)),
        (_, Some((ix, _, amt))) => {
            let x = s.get(ix.num as usize);
            let x = if amt == 0 {
                x
            } else {
                sh(ShOp::Slli, &x, amt as u64)
            };
            rop(ROp::Add, &base, &x)
        }
    };
    let ea = rop(ROp::And, &lit(0xffff_ffff), &ea);
    Some((crate::symbolic::arithmetic::norm::nf(&ea), m.size))
}

impl Thumb {
    pub(crate) fn new(side: &Func) -> Result<Thumb, String> {
        if side.size == 0 || side.size % 2 != 0 || side.entry % 2 != 0 {
            return Err("expected a nonempty, halfword-aligned function".into());
        }
        let ranges: Vec<(u64, u64)> = std::iter::once((side.entry, side.size))
            .chain(side.callees.iter().map(|c| (c.0, c.1)))
            .collect();
        let inside = |t: u64| ranges.iter().any(|&(a, n)| a <= t && t < a + n);
        let half = |a: u64| -> Option<u16> {
            let i = usize::try_from(a.checked_sub(side.base)? / 2).ok()?;
            side.halfwords.get(i).copied()
        };
        let mut code = BTreeMap::new();
        for &(start, size) in &ranges {
            let end = start + size;
            let mut pc = start;
            // the IT state across the straight-line decode
            let mut cursor = nocompiler_arch::arm::Thumb::new();
            while pc < end {
                let h0 = half(pc).ok_or("function is outside the code image")?;
                let mut bytes = h0.to_le_bytes().to_vec();
                if let Some(h1) = half(pc + 2) {
                    bytes.extend(h1.to_le_bytes());
                }
                let insn = cursor
                    .decode(&bytes, Addr(pc))
                    .ok_or_else(|| format!("decode failed at {pc:#x}"))?;
                let target = match insn.flow {
                    Flow::Branch(t) | Flow::CondBranch(t) if inside(t.get()) => Some(t.get()),
                    _ => None,
                };
                let mut l = lift_mode(&insn, true);
                if matches!(insn.flow, Flow::Call(_)) {
                    // the callee runs here: the link write and the call, not an opaque call's
                    // clobbers
                    if let Some(k) = l.ops.iter().position(|op| op.op == Op::Undefine) {
                        l.ops.truncate(k);
                    }
                }
                let ops = l.complete.then_some(l.ops);
                let next = insn.next().get();
                if next <= pc {
                    return Err(format!("no progress at {pc:#x}"));
                }
                code.insert(pc, Ins { insn, target, ops });
                pc = next;
            }
        }
        Ok(Thumb { code })
    }
}

impl Isa for Thumb {
    fn nslots(&self) -> usize {
        36
    }
    fn ra(&self) -> usize {
        14
    }
    fn sp(&self) -> usize {
        13
    }
    fn in_dom(&self, pc: u64) -> bool {
        self.code.contains_key(&pc)
    }
    fn sym(
        &self,
        pc: u64,
        s: &Side,
        ld: &dyn Fn(LdOp, &P, &P) -> P,
        exit: &dyn Fn(u64) -> bool,
    ) -> Res {
        let Some(i) = self.code.get(&pc) else {
            return Res::Dead;
        };
        let Some(ops) = &i.ops else {
            return Res::Stuck;
        };
        let r = step(
            &layout(),
            ops,
            pc,
            i.insn.next().get(),
            s,
            14,
            &|p| self.in_dom(p) || exit(p),
            ld,
        );
        // `frame F` (Lean `Gen.Isa.framed`): the store's bytes miss `[sp, sp + F)`
        let f = FRAME.load(Ordering::Relaxed);
        match frame_wr(&i.insn, s) {
            Some((a, w)) if f != 0 => add_fact(&disj_t(&a, w, &s.get(13), f), r),
            _ => r,
        }
    }
    fn pcs(&self) -> Vec<u64> {
        self.code.keys().copied().collect()
    }
    fn next_pc(&self, pc: u64) -> u64 {
        self.code.get(&pc).map_or(pc + 2, |i| i.insn.next().get())
    }
    fn target(&self, pc: u64) -> Option<u64> {
        self.code.get(&pc)?.target
    }
    fn falls(&self, pc: u64) -> bool {
        !self
            .code
            .get(&pc)
            .is_some_and(|i| matches!(i.insn.flow, Flow::Branch(_)))
    }
    fn inv_regs(&self) -> Vec<usize> {
        (0..15).collect()
    }
    fn arg_regs(&self) -> Vec<usize> {
        (0..4).collect()
    }
    fn entry_var(&self, i: u64) -> bool {
        i < 13
    }
    fn signed_facts(&self) -> bool {
        true
    }
    fn const_needs_w(&self) -> bool {
        true
    }
    fn keep(&self) -> Vec<usize> {
        vec![4, 5, 6, 7, 8, 9, 10, 11, 13]
    }
    fn low32(&self) -> bool {
        true
    }
    fn ratios(&self) -> &'static [(usize, usize)] {
        &[(1, 1), (2, 1), (1, 2)]
    }
}
