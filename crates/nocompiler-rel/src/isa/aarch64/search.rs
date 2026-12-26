//! AArch64 data for the ported certificate search (`crate::search`), as Lean's
//! `ISA/AArch64/Rel/Infer.lean`: the branch targets that make loop heads (a `b.cond`'s latch is
//! the comparison before it), the registers an invariant ranges over (x0–x30 and sp, no zero
//! register), the entry registers that are not arguments (x30, sp), signed comparisons among the
//! candidate facts. The symbolic step runs the instruction's `nocompiler_ir` lifting
//! (`search::ir`).

use crate::equivalence::Side as Func;
use crate::search::ir::{Layout, step};
use crate::search::{Isa, Res, Side};
use crate::symbolic::arithmetic::norm::lin;
use crate::symbolic::term::{BrOp, ROp, ShOp, blit, bnot, br, lit, rop, sh};
use crate::symbolic::term::{LdOp, P, Tm};
use nocompiler_arch::{Extend, Flow, Insn, Operand, RegClass, Width};
use nocompiler_core::{Addr, Arch};
use nocompiler_ir::lift::aarch64::{
    flag_c, flag_n, flag_v, flag_z, gpr_offset, lift, sp_offset, vec_offset,
};
use nocompiler_ir::op::{IrOp, Op};
use std::collections::BTreeMap;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

struct Ins {
    /// `None`: not decoded (a stuck step; no control flow of its own)
    insn: Option<Insn>,
    target: Option<u64>,
    /// The lifted IR; `None` when the lift is incomplete (an instruction with no ops, `nop`,
    /// steps to the next one).
    ops: Option<Vec<IrOp>>,
}

pub(crate) struct A64 {
    code: BTreeMap<u64, Ins>,
}

/// The certificate's `frame F` (Lean `checkF F`, `Gen.Isa.framed`), `0` for none: a load or
/// store through a base other than sp adds to the path that its bytes miss `[sp, sp + F)`.
pub(crate) static FRAME: AtomicU64 = AtomicU64::new(0);

/// The address and width of a load or store (`ldr*`/`str*`/`ldp`/`stp`, general or SIMD) through
/// a base other than sp
/// (Lean `frameWrT`: `addrT`'s address). `None` also for an index extension the port does not
/// build (Lean then has a fact the port lacks: the port only decides less).
fn frame_acc(insn: &Insn, s: &Side) -> Option<(P, u64)> {
    let ops = insn.operands();
    let Operand::Reg(rt) = ops.first()? else {
        return None;
    };
    // the register's bytes: general (w/x) or SIMD (b/h/s/d/q)
    let rw = match (rt.class, rt.width) {
        (RegClass::Gpr | RegClass::Zr, Width::W32) => 4,
        (RegClass::Gpr | RegClass::Zr, Width::W64) => 8,
        (RegClass::Vec, w) => w.bytes(),
        _ => return None,
    };
    let vec = rt.class == RegClass::Vec;
    // loads and stores (Lean `frameSt`): `ldr`/`str` (and the unscaled, byte, half and
    // sign-extending forms), `ldp`/`stp`, `ldpsw`
    let (w, mem) = match insn.mnemonic {
        "strb" | "sturb" | "ldrb" | "ldurb" | "ldrsb" | "ldursb" if !vec => (1, ops.get(1)?),
        "strh" | "sturh" | "ldrh" | "ldurh" | "ldrsh" | "ldursh" if !vec => (2, ops.get(1)?),
        "ldrsw" | "ldursw" if !vec => (4, ops.get(1)?),
        "str" | "stur" | "ldr" | "ldur" => (rw, ops.get(1)?),
        "stp" | "ldp" => (2 * rw, ops.get(2)?),
        "ldpsw" if !vec => (8, ops.get(2)?),
        _ => return None,
    };
    let Operand::Mem(m) = mem else {
        return None;
    };
    let b = m.base?;
    if b.class == RegClass::Sp || b.num >= 31 {
        return None;
    }
    let base = s.get(b.num as usize);
    let ea = match (m.mode, m.index) {
        (nocompiler_arch::AddrMode::PostIndex, _) => base,
        (_, None) => {
            crate::symbolic::arithmetic::norm::nf(&rop(ROp::Add, &base, &lit(m.disp as u64)))
        }
        (_, Some((ix, ext, amt))) => {
            let x = s.get(ix.num as usize);
            let x = match ext {
                Extend::Lsl | Extend::LslZero | Extend::Uxtx | Extend::Sxtx => x,
                Extend::Uxtw => rop(ROp::And, &x, &lit(0xffff_ffff)),
                Extend::Sxtw => sh(ShOp::Srai, &sh(ShOp::Slli, &x, 32), 32),
                _ => return None,
            };
            let x = if amt == 0 {
                x
            } else {
                sh(ShOp::Slli, &x, amt as u64)
            };
            crate::symbolic::arithmetic::norm::nf(&rop(ROp::Add, &base, &x))
        }
    };
    Some((ea, w))
}

/// The memory term without its stores into `[s, s + F)` at a constant distance from `s` (Lean
/// `Gen.dropFrame`, `inFrameT`).
fn drop_frame(s: &P, f: u64, m: &P) -> P {
    match &**m {
        Tm::St(w, m2, b, v) => {
            let inner = drop_frame(s, f, m2);
            let in_frame = lin(b)
                .sub(&lin(s))
                .constant()
                .is_some_and(|k| (k as u128) + (*w as u128) <= f as u128);
            if in_frame {
                inner
            } else if Rc::ptr_eq(&inner, m2) {
                m.clone()
            } else {
                crate::search::st(*w, &inner, b, v)
            }
        }
        _ => m.clone(),
    }
}

/// `a ≤ b` unsigned (Lean `Gen.uleT`).
fn ule_t(a: &P, b: &P) -> P {
    bnot(&br(BrOp::Bltu, b, a))
}

/// `[a, a + w)` and `[b, b + l)` neither wrap nor overlap (Lean `Gen.disjT`).
pub(crate) fn disj_t(a: &P, w: u64, b: &P, l: u64) -> P {
    let aw = rop(ROp::Add, a, &lit(w));
    let bl = rop(ROp::Add, b, &lit(l));
    let f = blit(false);
    crate::search::ite(
        &ule_t(a, &aw),
        &crate::search::ite(
            &ule_t(b, &bl),
            &crate::search::ite(&ule_t(&aw, b), &blit(true), &ule_t(&bl, a)),
            &f,
        ),
        &f,
    )
}

/// A condition joined to every case of a step (Lean `Gen.addFact`).
pub(crate) fn add_fact(c: &P, r: Res) -> Res {
    let and = |d: &P| crate::search::ite(c, d, &blit(false));
    match r {
        Res::Next(s) => Res::Cases(vec![(c.clone(), s)]),
        Res::Fork(d, t, f) => Res::Cases(vec![(and(&d), t), (and(&bnot(&d)), f)]),
        Res::Cases(bs) => Res::Cases(bs.into_iter().map(|(d, s)| (and(&d), s)).collect()),
        r => r,
    }
}

fn slot_of(off: u64) -> Option<(usize, u64, u8)> {
    if off == sp_offset() {
        return Some((31, off, 8));
    }
    if let Some(r) = (0..31u8).find(|&r| {
        let b = gpr_offset(r);
        b <= off && off < b + 8
    }) {
        return Some((r as usize, gpr_offset(r), 8));
    }
    // vector register `vj`: one slot per byte (Rust-only numbering; a cut's vector halves bind
    // these slots byte by byte, `vec_byte_slot`)
    (0..32u8)
        .find(|&j| {
            let b = vec_offset(j);
            b <= off && off < b + 16
        })
        .map(|j| {
            let k = off - vec_offset(j);
            (VEC_SLOT0 + 16 * j as usize + k as usize, off, 1)
        })
}

/// The first vector byte slot (after x0–x30, sp and the four flags).
const VEC_SLOT0: usize = 36;

/// The search slot of byte `k` (0–15) of `vj`.
pub(crate) fn vec_byte_slot(j: usize, k: usize) -> usize {
    VEC_SLOT0 + 16 * j + k
}

/// Slots: x0–x30, sp, the flags, then the 32 vector registers' 16 bytes.
const NSLOTS: usize = VEC_SLOT0 + 16 * 32;

/// Mirror AArch64 Rel.Exec.fpK. Floating operations are opaque to the
/// proposer. No commutation, reassociation or contraction is assumed.
fn fp_term(op: Op, size: u8, args: &[P]) -> Option<P> {
    let width = match size {
        4 => 0,
        8 => 16,
        _ => return None,
    };
    let uf = |tag: u64, opc: u64, a: &P, b: &P, c: &P| {
        crate::symbolic::term::mk(Tm::Uf(
            tag + width + 32 * opc,
            a.clone(),
            b.clone(),
            c.clone(),
        ))
    };
    let z = lit(0);
    let flag = |j: u64, a: &P, b: &P| br(BrOp::Bne, &uf(6, 2 * j, a, b, &z), &z);
    Some(match (op, args) {
        (Op::FloatMul, [a, b]) => uf(1, 0, a, b, &z),
        (Op::FloatDiv, [a, b]) => uf(1, 1, a, b, &z),
        (Op::FloatAdd, [a, b]) => uf(1, 2, a, b, &z),
        (Op::FloatSub, [a, b]) => uf(1, 3, a, b, &z),
        (Op::FloatMulAdd, [a, b, c]) => uf(2, 0, a, b, c),
        (Op::FloatAbs, [a]) => uf(3, 1, a, &z, &z),
        (Op::FloatNeg, [a]) => uf(3, 2, a, &z, &z),
        (Op::FloatSqrt, [a]) => uf(3, 3, a, &z, &z),
        (Op::FloatConvert, [a]) => uf(if size == 4 { 4 } else { 5 }, 0, a, &z, &z),
        (Op::FloatLess, [a, b]) => flag(0, a, b),
        (Op::FloatEqual, [a, b]) => flag(1, a, b),
        // FCMP x,x sets V exactly when x is NaN.
        (Op::FloatNan, [a]) => flag(3, a, a),
        _ => return None,
    })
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
        code_mask: u64::MAX,
        fp_term: Some(fp_term),
    }
}

impl Ins {
    fn lift(insn: Insn, target: Option<u64>) -> Self {
        let mut l = lift(&insn);
        if matches!(insn.flow, Flow::Call(_)) {
            // The callee runs here. Keep the link write and the call.
            l.ops.truncate(2);
        }
        Self {
            insn: Some(insn),
            target,
            ops: l.complete.then_some(l.ops),
        }
    }
}

impl A64 {
    pub(crate) fn new(side: &Func) -> Result<A64, String> {
        // The common decoder can skip unreachable calls and literal pools.
        // Keep the permissive fallback below for unresolved symbolic steps.
        if let Ok(cfg) = super::inference::Cfg::new(side) {
            let code = cfg
                .insns
                .iter()
                .map(|(&pc, i)| {
                    let target = match i.flow {
                        Flow::Branch(t) | Flow::CondBranch(t)
                            if cfg.insns.contains_key(&t.get()) =>
                        {
                            Some(t.get())
                        }
                        _ => None,
                    };
                    (pc, Ins::lift(*i, target))
                })
                .collect();
            return Ok(A64 { code });
        }
        let ranges: Vec<(u64, u64)> = std::iter::once((side.entry, side.size))
            .chain(side.callees.iter().map(|c| (c.0, c.1)))
            .collect();
        let inside = |t: u64| ranges.iter().any(|&(a, n)| a <= t && t < a + n);
        let mut code = BTreeMap::new();
        for &(entry, size) in &ranges {
            let start = entry
                .checked_sub(side.base)
                .filter(|n| n % 4 == 0)
                .ok_or("entry is outside the aligned code image")?
                / 4;
            let words = side
                .words
                .get(start as usize..(start + size / 4) as usize)
                .ok_or("function is outside the code image")?;
            for (i, w) in words.iter().enumerate() {
                let pc = entry + 4 * i as u64;
                // an instruction the decoder does not know is a stuck step (the Lean check, with
                // its own decoder, decides the certificate)
                let Some(insn) =
                    nocompiler_arch::decode(&Arch::AArch64, &w.to_le_bytes(), Addr(pc))
                else {
                    code.insert(
                        pc,
                        Ins {
                            insn: None,
                            target: None,
                            ops: None,
                        },
                    );
                    continue;
                };
                let target = match insn.flow {
                    Flow::Branch(t) | Flow::CondBranch(t) if inside(t.get()) => Some(t.get()),
                    _ => None,
                };
                code.insert(pc, Ins::lift(insn, target));
            }
        }
        Ok(A64 { code })
    }
}

/// The register of a `br xN` (not `x31`).
fn br_reg(i: &Ins) -> Option<usize> {
    let insn = i.insn.as_ref()?;
    if insn.mnemonic != "br" {
        return None;
    }
    match insn.operands().first()? {
        nocompiler_arch::Operand::Reg(r) if r.num < 31 => Some(r.num as usize),
        _ => None,
    }
}

impl Isa for A64 {
    fn nslots(&self) -> usize {
        NSLOTS
    }
    fn ra(&self) -> usize {
        30
    }
    fn sp(&self) -> usize {
        31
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
        // with `frame F`, the step's own access `[a, a + w)` (Lean `Isa.framed`): its loads skip
        // the frame's stores (`ldFrame`), and its fact joins the path after the step
        let f = FRAME.load(Ordering::Relaxed);
        let acc = i
            .insn
            .as_ref()
            .and_then(|x| frame_acc(x, s))
            .filter(|_| f != 0);
        let sp = s.get(31);
        let ld_frame = |op: LdOp, m: &P, x: &P| -> P {
            match &acc {
                Some((a, w))
                    if lin(x)
                        .sub(&lin(a))
                        .constant()
                        .is_some_and(|j| (j as u128) + (op.width() as u128) <= *w as u128) =>
                {
                    // a table read the path gives on the memory as it is stays (`ldFrame`)
                    let r = ld(op, m, x);
                    if crate::search::jump::is_tab_ite(&r) {
                        r
                    } else {
                        ld(op, &drop_frame(&sp, f, m), x)
                    }
                }
                _ => ld(op, m, x),
            }
        };
        let ld: &dyn Fn(LdOp, &P, &P) -> P = if acc.is_some() { &ld_frame } else { ld };
        let r = match step(
            &layout(),
            ops,
            pc,
            pc + 4,
            s,
            30,
            &|p| self.in_dom(p) || exit(p),
            ld,
        ) {
            // `br xN` the lowering does not resolve: split by value (Lean `jumpRes`)
            Res::Stuck => match br_reg(i) {
                Some(n) => match crate::search::jump::jump_cases(&s.get(n), s) {
                    Some(bs) => Res::Cases(bs),
                    None => Res::Stuck,
                },
                None => Res::Stuck,
            },
            r => r,
        };
        // the fact only for a store (Lean `frameStore`)
        let store = i
            .insn
            .as_ref()
            .is_some_and(|x| x.mnemonic.starts_with("st"));
        match acc {
            Some((a, w)) if store => add_fact(&disj_t(&a, w, &sp, f), r),
            _ => r,
        }
    }
    fn pcs(&self) -> Vec<u64> {
        self.code.keys().copied().collect()
    }
    fn next_pc(&self, pc: u64) -> u64 {
        pc + 4
    }
    fn target(&self, pc: u64) -> Option<u64> {
        self.code.get(&pc)?.target
    }
    fn falls(&self, pc: u64) -> bool {
        !self
            .code
            .get(&pc)
            .and_then(|i| i.insn.as_ref())
            .is_some_and(|i| !i.flow.falls_through())
    }
    fn latch(&self, h: u64, pc: u64) -> u64 {
        match self.code.get(&pc).and_then(|i| i.insn.as_ref()) {
            Some(i)
                if matches!(i.flow, Flow::CondBranch(_))
                    && i.mnemonic.starts_with("b.")
                    && pc.checked_sub(4).is_some_and(|p| h <= p && self.in_dom(p)) =>
            {
                pc - 4
            }
            _ => pc,
        }
    }
    fn inv_regs(&self) -> Vec<usize> {
        (0..32).collect()
    }
    fn arg_regs(&self) -> Vec<usize> {
        (0..8).collect()
    }
    fn entry_var(&self, i: u64) -> bool {
        i < 30
    }
    fn signed_facts(&self) -> bool {
        true
    }
    fn const_needs_w(&self) -> bool {
        true
    }
    fn keep(&self) -> Vec<usize> {
        vec![19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::search::entry_side;

    #[test]
    fn symbolic_fp_keys_preserve_width_order_and_fusion() {
        let a = lit(1);
        let b = lit(2);
        let c = lit(3);
        let mul = fp_term(Op::FloatMul, 8, &[a.clone(), b.clone()]).unwrap();
        assert!(matches!(&*mul, Tm::Uf(17, ..)));
        assert_ne!(
            mul,
            fp_term(Op::FloatMul, 4, &[a.clone(), b.clone()]).unwrap()
        );
        assert_ne!(
            mul,
            fp_term(Op::FloatMul, 8, &[b.clone(), a.clone()]).unwrap()
        );
        let fused = fp_term(Op::FloatMulAdd, 8, &[a, b, c.clone()]).unwrap();
        assert!(matches!(&*fused, Tm::Uf(18, ..)));
        assert_ne!(fused, fp_term(Op::FloatAdd, 8, &[mul, c]).unwrap());
        assert!(fp_term(Op::FloatAdd, 2, &[lit(1), lit(2)]).is_none());
    }

    #[test]
    fn symbolic_scalar_and_vector_accumulates_agree_on_low_lane() {
        let run = |word: u32| {
            let insn =
                nocompiler_arch::decode(&Arch::AArch64, &word.to_le_bytes(), Addr(0x1000)).unwrap();
            let a = A64 {
                code: BTreeMap::from([(0x1000, Ins::lift(insn, None))]),
            };
            let Res::Next(s) = a.sym(
                0x1000,
                &entry_side(NSLOTS, 0x1000),
                &|_, _, _| unreachable!(),
                &|_| true,
            ) else {
                panic!("stuck on {word:#x}")
            };
            s
        };
        let packed = run(0x4e63cc40);
        let scalar = run(0x1f430040);
        for k in 0..8 {
            assert_eq!(
                packed.get(vec_byte_slot(0, k)),
                scalar.get(vec_byte_slot(0, k))
            );
        }
        assert_ne!(
            packed.get(vec_byte_slot(0, 8)),
            scalar.get(vec_byte_slot(0, 8))
        );
        let flags = run(0x1e602040);
        assert!((32..36).all(|i| flags.get(i).is_b()));
    }
}
