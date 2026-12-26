//! The loop's shape for `--approx`, read from the instructions (not trusted: the checker decides):
//! the trip-count register, the arrays the loop reads, the accumulator's vector register and its
//! lanes. Used for whatever `--fp-trip N`, `--fp-elem B` leave out (`approx::fill`).

use nocompiler_arch::{Flow, Insn, Lanes, Operand, RegClass};
use nocompiler_core::{Addr, Arch};

use crate::equivalence::Side;

/// One side's loop, as its instructions show it.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Shape {
    /// The register `subs xN, xN, #k` counts down.
    pub counter: Option<u8>,
    /// The counter's step `k`.
    pub step: Option<u64>,
    /// The base registers of the floating-point loads (in order of first use).
    pub arrays: Vec<u8>,
    /// The accumulator: its vector register and its lanes (1: scalar, 2: `.2d`/`.2s`, 4: `.4s`).
    pub acc: Option<(u8, u32)>,
    /// A second loop (a remainder) entered also from before the first one: a branch there to
    /// between the first loop's end and the second's head (too few elements, a runtime check of
    /// the arrays overlapping).
    pub second_entry: bool,
    /// Every accumulator (an unrolled loop keeps several), in order of first use.
    pub accs: Vec<(u8, u32)>,
    /// The loop's head (the backward branch's target) and its backward branch.
    pub head: u64,
    pub tail: u64,
}

fn decode_all(side: &Side) -> Vec<Insn> {
    let start = ((side.entry - side.base) / 4) as usize;
    let n = (side.size / 4) as usize;
    side.words
        .iter()
        .skip(start)
        .take(n)
        .enumerate()
        .filter_map(|(i, w)| {
            nocompiler_arch::decode(
                &Arch::AArch64,
                &w.to_le_bytes(),
                Addr(side.entry + 4 * i as u64),
            )
        })
        .collect()
}

fn vreg(op: &Operand) -> Option<(u8, u32)> {
    match op {
        Operand::Reg(r) if r.class == RegClass::Vec => Some((r.num, 1)),
        Operand::Vector(n, l) => Some((
            *n,
            match l {
                Lanes::D2 | Lanes::S2 => 2,
                Lanes::S4 => 4,
                _ => 1,
            },
        )),
        _ => None,
    }
}

fn gpr(op: &Operand) -> Option<u8> {
    match op {
        Operand::Reg(r) if r.class == RegClass::Gpr => Some(r.num),
        _ => None,
    }
}

/// A vector `fadd`/`fmla` (`.2s`/`.4s`/`.2d`), from its encoding (the decoder covers the scalar
/// forms only): `0 Q 0 01110 0 sz 1 Rm opcode 1 Rn Rd`, an accumulator when it reads `Rd`.
fn vec_acc(w: u32) -> Option<(u8, u32)> {
    let fmla = w & 0xBFA0_FC00 == 0x0E20_CC00;
    let fadd = w & 0xBFA0_FC00 == 0x0E20_D400;
    if !(fmla || fadd) {
        return None;
    }
    let (rd, rn, rm) = (
        (w & 31) as u8,
        ((w >> 5) & 31) as u8,
        ((w >> 16) & 31) as u8,
    );
    let lanes = match ((w >> 30) & 1, (w >> 22) & 1) {
        (1, 0) => 4,
        (0, 1) => return None,
        _ => 2,
    };
    (fmla || rd == rn || rd == rm).then_some((rd, lanes))
}

/// The shape of the side's (first) loop.
pub fn shape(side: &Side) -> Option<Shape> {
    shapes(side).into_iter().next()
}

/// Every loop of the side, in address order (`-O3`: an unrolled main loop, then a remainder
/// loop): each body runs from a backward conditional branch's target to the branch.
pub fn shapes(side: &Side) -> Vec<Shape> {
    let insns = decode_all(side);
    insns
        .iter()
        .filter_map(|i| match i.flow {
            Flow::CondBranch(t) if t.get() < i.addr.get() && t.get() >= side.entry => {
                Some((t.get(), i.addr.get()))
            }
            _ => None,
        })
        .map(|(lo, hi)| loop_shape(side, &insns, lo, hi))
        .collect()
}

fn loop_shape(side: &Side, insns: &[Insn], lo: u64, hi: u64) -> Shape {
    let mut s = Shape {
        head: lo,
        tail: hi,
        ..Shape::default()
    };
    let lo2 = insns.iter().find_map(|i| match i.flow {
        Flow::CondBranch(t) if t.get() < i.addr.get() && t.get() > hi => Some(t.get()),
        _ => None,
    });
    if let Some(lo2) = lo2 {
        s.second_entry = insns.iter().any(|i| {
            i.addr.get() < lo
                && matches!(i.flow, Flow::CondBranch(t) | Flow::Branch(t)
                    if hi < t.get() && t.get() <= lo2)
        });
    }
    // registers written before the loop: a `mov` copy of another register, or computed
    let mut pre: Vec<(u8, Option<u8>)> = Vec::new();
    for i in insns.iter().filter(|i| i.addr.get() < lo) {
        let ops = i.operands();
        let Some(d) = ops.first().and_then(gpr) else {
            continue;
        };
        if matches!(
            i.mnemonic,
            "cmp" | "cmn" | "tst" | "str" | "stur" | "stp" | "cbz" | "cbnz"
        ) {
            continue;
        }
        let src = match (i.mnemonic, ops.get(1).and_then(gpr)) {
            ("mov", Some(a)) if ops.len() == 2 => {
                pre.iter().rev().find(|q| q.0 == a).map_or(Some(a), |q| q.1)
            }
            _ => None,
        };
        pre.push((d, src));
    }
    let entry_reg = |b: u8| pre.iter().rev().find(|q| q.0 == b).map_or(Some(b), |q| q.1);
    let start = ((side.entry - side.base) / 4) as usize;
    for k in ((lo - side.entry) / 4)..=((hi - side.entry) / 4) {
        if let Some(acc) = side.words.get(start + k as usize).and_then(|w| vec_acc(*w)) {
            s.acc.get_or_insert(acc);
            if !s.accs.contains(&acc) {
                s.accs.push(acc);
            }
        }
    }
    for i in insns
        .iter()
        .filter(|i| lo <= i.addr.get() && i.addr.get() <= hi)
    {
        let ops = i.operands();
        match i.mnemonic {
            "subs" if ops.len() == 3 => {
                if let (Some(d), Some(a), Operand::Imm(_) | Operand::UImm(_)) =
                    (gpr(&ops[0]), gpr(&ops[1]), &ops[2])
                {
                    if d == a && s.counter.is_none() {
                        s.counter = Some(d);
                        s.step = match &ops[2] {
                            Operand::Imm(k) => u64::try_from(*k).ok(),
                            Operand::UImm(k) => Some(*k),
                            _ => None,
                        };
                    }
                }
            }
            "ldr" | "ldur" | "ldp" | "ld1" => {
                if ops.first().and_then(vreg).is_some() {
                    for op in ops {
                        if let Operand::Mem(m) = op {
                            if let Some(b) = m
                                .base
                                .filter(|b| b.class == RegClass::Gpr)
                                .and_then(|b| entry_reg(b.num))
                            {
                                if !s.arrays.contains(&b) {
                                    s.arrays.push(b);
                                }
                            }
                        }
                    }
                }
            }
            // an accumulator: the destination is also an operand (`fmla`: always)
            "fadd" | "fmla" | "fmadd" => {
                if let Some((d, lanes)) = ops.first().and_then(vreg) {
                    let is_d = |o: &Operand| vreg(o).map(|v| v.0) == Some(d);
                    let reads = match i.mnemonic {
                        "fmla" => true,
                        "fmadd" => ops.get(3).is_some_and(is_d),
                        _ => ops[1..].iter().any(is_d),
                    };
                    if reads {
                        s.acc.get_or_insert((d, lanes));
                        if !s.accs.contains(&(d, lanes)) {
                            s.accs.push((d, lanes));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    s
}

#[cfg(test)]
mod tests {
    use super::vec_acc;

    #[test]
    fn vector_accumulators() {
        // fadd v0.2d, v0.2d, v1.2d; fmla v0.4s, v1.4s, v2.4s; fadd v3.2s, v3.2s, v1.2s
        assert_eq!(vec_acc(0x4E61_D400), Some((0, 2)));
        assert_eq!(vec_acc(0x4E22_CC20), Some((0, 4)));
        assert_eq!(vec_acc(0x0E21_D463), Some((3, 2)));
        // fadd v0.2d, v1.2d, v2.2d (no accumulator); fmul v1.2d, v1.2d, v2.2d
        assert_eq!(vec_acc(0x4E62_D420), None);
        assert_eq!(vec_acc(0x6E62_DC21), None);
    }
}
