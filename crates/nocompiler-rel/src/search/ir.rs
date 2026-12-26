//! Symbolic execution of one lifted instruction (`nocompiler_ir` operations) on a search
//! [`Side`]: the symbolic step of the instruction sets lifted to the IR (AArch64, Thumb-2).
//!
//! The terms are Lean's `Tm`, with the machine's meaning of each operation; they need not have
//! Lean's own symbolic step's shape (the Lean check decides the certificate on its own terms).
//! A value narrower than 8 bytes is a word zero-extended from its width. Flags are conditions,
//! with the comparison they come from (`Tag`), so that a conditional branch after `cmp x, y`
//! reads `x <ₛ y` as Lean's derived flag slots do.

use super::*;
use crate::symbolic::arithmetic::norm::{lin, nf, nf_not, strip32};
use nocompiler_ir::op::{IrOp, Op, Space, Varnode};

/// An ISA's opaque scalar operations, indexed by IR operation and input width.
pub(crate) type FpTerm = fn(Op, u8, &[P]) -> Option<P>;

/// Where the IR's registers live in a side's slots.
pub(crate) struct Layout {
    /// A register offset: its slot, the slot's first byte offset, the slot's width (4 or 8).
    pub slot_of: fn(u64) -> Option<(usize, u64, u8)>,
    /// The flag bytes (N, Z, C, V) and their slots.
    pub flags: [(u64, usize); 4],
    /// The bits of a jump target that address code (Thumb: the low bit selects the set).
    pub code_mask: u64,
    pub fp_term: Option<FpTerm>,
}

#[derive(Clone)]
enum V {
    /// A word, zero-extended from the varnode's width.
    W(P),
    /// A condition (a one-byte boolean).
    C(P, Option<Tag>),
}

const SIGN: u8 = 1; // a = the value whose sign bit this is, size
const SBORROW: u8 = 2; // a - b overflows
const GEU: u8 = 3; // a ≥ᵤ b (the carry of a − b)
const GES: u8 = 4; // a ≥ₛ b

fn mask(t: &P, s: u8) -> P {
    if s >= 8 {
        t.clone()
    } else if s == 4 {
        // Lean's `zx32T`: inner 32-bit extensions stripped first
        match &**t {
            Tm::B2w(_) => t.clone(),
            _ => nf(&rop(ROp::And, &strip32(&lin(t)).to_tm(), &lit(0xffff_ffff))),
        }
    } else {
        nf(&rop(ROp::And, t, &lit((1u64 << (8 * s as u32)) - 1)))
    }
}

/// The signed value of a `s`-byte word.
fn sx(t: &P, s: u8) -> P {
    match s {
        1 => nf(&mk(Tm::Uop(UOp::Sextb, t.clone()))),
        2 => nf(&mk(Tm::Uop(UOp::Sexth, t.clone()))),
        4 => nf(&rwop(RWOp::Addw, t, &lit(0))),
        _ => t.clone(),
    }
}

fn nbr(o: BrOp, a: &P, b: &P) -> P {
    norm(&br(o, a, b))
}

/// `a xor b` (`iff` when `eq`) on conditions, as a comparison of their words.
fn bxor(a: &P, b: &P, eq: bool) -> P {
    nbr(
        if eq { BrOp::Beq } else { BrOp::Bne },
        &nf(&b2w(a)),
        &nf(&b2w(b)),
    )
}

/// `a ∧ b` (`a ∨ b` when `or`) on conditions.
fn band(a: &P, b: &P, or: bool) -> P {
    let o = if or { ROp::Or } else { ROp::And };
    nbr(BrOp::Bne, &nf(&rop(o, &nf(&b2w(a)), &nf(&b2w(b)))), &lit(0))
}

fn same(a: &P, b: &P) -> bool {
    Rc::ptr_eq(&norm(a), &norm(b))
}

struct St<'a> {
    lay: &'a Layout,
    s: Side,
    temps: HashMap<u64, V>,
    low: HashMap<usize, P>,
    /// the byte terms of the values read from byte slots (by term pointer): stored byte by
    /// byte, as Lean's vector stores
    gathers: std::cell::RefCell<HashMap<usize, Vec<P>>>,
}

impl St<'_> {
    fn read(&self, v: Varnode) -> Option<V> {
        match v.space {
            Space::Const => Some(V::W(lit(if v.size >= 8 {
                v.offset
            } else {
                v.offset & ((1u64 << (8 * v.size as u32)) - 1)
            }))),
            Space::Unique => self.temps.get(&v.offset).cloned(),
            Space::Register => {
                if let Some(&(_, slot)) = self.lay.flags.iter().find(|f| f.0 == v.offset) {
                    let t = self.s.regs[slot].clone();
                    if !t.is_b() {
                        return None; // an unknown flag
                    }
                    return Some(V::C(t, self.s.tags[slot].clone()));
                }
                let (slot, base, w) = (self.lay.slot_of)(v.offset)?;
                let d = v.offset - base;
                if w == 1 && v.size > 1 {
                    // byte slots (vector registers): the bytes put together, little-endian
                    let mut acc: Option<P> = None;
                    let mut bytes = Vec::new();
                    for k in 0..v.size as u64 {
                        let (sk, bk, wk) = (self.lay.slot_of)(v.offset + k)?;
                        if wk != 1 || bk != v.offset + k {
                            return None;
                        }
                        let t = self.s.regs[sk].clone();
                        if t.is_b() {
                            return None;
                        }
                        bytes.push(mask(&t, 1));
                        let byte = nf(&sh(ShOp::Slli, &mask(&t, 1), 8 * k));
                        acc = Some(match acc {
                            None => byte,
                            Some(a) => nf(&rop(ROp::Or, &a, &byte)),
                        });
                    }
                    if let Some(a) = &acc {
                        self.gathers
                            .borrow_mut()
                            .insert(Rc::as_ptr(a) as usize, bytes);
                    }
                    return acc.map(V::W);
                }
                if d + v.size as u64 > w as u64 {
                    return None;
                }
                let t = self.s.regs[slot].clone();
                if t.is_b() {
                    return None;
                }
                let t = if d == 0 {
                    t
                } else {
                    nf(&sh(ShOp::Srli, &t, 8 * d))
                };
                Some(V::W(if v.size >= w { t } else { mask(&t, v.size) }))
            }
            _ => None,
        }
    }

    fn write(&mut self, v: Varnode, x: V) -> Option<()> {
        match v.space {
            Space::Unique => {
                self.temps.insert(v.offset, x);
                Some(())
            }
            Space::Register => {
                if let Some(&(_, slot)) = self.lay.flags.iter().find(|f| f.0 == v.offset) {
                    let (c, tag) = match x {
                        V::C(c, t) => (c, t),
                        V::W(t) => (nbr(BrOp::Bne, &t, &lit(0)), None),
                    };
                    self.s.regs[slot] = c;
                    self.s.tags[slot] = tag;
                    return Some(());
                }
                let (slot, base, w) = (self.lay.slot_of)(v.offset)?;
                let d = v.offset - base;
                let t = word(&x);
                if w == 1 && v.size > 1 {
                    // byte slots: each byte of the value
                    for k in 0..v.size as u64 {
                        let (sk, bk, wk) = (self.lay.slot_of)(v.offset + k)?;
                        if wk != 1 || bk != v.offset + k {
                            return None;
                        }
                        // a loaded value: its bytes' one-byte loads (Lean's vector
                        // loads read byte by byte)
                        let byte = match &*t {
                            Tm::Ld(LdOp::Ld | LdOp::Lwu | LdOp::Lhu, m, a) if k < ld_width(&t) => {
                                ld(LdOp::Lbu, m, &nf(&rop(ROp::Add, a, &lit(k))))
                            }
                            _ if k == 0 => mask(&t, 1),
                            _ => mask(&nf(&sh(ShOp::Srli, &t, 8 * k)), 1),
                        };
                        self.s.set(sk, byte);
                    }
                    return Some(());
                }
                if d == 0 && v.size >= w {
                    self.s.set(slot, t);
                } else if d == 0 && v.size == 4 && w == 8 {
                    // the low word; the instruction then clears the high one
                    let old = self.s.regs[slot].clone();
                    let hi = nf(&rop(ROp::And, &old, &lit(0xffff_ffff_0000_0000)));
                    self.s.set(slot, nf(&rop(ROp::Or, &hi, &t)));
                    self.low.insert(slot, t);
                } else if d == 4 && v.size == 4 && w == 8 && matches!(&*t, Tm::Lit(0)) {
                    let lo = match self.low.get(&slot) {
                        Some(l) => l.clone(),
                        None => mask(&self.s.regs[slot], 4),
                    };
                    self.s.set(slot, lo);
                } else if d + v.size as u64 <= w as u64 {
                    // a lane inside the slot: the other bytes kept
                    let bits = 8 * v.size as u32;
                    let m = if bits >= 64 {
                        u64::MAX
                    } else {
                        (1u64 << bits) - 1
                    } << (8 * d);
                    let old = self.s.regs[slot].clone();
                    let keep = nf(&rop(ROp::And, &old, &lit(!m)));
                    let new = nf(&sh(ShOp::Slli, &mask(&t, v.size), 8 * d));
                    self.s.set(slot, nf(&rop(ROp::Or, &keep, &new)));
                    self.low.remove(&slot);
                } else {
                    return None;
                }
                Some(())
            }
            _ => None,
        }
    }
}

fn word(x: &V) -> P {
    match x {
        V::W(t) => t.clone(),
        V::C(c, _) => nf(&b2w(c)),
    }
}

fn cond(x: &V) -> (P, Option<Tag>) {
    match x {
        V::C(c, t) => (c.clone(), t.clone()),
        V::W(t) => (nbr(BrOp::Bne, t, &lit(0)), None),
    }
}

fn tag(kind: u8, a: &P, b: &P, size: u8) -> Option<Tag> {
    Some(Tag {
        kind,
        a: a.clone(),
        b: b.clone(),
        size,
    })
}

/// `x` is the zero flag of `a − b` at `size` bytes.
fn is_zero_of(z: &P, a: &P, b: &P, size: u8) -> bool {
    same(
        z,
        &br(BrOp::Beq, &mask(&rop(ROp::Sub, a, b), size), &lit(0)),
    ) || same(z, &br(BrOp::Beq, a, b))
}

/// The value of a non-branch operation.
fn eval(ir: &IrOp, st: &mut St, ld_: &dyn Fn(LdOp, &P, &P) -> P) -> Option<Option<V>> {
    let out = ir.out;
    let osz = out.map(|o| o.size).unwrap_or(8);
    let inp = |i: usize, st: &St| -> Option<V> { st.read(ir.input(i)?) };
    let isz = |i: usize| ir.input(i).map(|v| v.size).unwrap_or(8);
    let w = |i: usize, st: &St| -> Option<P> { inp(i, st).map(|v| word(&v)) };
    let bin = |o: ROp, st: &St| -> Option<V> {
        Some(V::W(mask(&nf(&rop(o, &w(0, st)?, &w(1, st)?)), osz)))
    };
    let v = match ir.op {
        Op::Copy => inp(0, st)?,
        Op::FloatAdd
        | Op::FloatSub
        | Op::FloatMul
        | Op::FloatMulAdd
        | Op::FloatDiv
        | Op::FloatNeg
        | Op::FloatAbs
        | Op::FloatSqrt
        | Op::FloatConvert
        | Op::FloatEqual
        | Op::FloatLess
        | Op::FloatNan => {
            let fp = st.lay.fp_term?;
            let operands = (0..ir.inputs().len())
                .map(|i| w(i, st))
                .collect::<Option<Vec<_>>>()?;
            let term = fp(ir.op, isz(0), &operands)?;
            if term.is_b() {
                V::C(term, None)
            } else {
                V::W(term)
            }
        }
        Op::Load => {
            let a = w(0, st)?;
            let op = match osz {
                1 => LdOp::Lbu,
                2 => LdOp::Lhu,
                4 => LdOp::Lwu,
                8 => LdOp::Ld,
                _ => return None,
            };
            V::W(ld_(op, &st.s.mem, &a))
        }
        Op::Store => {
            let a = w(0, st)?;
            let x = w(1, st)?;
            let n = isz(1);
            if !matches!(n, 1 | 2 | 4 | 8) {
                return None;
            }
            let bytes = st.gathers.borrow().get(&(Rc::as_ptr(&x) as usize)).cloned();
            match bytes {
                Some(bs) if bs.len() == n as usize => {
                    for (k, b) in bs.iter().enumerate() {
                        let ak = nf(&rop(ROp::Add, &a, &lit(k as u64)));
                        st.s.mem = super::st(1, &st.s.mem, &ak, b);
                    }
                }
                _ => st.s.mem = super::st(n as u64, &st.s.mem, &a, &x),
            }
            return Some(None);
        }
        Op::IntAdd => bin(ROp::Add, st)?,
        Op::IntSub => bin(ROp::Sub, st)?,
        Op::IntMul => bin(ROp::Mul, st)?,
        Op::IntAnd => bin(ROp::And, st)?,
        Op::IntOr => bin(ROp::Or, st)?,
        Op::IntXor => bin(ROp::Xor, st)?,
        Op::IntNot => V::W(mask(&nf(&rop(ROp::Xor, &w(0, st)?, &lit(u64::MAX))), osz)),
        Op::IntNegate => V::W(mask(&nf(&rop(ROp::Sub, &lit(0), &w(0, st)?)), osz)),
        Op::IntLeft | Op::IntRight | Op::IntSRight => {
            let x = w(0, st)?;
            let s = isz(0);
            let bits = 8 * s as u64;
            let y = w(1, st)?;
            let Some(n) = y.as_lit() else {
                // a shift by a register: the IR's meaning (past the width: 0 or the sign)
                let o = match ir.op {
                    Op::IntLeft => ROp::Sll,
                    Op::IntRight => ROp::Srl,
                    _ => ROp::Sra,
                };
                if s != 8 && s != 4 {
                    return None;
                }
                // a 32-bit operand: its low word, zero- or (`sra`) sign-extended, the result masked
                let x = match (s, ir.op) {
                    (8, _) => x,
                    (_, Op::IntSRight) => sx(&x, s),
                    _ => mask(&x, s),
                };
                let r = mask(&nf(&rop(o, &x, &y)), osz);
                let past = if ir.op == Op::IntSRight {
                    mask(&nf(&sh(ShOp::Srai, &x, 63)), osz)
                } else {
                    lit(0)
                };
                return Some(Some(V::W(ite(&nbr(BrOp::Bltu, &y, &lit(bits)), &r, &past))));
            };
            if ir.op == Op::IntSRight {
                let n = n.min(bits - 1);
                V::W(mask(&nf(&sh(ShOp::Srai, &sx(&x, s), n)), osz))
            } else if n >= bits {
                V::W(lit(0))
            } else if ir.op == Op::IntLeft {
                V::W(mask(&nf(&sh(ShOp::Slli, &x, n)), osz))
            } else {
                let r = V::W(nf(&sh(ShOp::Srli, &x, n)));
                if n == bits - 1 {
                    // a sign bit: kept as the condition `x <ₛ 0` (an N flag)
                    return Some(Some(V::C(
                        nbr(BrOp::Blt, &sx(&x, s), &lit(0)),
                        tag(SIGN, &x, &x, s),
                    )));
                }
                r
            }
        }
        Op::IntEqual | Op::IntNotEqual => {
            let (a, b) = (inp(0, st)?, inp(1, st)?);
            // two flags: `N = V` is `a ≥ₛ b` after `cmp a, b`
            if let (V::C(_, Some(n)), V::C(_, Some(v))) = (&a, &b) {
                if n.kind == SIGN
                    && v.kind == SBORROW
                    && same(&n.a, &mask(&rop(ROp::Sub, &v.a, &v.b), v.size))
                {
                    let ge = nbr(BrOp::Bge, &sx(&v.a, v.size), &sx(&v.b, v.size));
                    let c = if ir.op == Op::IntEqual {
                        ge
                    } else {
                        nf_not(&ge)
                    };
                    let t = (ir.op == Op::IntEqual)
                        .then(|| tag(GES, &v.a, &v.b, v.size))
                        .flatten();
                    return Some(Some(V::C(c, t)));
                }
            }
            let c = match (&a, &b) {
                // a sign-bit condition compared with 0
                (V::C(c, t), V::W(z)) | (V::W(z), V::C(c, t)) if matches!(&**z, Tm::Lit(0)) => {
                    let c = if ir.op == Op::IntNotEqual {
                        c.clone()
                    } else {
                        nf_not(c)
                    };
                    return Some(Some(V::C(
                        c,
                        if ir.op == Op::IntNotEqual {
                            t.clone()
                        } else {
                            None
                        },
                    )));
                }
                (V::C(x, _), V::C(y, _)) => bxor(x, y, ir.op == Op::IntEqual),
                _ => {
                    let o = if ir.op == Op::IntEqual {
                        BrOp::Beq
                    } else {
                        BrOp::Bne
                    };
                    nbr(o, &word(&a), &word(&b))
                }
            };
            V::C(c, None)
        }
        Op::IntLess => V::C(nbr(BrOp::Bltu, &w(0, st)?, &w(1, st)?), None),
        Op::IntSLess => {
            let s = isz(0);
            V::C(nbr(BrOp::Blt, &sx(&w(0, st)?, s), &sx(&w(1, st)?, s)), None)
        }
        Op::IntLessEqual => {
            // y ≤ᵤ x: the carry of x − y
            let (y, x) = (w(0, st)?, w(1, st)?);
            V::C(nf_not(&nbr(BrOp::Bltu, &x, &y)), tag(GEU, &x, &y, isz(0)))
        }
        Op::IntSLessEqual => {
            let s = isz(0);
            let (y, x) = (w(0, st)?, w(1, st)?);
            V::C(nf_not(&nbr(BrOp::Blt, &sx(&x, s), &sx(&y, s))), None)
        }
        Op::IntCarry => {
            let (x, y) = (w(0, st)?, w(1, st)?);
            let r = mask(&nf(&rop(ROp::Add, &x, &y)), isz(0));
            V::C(nbr(BrOp::Bltu, &r, &x), None)
        }
        Op::IntSCarry => {
            let s = isz(0);
            let (x, y) = (w(0, st)?, w(1, st)?);
            let r = sx(&mask(&nf(&rop(ROp::Add, &x, &y)), s), s);
            let (xs, ys) = (sx(&x, s), sx(&y, s));
            let lt = nbr(BrOp::Blt, &r, &xs);
            V::C(bxor(&nbr(BrOp::Blt, &ys, &lit(0)), &lt, false), None)
        }
        Op::IntSBorrow => {
            let s = isz(0);
            let (x, y) = (w(0, st)?, w(1, st)?);
            let n = nbr(
                BrOp::Blt,
                &sx(&mask(&nf(&rop(ROp::Sub, &x, &y)), s), s),
                &lit(0),
            );
            let lt = nbr(BrOp::Blt, &sx(&x, s), &sx(&y, s));
            V::C(bxor(&n, &lt, false), tag(SBORROW, &x, &y, s))
        }
        Op::IntZExt => match inp(0, st)? {
            V::C(c, _) => V::W(nf(&b2w(&c))),
            x => x,
        },
        Op::IntSExt => V::W(mask(&sx(&w(0, st)?, isz(0)), osz)),
        Op::BoolNot => {
            let (c, _) = cond(&inp(0, st)?);
            V::C(nf_not(&c), None)
        }
        Op::BoolAnd | Op::BoolOr | Op::BoolXor => {
            let ((a, ta), (b, tb)) = (cond(&inp(0, st)?), cond(&inp(1, st)?));
            if ir.op == Op::BoolAnd {
                // `C ∧ ¬Z` after `cmp x, y`: x >ᵤ y; `¬Z ∧ GE`: x >ₛ y
                let pick = |t: &Option<Tag>, other: &P, k: u8| -> Option<P> {
                    let t = t.as_ref()?;
                    if t.kind != k {
                        return None;
                    }
                    let (zc, zpol) = lit_of(other);
                    if zpol || !is_zero_of(&zc, &t.a, &t.b, t.size) {
                        return None;
                    }
                    Some(if k == GEU {
                        nbr(BrOp::Bltu, &t.b, &t.a)
                    } else {
                        nbr(BrOp::Blt, &sx(&t.b, t.size), &sx(&t.a, t.size))
                    })
                };
                for (t, o) in [(&ta, &b), (&tb, &a)] {
                    for k in [GEU, GES] {
                        if let Some(c) = pick(t, o, k) {
                            return Some(Some(V::C(c, None)));
                        }
                    }
                }
            }
            let c = match ir.op {
                Op::BoolAnd => band(&a, &b, false),
                Op::BoolOr => band(&a, &b, true),
                _ => bxor(&a, &b, false),
            };
            V::C(c, None)
        }
        Op::PopCount | Op::LzCount => {
            let x = w(0, st)?;
            let o = match (ir.op, isz(0)) {
                (Op::PopCount, 8) => UOp::Cpop,
                (Op::PopCount, 4) => UOp::Cpopw,
                (Op::LzCount, 8) => UOp::Clz,
                (Op::LzCount, 4) => UOp::Clzw,
                _ => return None,
            };
            V::W(mask(&nf(&mk(Tm::Uop(o, x))), osz))
        }
        Op::IntDiv | Op::IntRem | Op::IntSDiv | Op::IntSRem => {
            if isz(0) != 8 {
                return None;
            }
            let (x, y) = (w(0, st)?, w(1, st)?);
            let o = match ir.op {
                Op::IntDiv => ROp::Divu,
                Op::IntRem => ROp::Remu,
                Op::IntSDiv => ROp::Div,
                _ => ROp::Rem,
            };
            V::W(nf(&rop(o, &x, &y)))
        }
        Op::IntMulHigh | Op::IntSMulHigh => {
            if isz(0) != 8 {
                return None;
            }
            let o = if ir.op == Op::IntMulHigh {
                ROp::Mulhu
            } else {
                ROp::Mulh
            };
            V::W(nf(&rop(o, &w(0, st)?, &w(1, st)?)))
        }
        Op::SubPiece => {
            let x = w(0, st)?;
            let k = w(1, st)?.as_lit()?;
            let t = if k == 0 {
                x
            } else {
                nf(&sh(ShOp::Srli, &x, 8 * k))
            };
            V::W(mask(&t, osz))
        }
        Op::Piece => {
            let (hi, lo) = (w(0, st)?, w(1, st)?);
            if isz(0) as u32 + isz(1) as u32 > 8 {
                return None;
            }
            V::W(nf(&rop(
                ROp::Or,
                &nf(&sh(ShOp::Slli, &hi, 8 * isz(1) as u64)),
                &lo,
            )))
        }
        _ => return None,
    };
    Some(Some(v))
}

/// One instruction: its lifted operations from `s` at `pc`; `next` is the following address,
/// `ra` the slot whose entry value is the return address, `in_dom` the code region.
#[allow(clippy::too_many_arguments)]
pub(crate) fn step(
    lay: &Layout,
    ops: &[IrOp],
    pc: u64,
    next: u64,
    s: &Side,
    ra: usize,
    in_dom: &dyn Fn(u64) -> bool,
    ld_: &dyn Fn(LdOp, &P, &P) -> P,
) -> Res {
    let mut st = St {
        lay,
        s: s.clone(),
        temps: HashMap::new(),
        low: HashMap::new(),
        gathers: Default::default(),
    };
    let jump = |st: &St, t: &P| -> Option<Option<u64>> {
        let t = norm(t);
        if let Some(a) = t.as_lit() {
            let a = a & lay.code_mask;
            return in_dom(a).then_some(Some(a));
        }
        // the entry return address, also read as a 32-bit word (Thumb: `bx lr`)
        let t = match &*t {
            Tm::Rop(ROp::And, x, m) | Tm::Rop(ROp::And, m, x)
                if lay.code_mask != u64::MAX
                    && matches!(m.as_lit(), Some(0xffff_ffff | 0xffff_fffe)) =>
            {
                x.clone()
            }
            _ => t,
        };
        if Rc::ptr_eq(&t, &var(ra as u64)) {
            return Some(None);
        }
        let _ = st;
        None
    };
    let dbg = std::env::var_os("REL_SEARCH_IR").is_some();
    for (i, ir) in ops.iter().enumerate() {
        let last = i + 1 == ops.len();
        if dbg {
            eprintln!("ir {pc:#x}: {ir:?}");
        }
        match ir.op {
            Op::Unimplemented | Op::Undefine => return Res::Stuck,
            Op::Branch => {
                let Some(t) = ir.input(0).and_then(|v| v.value()) else {
                    return Res::Stuck;
                };
                if !last || !in_dom(t) {
                    return Res::Stuck;
                }
                st.s.pc = Some(t);
                return Res::Next(st.s);
            }
            Op::CBranch => {
                let Some(t) = ir.input(0).and_then(|v| v.value()) else {
                    return Res::Stuck;
                };
                let Some(c) = ir.input(1).and_then(|v| st.read(v)) else {
                    return Res::Stuck;
                };
                // a skip of the rest of the instruction (an IT-conditional `pop {…, pc}`): the
                // skip, or the rest of the operations
                if !last && t == next {
                    let (c, _) = cond(&c);
                    let mut a = st.s.clone();
                    a.pc = Some(next);
                    let nc = crate::symbolic::term::bnot(&c);
                    let and =
                        |d: &P| crate::search::ite(&nc, d, &crate::symbolic::term::blit(false));
                    let rest = step(lay, &ops[i + 1..], pc, next, &st.s, ra, in_dom, ld_);
                    return match rest {
                        Res::Next(b) => Res::Fork(c, a, b),
                        Res::Fork(d, x, y) => Res::Cases(vec![
                            (c, a),
                            (and(&d), x),
                            (and(&crate::symbolic::term::bnot(&d)), y),
                        ]),
                        Res::Cases(bs) => Res::Cases(
                            std::iter::once((c, a))
                                .chain(bs.into_iter().map(|(d, x)| (and(&d), x)))
                                .collect(),
                        ),
                        _ => Res::Stuck,
                    };
                }
                if !last || !in_dom(t) {
                    return Res::Stuck;
                }
                let (c, _) = cond(&c);
                let mut a = st.s.clone();
                a.pc = Some(t);
                let mut b = st.s;
                b.pc = Some(next);
                return Res::Fork(c, a, b);
            }
            Op::BranchInd | Op::Return | Op::Call | Op::CallInd => {
                let Some(t) = ir.input(0).and_then(|v| st.read(v)) else {
                    return Res::Stuck;
                };
                if !last {
                    return Res::Stuck;
                }
                match jump(&st, &word(&t)) {
                    Some(p) => {
                        st.s.pc = p;
                        return Res::Next(st.s);
                    }
                    None => {
                        if dbg {
                            eprintln!("ir {pc:#x}: jump to {:?}", word(&t));
                        }
                        return Res::Stuck;
                    }
                }
            }
            _ => match eval(ir, &mut st, ld_) {
                None => return Res::Stuck,
                Some(None) => {}
                Some(Some(v)) => match ir.out {
                    Some(o) => {
                        if st.write(o, v).is_none() {
                            return Res::Stuck;
                        }
                    }
                    None => return Res::Stuck,
                },
            },
        }
    }
    st.s.pc = Some(next);
    Res::Next(st.s)
}

/// The bytes a zero-extending load reads.
fn ld_width(t: &P) -> u64 {
    match &**t {
        Tm::Ld(LdOp::Ld, ..) => 8,
        Tm::Ld(LdOp::Lwu, ..) => 4,
        Tm::Ld(LdOp::Lhu, ..) => 2,
        _ => 1,
    }
}
