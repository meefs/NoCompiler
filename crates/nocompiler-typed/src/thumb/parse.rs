//! Typed Thumb-2 assembly parser: labels, `#:` annotations (shared grammar with Thumb register
//! names), directives, and ARMv7E-M / Thumb-2 instructions.

use crate::language::syntax::{Annot, SInv, SSig, parse_annot_for};
use crate::target::Target;
use std::collections::BTreeMap;

/// Effects of the single-result DSP instructions in PureOp.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DspEffect {
    Packed,
    StickyQ,
}

/// ARMv7E-M condition codes (matching `ISA.Armv7EM.Cond`, 4-bit encoding).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cond {
    Eq = 0,
    Ne = 1,
    Cs = 2,
    Cc = 3,
    Mi = 4,
    Pl = 5,
    Vs = 6,
    Vc = 7,
    Hi = 8,
    Ls = 9,
    Ge = 10,
    Lt = 11,
    Gt = 12,
    Le = 13,
    Al = 14,
}

impl Cond {
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "eq" => Some(Self::Eq),
            "ne" => Some(Self::Ne),
            "cs" | "hs" => Some(Self::Cs),
            "cc" | "lo" => Some(Self::Cc),
            "mi" => Some(Self::Mi),
            "pl" => Some(Self::Pl),
            "vs" => Some(Self::Vs),
            "vc" => Some(Self::Vc),
            "hi" => Some(Self::Hi),
            "ls" => Some(Self::Ls),
            "ge" => Some(Self::Ge),
            "lt" => Some(Self::Lt),
            "gt" => Some(Self::Gt),
            "le" => Some(Self::Le),
            "al" => Some(Self::Al),
            _ => None,
        }
    }

    pub fn from_u8(c: u8) -> Option<Self> {
        match c {
            0 => Some(Self::Eq),
            1 => Some(Self::Ne),
            2 => Some(Self::Cs),
            3 => Some(Self::Cc),
            4 => Some(Self::Mi),
            5 => Some(Self::Pl),
            6 => Some(Self::Vs),
            7 => Some(Self::Vc),
            8 => Some(Self::Hi),
            9 => Some(Self::Ls),
            10 => Some(Self::Ge),
            11 => Some(Self::Lt),
            12 => Some(Self::Gt),
            13 => Some(Self::Le),
            14 => Some(Self::Al),
            _ => None,
        }
    }

    pub fn invert(self) -> Self {
        Self::from_u8((self as u8) ^ 1).unwrap_or(Self::Al)
    }
}

/// Addressing mode for single-register Thumb-2 loads and stores.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AddrMode {
    /// `[rn, #imm]`
    Offset { rn: u8, imm: i64 },
    /// `[rn, #imm]!`
    PreIndex { rn: u8, imm: i64 },
    /// `[rn], #imm`
    PostIndex { rn: u8, imm: i64 },
    /// `[rn, rm{, lsl #shift}]`
    RegOffset { rn: u8, rm: u8, shift: u8 },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ShiftKind {
    Lsl,
    Lsr,
    Asr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Instr {
    Nop,
    /// `dmb sy` / `dsb sy` / `isb sy`: no architectural effect in the single-core memory model
    /// (Lean `Instr.barrier`; docs/implementation/isa.md, §3.2).
    Barrier,
    Udf,
    MovImm {
        rd: u8,
        imm: i64,
        set_flags: bool,
    },
    MovReg {
        rd: u8,
        rm: u8,
        set_flags: bool,
    },
    Movw {
        rd: u8,
        imm: u16,
    },
    Movt {
        rd: u8,
        imm: u16,
    },
    AddImm {
        rd: u8,
        rn: u8,
        imm: i64,
        set_flags: bool,
    },
    SubImm {
        rd: u8,
        rn: u8,
        imm: i64,
        set_flags: bool,
    },
    AddReg {
        rd: u8,
        rn: u8,
        rm: u8,
        shift: Option<(ShiftKind, u8)>,
        set_flags: bool,
    },
    SubReg {
        rd: u8,
        rn: u8,
        rm: u8,
        shift: Option<(ShiftKind, u8)>,
        set_flags: bool,
    },
    RsbImm {
        rd: u8,
        rn: u8,
        imm: i64,
        set_flags: bool,
    },
    CmpImm {
        rn: u8,
        imm: i64,
    },
    CmpReg {
        rn: u8,
        rm: u8,
    },
    CmnImm {
        rn: u8,
        imm: i64,
    },
    CmnReg {
        rn: u8,
        rm: u8,
    },
    /// SSAT/USAT can set sticky Q, but leave NZCV unchanged.
    Saturate {
        rd: u8,
    },
    /// Bitwise / shift / mul / extend / DSP producing an opaque (or shifted) 32-bit value.
    PureOp {
        rd: u8,
        set_flags: bool,
        dsp: Option<DspEffect>,
        /// `Some((kind, rn, amount))` for `lsl`/`lsr`/`asr rd, rn, #amount` (`lsl` amounts
        /// `0..32`, `lsr`/`asr` amounts `1..=32`).
        shift_imm: Option<(ShiftKind, u8, u8)>,
        /// `udiv`/`sdiv`: the model faults on a zero divisor, so these need a divisor proof.
        divide: bool,
        /// `Some((rn, mask_bits))` for `and rd, rn, #(2^k - 1)` / `uxtb` / `uxth`.
        clear_mask: bool,
        mask_nonnegative: bool,
        mask_reg: Option<(u8, u8)>,
        zero_mask: Option<(u8, u8)>,
    },
    /// Flag-setting test without writing a register (`tst`).
    TestFlags,
    /// `cmp`/`cmn` with a shifted register operand (`cmp.w r3, r2, lsl #2`). The flags of
    /// `cmp rn, rm, lsl #k` are tracked as a comparison with `rm * 2^k` (the Lean affine operand
    /// of `shl`); those of another shift, or of `cmn`, are not.
    CmpShifted {
        rn: u8,
        rm: u8,
        shift: ShiftKind,
        amount: u8,
        cmn: bool,
    },
    Load {
        rt: u8,
        width: u8,
        align: u8,
        signed: bool,
        mode: AddrMode,
    },
    Store {
        rt: u8,
        width: u8,
        align: u8,
        mode: AddrMode,
    },
    Ldrd {
        rt: u8,
        rt2: u8,
        mode: AddrMode,
    },
    Strd {
        rt: u8,
        rt2: u8,
        mode: AddrMode,
    },
    /// `ldm rn{!}, {..}` (increment after): words at rn, rn + 4, .. into the listed registers in
    /// ascending order, then `rn += 4 * n` with `!`. No pc or sp in the list.
    Ldm {
        rn: u8,
        regs: Vec<u8>,
        writeback: bool,
    },
    /// `stm rn{!}, {..}` (increment after): the listed registers to rn, rn + 4, .., then the
    /// writeback.
    Stm {
        rn: u8,
        regs: Vec<u8>,
        writeback: bool,
    },
    /// `ldrex{b,h} rt, [rn{, #imm}]`: a load (the Lean `ldrex` also sets the local exclusive
    /// monitor, which the typed state does not track).
    Ldrex {
        rt: u8,
        rn: u8,
        imm: i64,
        width: u8,
    },
    /// `strex{b,h} rd, rt, [rn{, #imm}]`: either stores `rt` and writes 0 to `rd`, or stores
    /// nothing and writes 1 (the Lean `strex`, by the monitor).
    Strex {
        rd: u8,
        rt: u8,
        rn: u8,
        imm: i64,
        width: u8,
    },
    /// `clrex`: clears the local exclusive monitor (no typed effect).
    Clrex,
    /// `mrs rd, primask`: `rd` gets PRIMASK, 0 or 1.
    Mrs {
        rd: u8,
    },
    /// `msr primask, rn`: sets PRIMASK (no typed effect; the model has no exceptions).
    Msr {
        rn: u8,
    },
    /// `cpsid i` / `cpsie i`: sets / clears PRIMASK (no typed effect). Not in an IT block.
    Cps,
    Push {
        regs: Vec<u8>,
    },
    Pop {
        regs: Vec<u8>,
        pop_pc: bool,
    },
    B {
        target: String,
    },
    BCond {
        cond: Cond,
        target: String,
    },
    Cbz {
        nz: bool,
        rn: u8,
        target: String,
    },
    Bl {
        target: String,
    },
    /// `blx rm`: a call through a register. The target is resolved by the checker, as the
    /// Lean `ValueFlow.calleePointer`, to a callee whose entry plus one (the Thumb bit) the
    /// register is known to hold.
    Blx {
        rm: u8,
    },
    Bx {
        rm: u8,
        cond: Option<Cond>,
    },
    It {
        first_cond: Cond,
        /// Initial 8-bit `ITSTATE` value `(first_cond << 4) | mask`.
        it_state: u8,
    },
    /// Two destinations of a long multiply or multiply-accumulate.
    MulLong {
        dsp: bool,
        lo: u8,
        hi: u8,
    },
    /// An instruction in an IT block, executed when `cond` holds (`movhi r0, r3`, `lsleq r2,
    /// r2, #2`): any instruction that does not change the control flow (`predicable`), and a
    /// `pop {.., pc}` in the last slot.
    Predicated {
        cond: Cond,
        instr: Box<Instr>,
    },
}

/// The `ITSTATE` before each instruction an IT block covers (the Lean `Ty.it` of that point),
/// keyed by instruction index; instructions outside IT blocks have `ITSTATE = 0`.
pub fn it_states(instrs: &[PInstr]) -> std::collections::BTreeMap<usize, u8> {
    let mut states = std::collections::BTreeMap::new();
    for (index, p) in instrs.iter().enumerate() {
        if let Instr::It { it_state, .. } = p.instr {
            let mut state = it_state;
            let mut slot = index + 1;
            while state & 0xF != 0 && slot <= index + 4 {
                states.insert(slot, state);
                state = if state & 0x7 == 0 {
                    0
                } else {
                    (state & 0xE0) | ((state << 1) & 0x1F)
                };
                slot += 1;
            }
        }
    }
    states
}

/// The conditions of the instructions an IT block covers, from its initial `ITSTATE`
/// (Armv7-M ARM A7.3: the condition is `ITSTATE[7:4]`; the state advances by shifting
/// `ITSTATE[4:0]` left until `ITSTATE[2:0]` is zero).
pub fn it_conditions(it_state: u8) -> Vec<Cond> {
    let mut state = it_state;
    let mut conds = Vec::new();
    while state & 0xF != 0 && conds.len() < 4 {
        conds.extend(Cond::from_u8(state >> 4));
        state = if state & 0x7 == 0 {
            0
        } else {
            (state & 0xE0) | ((state << 1) & 0x1F)
        };
    }
    conds
}

impl Instr {
    pub fn is_dsp(&self) -> bool {
        matches!(
            self,
            Instr::PureOp { dsp: Some(_), .. } | Instr::MulLong { dsp: true, .. }
        ) || matches!(self, Instr::Predicated { instr, .. } if instr.is_dsp())
    }

    /// Rough byte width when no linked ELF is supplied (2 or 4).
    pub fn estimated_width(&self) -> u64 {
        match self {
            Instr::Movw { .. }
            | Instr::Movt { .. }
            | Instr::Ldrd { .. }
            | Instr::Strd { .. }
            | Instr::Bl { .. }
            | Instr::Barrier
            | Instr::Ldrex { .. }
            | Instr::Strex { .. }
            | Instr::Clrex
            | Instr::Mrs { .. }
            | Instr::Msr { .. }
            | Instr::MulLong { .. } => 4,
            Instr::PureOp { dsp: Some(_), .. } | Instr::Saturate { .. } => 4,
            Instr::Load {
                mode: AddrMode::PreIndex { .. } | AddrMode::PostIndex { .. },
                ..
            }
            | Instr::Store {
                mode: AddrMode::PreIndex { .. } | AddrMode::PostIndex { .. },
                ..
            } => 4,
            _ => 2,
        }
    }
}

#[derive(Clone, Debug)]
pub struct PInstr {
    pub line: usize,
    pub instr: Instr,
    pub annots: Vec<(usize, Annot)>,
}

#[derive(Clone, Debug)]
pub struct Func {
    pub name: String,
    pub line: usize,
    pub instrs: Vec<PInstr>,
    pub labels: BTreeMap<String, usize>,
}

#[derive(Clone, Debug)]
pub struct Program {
    pub sigs: Vec<(SSig, usize)>,
    pub funcs: Vec<Func>,
    pub invs: Vec<(usize, SInv)>,
}

#[derive(Clone, Debug)]
pub struct ParseError {
    pub line: usize,
    pub msg: String,
}

fn parse_reg(s: &str) -> Option<u8> {
    Target::Thumb.parse_reg(s.trim()).map(|r| r.0)
}

fn parse_reg_or_pc(s: &str) -> Option<u8> {
    let t = s.trim();
    if t == "pc" || t == "r15" {
        return Some(15);
    }
    parse_reg(t)
}

fn parse_imm(s: &str) -> Option<i64> {
    let t = s.trim().strip_prefix('#').unwrap_or(s.trim()).trim();
    let (neg, rest) = match t.strip_prefix('-') {
        Some(r) => (true, r.trim()),
        None => (false, t.strip_prefix('+').unwrap_or(t).trim()),
    };
    let val = if let Some(h) = rest.strip_prefix("0x").or_else(|| rest.strip_prefix("0X")) {
        i64::from_str_radix(h, 16).ok()?
    } else {
        rest.parse::<i64>().ok()?
    };
    Some(if neg { -val } else { val })
}

/// Split operand text on top-level commas (not inside `[...]` or `{...}`).
fn split_ops(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '[' | '{' => depth += 1,
            ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(s[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    let tail = s[start..].trim();
    if !tail.is_empty() {
        out.push(tail);
    }
    out
}

fn parse_addr_mode(ops: &[&str]) -> Result<AddrMode, String> {
    if ops.is_empty() {
        return Err("missing memory operand".into());
    }
    if ops.len() == 2 && ops[0].starts_with('[') && ops[0].ends_with(']') {
        // Post-indexed `[rn], #imm`
        let inner = &ops[0][1..ops[0].len() - 1];
        let rn = parse_reg(inner).ok_or_else(|| format!("bad base register '{inner}'"))?;
        let imm = parse_imm(ops[1]).ok_or_else(|| format!("bad post-index offset '{}'", ops[1]))?;
        return Ok(AddrMode::PostIndex { rn, imm });
    }
    if ops.len() != 1 {
        return Err(format!("unsupported memory operand '{}'", ops.join(", ")));
    }
    let raw = ops[0].trim();
    let (pre_index, bracketed) = match raw.strip_suffix('!') {
        Some(b) => (true, b.trim()),
        None => (false, raw),
    };
    let inner = bracketed
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(|| format!("expected [...] memory operand, got '{raw}'"))?;
    let parts = split_ops(inner);
    match parts.as_slice() {
        [r] => {
            let rn = parse_reg(r).ok_or_else(|| format!("bad base register '{r}'"))?;
            Ok(AddrMode::Offset { rn, imm: 0 })
        }
        [r, off] => {
            let rn = parse_reg(r).ok_or_else(|| format!("bad base register '{r}'"))?;
            if let Some(imm) = parse_imm(off) {
                Ok(if pre_index {
                    AddrMode::PreIndex { rn, imm }
                } else {
                    AddrMode::Offset { rn, imm }
                })
            } else if let Some(rm) = parse_reg(off) {
                if pre_index {
                    return Err("pre-indexed register offset not supported".into());
                }
                Ok(AddrMode::RegOffset { rn, rm, shift: 0 })
            } else {
                Err(format!("bad memory offset '{off}'"))
            }
        }
        [r, m, sh] => {
            let rn = parse_reg(r).ok_or_else(|| format!("bad base register '{r}'"))?;
            let rm = parse_reg(m).ok_or_else(|| format!("bad index register '{m}'"))?;
            let mut sh_parts = sh.split_whitespace();
            let op = sh_parts.next().unwrap_or("");
            let amt_s = sh_parts.next().unwrap_or("");
            if !op.eq_ignore_ascii_case("lsl") {
                return Err(format!("unsupported index shift '{sh}'"));
            }
            let shift = parse_imm(amt_s)
                .and_then(|v| u8::try_from(v).ok())
                .filter(|&v| v <= 3)
                .ok_or_else(|| format!("bad lsl shift amount '{amt_s}'"))?;
            Ok(AddrMode::RegOffset { rn, rm, shift })
        }
        _ => Err(format!("unsupported addressing mode '{raw}'")),
    }
}

fn parse_reg_list(s: &str) -> Result<(Vec<u8>, bool), String> {
    let inner = s
        .trim()
        .strip_prefix('{')
        .and_then(|x| x.strip_suffix('}'))
        .ok_or_else(|| format!("expected register list {{...}}, got '{s}'"))?;
    let mut regs = Vec::new();
    let mut pop_pc = false;
    for part in inner.split(',') {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        if let Some((a, b)) = p.split_once('-') {
            let lo = parse_reg_or_pc(a).ok_or_else(|| format!("bad register '{a}'"))?;
            let hi = parse_reg_or_pc(b).ok_or_else(|| format!("bad register '{b}'"))?;
            if lo > hi {
                return Err(format!("invalid register range '{p}'"));
            }
            for r in lo..=hi {
                if r == 15 {
                    pop_pc = true;
                } else {
                    regs.push(r);
                }
            }
        } else {
            let r = parse_reg_or_pc(p).ok_or_else(|| format!("bad register '{p}'"))?;
            if r == 15 {
                pop_pc = true;
            } else {
                regs.push(r);
            }
        }
    }
    regs.sort_unstable();
    regs.dedup();
    Ok((regs, pop_pc))
}

fn parse_shift(s: &str) -> Result<(ShiftKind, u8), String> {
    let mut it = s.split_whitespace();
    let k = match it.next().unwrap_or("").to_ascii_lowercase().as_str() {
        "lsl" => ShiftKind::Lsl,
        "lsr" => ShiftKind::Lsr,
        "asr" => ShiftKind::Asr,
        other => return Err(format!("unsupported shift '{other}'")),
    };
    let amt = parse_imm(it.next().unwrap_or(""))
        .and_then(|v| u8::try_from(v).ok())
        .filter(|&v| v < 32)
        .ok_or_else(|| format!("bad shift amount in '{s}'"))?;
    Ok((k, amt))
}

fn encode_it_state(mn: &str, cond: Cond) -> Option<u8> {
    let pat = mn.strip_prefix("it")?;
    if pat.len() > 3 || !pat.chars().all(|c| c == 't' || c == 'e') {
        return None;
    }
    let cond_bit0 = (cond as u8) & 1;
    let mut mask: u8 = 0;
    for (i, ch) in pat.chars().enumerate() {
        let bit = if ch == 't' { cond_bit0 } else { cond_bit0 ^ 1 };
        mask |= bit << (3 - i);
    }
    mask |= 1 << (3 - pat.len());
    Some(((cond as u8) << 4) | mask)
}

/// Classify and validate together so adding a mnemonic cannot silently
/// give it the generic register-only transfer.
fn dsp_operands(mn: &str, ops: &[&str]) -> Result<Option<DspEffect>, String> {
    use DspEffect::*;
    let (effect, regs) = match mn {
        "pkhbt" | "sxtab16" | "smulbb" | "smulbt" | "smultb" | "smultt" | "uxtab" | "uxtah"
        | "sxtab" | "sxtah" | "smmul" | "smmulr" => (Packed, 3),
        "smmla" | "smmlar" | "smmls" | "smmlsr" => (Packed, 4),
        "qadd" | "qsub" | "qdadd" | "qdsub" => (StickyQ, 3),
        "smlabb" | "smlabt" | "smlatb" | "smlatt" => (StickyQ, 4),
        _ => return Ok(None),
    };
    let invalid = || format!("invalid operands for {mn}");
    let Some(registers) = ops.get(..regs) else {
        return Err(invalid());
    };
    if !registers
        .iter()
        .all(|r| matches!(parse_reg(r), Some(0..=12 | 14)))
    {
        return Err(invalid());
    }
    match &ops[regs..] {
        [] => (),
        [shift] if effect == Packed => {
            let mut tokens = shift.split_whitespace();
            let kind = tokens.next().ok_or_else(invalid)?.to_ascii_lowercase();
            let amount = tokens.next().and_then(parse_imm).ok_or_else(invalid)?;
            if tokens.next().is_some()
                || !matches!(
                    (mn, kind.as_str(), amount),
                    ("pkhbt", "lsl", 0..=31)
                        | (
                            "sxtab16" | "uxtab" | "uxtah" | "sxtab" | "sxtah",
                            "ror",
                            0 | 8 | 16 | 24
                        )
                )
            {
                return Err(invalid());
            }
        }
        _ => return Err(invalid()),
    }
    Ok(Some(effect))
}

/// A low remainder mask, or a mask clearing low bits, optionally also the sign bit.
pub(super) fn and_mask(mask: u32) -> Option<(u8, bool, bool)> {
    let low_bits = |word: u32| {
        word.checked_add(1)
            .filter(|d| d.is_power_of_two())
            .map(|d| d.trailing_zeros() as u8)
    };
    if let Some(bits) = low_bits(mask) {
        Some((bits, false, false))
    } else if mask & 0x8000_0000 != 0 {
        low_bits(!mask).map(|bits| (bits, true, false))
    } else {
        low_bits(!(mask | 0x8000_0000)).map(|bits| (bits, true, true))
    }
}

/// An instruction an IT block may predicate in this checker: one that does not change the
/// control flow (the Lean checker checks its taken step under the condition and the skipped
/// edge under the negation; `pop {.., pc}` is handled on its own).
pub fn predicable(instr: &Instr) -> bool {
    !matches!(
        instr,
        Instr::It { .. }
            | Instr::Predicated { .. }
            | Instr::B { .. }
            | Instr::BCond { .. }
            | Instr::Cbz { .. }
            | Instr::Bl { .. }
            | Instr::Blx { .. }
            | Instr::Bx { .. }
            | Instr::Udf
            | Instr::Cps
            | Instr::Pop { pop_pc: true, .. }
    )
}

fn parse_instr(mn_raw: &str, rest: &str) -> Result<Instr, String> {
    parse_plain(mn_raw, rest).or_else(|error| {
        // `<mnemonic><cond>` in an IT block (`movteq`, `mvnne`, `lsleq`, `addhi.w`), tried only
        // for a mnemonic that is not an instruction by itself (`teq`, `umlal`, `movs`).
        let (mn, width) = match mn_raw.strip_suffix(".w") {
            Some(mn) => (mn, ".w"),
            None => (mn_raw.strip_suffix(".n").unwrap_or(mn_raw), ""),
        };
        let split = mn
            .len()
            .checked_sub(2)
            .filter(|&at| at > 0 && mn.is_char_boundary(at));
        let Some(at) = split else { return Err(error) };
        match Cond::parse(&mn[at..]).filter(|&cond| cond != Cond::Al) {
            Some(cond) => match parse_plain(&format!("{}{width}", &mn[..at]), rest) {
                Ok(instr) if predicable(&instr) => Ok(Instr::Predicated {
                    cond,
                    instr: Box::new(instr),
                }),
                _ => Err(error),
            },
            None => Err(error),
        }
    })
}

fn parse_plain(mn_raw: &str, rest: &str) -> Result<Instr, String> {
    // Strip `.w` / `.n` Thumb width qualifier from mnemonic (e.g. `ldr.w`, `bne.w`, `adds.n`).
    let mn = mn_raw
        .strip_suffix(".w")
        .or_else(|| mn_raw.strip_suffix(".n"))
        .unwrap_or(mn_raw);
    let ops = split_ops(rest);
    if mn == "udf" && ops.len() == 1 && parse_imm(ops[0]).is_some_and(|v| (0..=255).contains(&v)) {
        return Ok(Instr::Udf);
    }
    // YIELD, WFE, WFI and SEV are hints with no effect on the modeled state (the Lean decoder
    // gives `nop`).
    if matches!(mn, "nop" | "wfi" | "yield" | "wfe" | "sev") && ops.is_empty() {
        return Ok(Instr::Nop);
    }
    // Only the SY option: the Lean decoder refuses the other barrier options.
    if matches!(mn, "dmb" | "dsb" | "isb")
        && (ops.is_empty() || (ops.len() == 1 && matches!(ops[0], "sy" | "#15" | "#0xf" | "0xf")))
    {
        return Ok(Instr::Barrier);
    }
    if mn.starts_with("it")
        && mn.len() <= 5
        && mn[2..].chars().all(|c| c == 't' || c == 'e')
        && ops.len() == 1
        && let Some(cond) = Cond::parse(ops[0])
        && let Some(it_state) = encode_it_state(mn, cond)
    {
        return Ok(Instr::It {
            first_cond: cond,
            it_state,
        });
    }
    if mn == "bx" && ops.len() == 1 {
        let rm = parse_reg(ops[0]).ok_or_else(|| format!("bad register '{}'", ops[0]))?;
        return Ok(Instr::Bx { rm, cond: None });
    }
    if let Some(c_str) = mn.strip_prefix("bx")
        && let Some(cond) = Cond::parse(c_str)
        && ops.len() == 1
    {
        let rm = parse_reg(ops[0]).ok_or_else(|| format!("bad register '{}'", ops[0]))?;
        return Ok(Instr::Bx {
            rm,
            cond: Some(cond),
        });
    }
    if mn == "blx" && ops.len() == 1 {
        let rm = parse_reg(ops[0]).ok_or_else(|| format!("bad register '{}'", ops[0]))?;
        if rm == 15 {
            return Err("blx cannot use pc".into());
        }
        return Ok(Instr::Blx { rm });
    }
    if mn == "bl" && ops.len() == 1 {
        return Ok(Instr::Bl {
            target: ops[0].to_string(),
        });
    }
    if mn == "b" && ops.len() == 1 {
        return Ok(Instr::B {
            target: ops[0].to_string(),
        });
    }
    if let Some(c_str) = mn.strip_prefix('b')
        && let Some(cond) = Cond::parse(c_str)
        && ops.len() == 1
    {
        return Ok(Instr::BCond {
            cond,
            target: ops[0].to_string(),
        });
    }
    if (mn == "cbz" || mn == "cbnz") && ops.len() == 2 {
        let rn = parse_reg(ops[0]).ok_or_else(|| format!("bad register '{}'", ops[0]))?;
        return Ok(Instr::Cbz {
            nz: mn == "cbnz",
            rn,
            target: ops[1].to_string(),
        });
    }
    if mn == "clrex" && ops.is_empty() {
        return Ok(Instr::Clrex);
    }
    // PRIMASK only (the Lean decoder refuses the other system registers); sp or pc is
    // unpredictable.
    if matches!(mn, "cpsid" | "cpsie") && ops.len() == 1 && ops[0] == "i" {
        return Ok(Instr::Cps);
    }
    let plain = |r: &str| parse_reg(r).filter(|&r| r != 13 && r != 15);
    if mn == "mrs"
        && let [rd, sys] = ops.as_slice()
        && sys.eq_ignore_ascii_case("primask")
        && let Some(rd) = plain(rd)
    {
        return Ok(Instr::Mrs { rd });
    }
    if mn == "msr"
        && let [sys, rn] = ops.as_slice()
        && sys.eq_ignore_ascii_case("primask")
        && let Some(rn) = plain(rn)
    {
        return Ok(Instr::Msr { rn });
    }
    let exclusive = match mn {
        "ldrex" | "strex" => Some(4u8),
        "ldrexb" | "strexb" => Some(1),
        "ldrexh" | "strexh" => Some(2),
        _ => None,
    };
    if let Some(width) = exclusive {
        let load = mn.starts_with("ldrex");
        let regs = if load { 1 } else { 2 };
        let bad = || format!("unsupported Thumb-2 instruction '{mn_raw} {rest}'");
        if ops.len() <= regs {
            return Err(bad());
        }
        let reg = |s: &str| parse_reg(s).ok_or_else(|| format!("bad register '{s}'"));
        let AddrMode::Offset { rn, imm } = parse_addr_mode(&ops[regs..])? else {
            return Err(bad());
        };
        let encodable = if width == 4 {
            (0..=1020).contains(&imm) && imm % 4 == 0
        } else {
            imm == 0
        };
        if !encodable || rn == 15 {
            return Err(bad());
        }
        // As the Lean decoder: sp or pc as a data or status register, or a status register
        // equal to the data or the base, is unpredictable.
        let named: Vec<u8> = ops[..regs]
            .iter()
            .map(|r| reg(r))
            .collect::<Result<_, _>>()?;
        if named.iter().any(|&r| r == 13 || r == 15)
            || (!load && (named[0] == named[1] || named[0] == rn))
        {
            return Err(bad());
        }
        return Ok(if load {
            Instr::Ldrex {
                rt: named[0],
                rn,
                imm,
                width,
            }
        } else {
            Instr::Strex {
                rd: named[0],
                rt: named[1],
                rn,
                imm,
                width,
            }
        });
    }
    let multiple = match mn {
        "ldm" | "ldmia" | "ldmfd" => Some(true),
        "stm" | "stmia" | "stmea" => Some(false),
        _ => None,
    };
    if let Some(load) = multiple
        && ops.len() == 2
    {
        let (base, writeback) = match ops[0].strip_suffix('!') {
            Some(base) => (base.trim(), true),
            None => (ops[0], false),
        };
        let rn = parse_reg(base).ok_or_else(|| format!("bad register '{base}'"))?;
        let (regs, pc) = parse_reg_list(ops[1])?;
        // An sp base only without writeback (the writeback forms are push/pop).
        if pc || regs.is_empty() || (rn == 13 && writeback) || regs.contains(&13) {
            return Err(format!("unsupported Thumb-2 instruction '{mn_raw} {rest}'"));
        }
        return Ok(if load {
            Instr::Ldm {
                rn,
                regs,
                writeback,
            }
        } else {
            Instr::Stm {
                rn,
                regs,
                writeback,
            }
        });
    }
    if mn == "push" && ops.len() == 1 {
        let (regs, pop_pc) = parse_reg_list(ops[0])?;
        if pop_pc {
            return Err("push cannot include pc".into());
        }
        return Ok(Instr::Push { regs });
    }
    if mn == "pop" && ops.len() == 1 {
        let (regs, pop_pc) = parse_reg_list(ops[0])?;
        return Ok(Instr::Pop { regs, pop_pc });
    }
    let dsp = matches!(
        mn,
        "smlalbb" | "smlalbt" | "smlaltb" | "smlaltt" | "smlald" | "smlaldx" | "umaal"
    );
    if (dsp || matches!(mn, "umull" | "smull" | "smlal")) && ops.len() == 4 {
        let reg = |s: &str| parse_reg(s).ok_or_else(|| format!("bad register '{s}'"));
        let (lo, hi) = (reg(ops[0])?, reg(ops[1])?);
        reg(ops[2])?;
        reg(ops[3])?;
        return Ok(Instr::MulLong { lo, hi, dsp });
    }
    if let Some(cond) = mn
        .strip_prefix("movw")
        .filter(|suffix| suffix.len() == 2)
        .and_then(Cond::parse)
        .filter(|&cond| cond != Cond::Al)
    {
        return match parse_instr("movw", rest)? {
            instr @ Instr::Movw { .. } => Ok(Instr::Predicated {
                cond,
                instr: Box::new(instr),
            }),
            _ => Err(format!("unsupported Thumb-2 instruction '{mn_raw} {rest}'")),
        };
    }
    if let Some(cond) = mn
        .strip_prefix("mov")
        .or_else(|| mn.strip_prefix("pop"))
        .or_else(|| mn.strip_prefix("rsb"))
        .filter(|suffix| suffix.len() == 2)
        .and_then(Cond::parse)
        .filter(|&cond| cond != Cond::Al)
    {
        return match parse_instr(&mn[..3], rest)? {
            instr @ (Instr::MovImm { .. }
            | Instr::MovReg { .. }
            | Instr::RsbImm {
                set_flags: false, ..
            }
            | Instr::Pop { pop_pc: true, .. }) => Ok(Instr::Predicated {
                cond,
                instr: Box::new(instr),
            }),
            _ => Err(format!("unsupported Thumb-2 instruction '{mn_raw} {rest}'")),
        };
    }
    if (mn == "mov" || mn == "movs") && ops.len() == 2 {
        let rd = parse_reg(ops[0]).ok_or_else(|| format!("bad register '{}'", ops[0]))?;
        let set_flags = mn == "movs";
        if let Some(imm) = parse_imm(ops[1]) {
            return Ok(Instr::MovImm { rd, imm, set_flags });
        }
        if let Some(rm) = parse_reg(ops[1]) {
            return Ok(Instr::MovReg { rd, rm, set_flags });
        }
        return Err(format!("bad mov operand '{}'", ops[1]));
    }
    if (mn == "movw" || mn == "movt") && ops.len() == 2 {
        let rd = parse_reg(ops[0]).ok_or_else(|| format!("bad register '{}'", ops[0]))?;
        let imm = parse_imm(ops[1])
            .and_then(|v| u16::try_from(v).ok())
            .ok_or_else(|| format!("bad {mn} immediate '{}'", ops[1]))?;
        return Ok(if mn == "movw" {
            Instr::Movw { rd, imm }
        } else {
            Instr::Movt { rd, imm }
        });
    }
    if matches!(mn, "add" | "adds" | "sub" | "subs")
        && (ops.len() == 2 || ops.len() == 3 || ops.len() == 4)
    {
        let set_flags = mn.ends_with('s');
        let is_sub = mn.starts_with("sub");
        let rd = parse_reg(ops[0]).ok_or_else(|| format!("bad register '{}'", ops[0]))?;
        let (rn, rhs, shift_s) = match ops.len() {
            2 => (rd, ops[1], None),
            3 => (
                parse_reg(ops[1]).ok_or_else(|| format!("bad register '{}'", ops[1]))?,
                ops[2],
                None,
            ),
            4 => (
                parse_reg(ops[1]).ok_or_else(|| format!("bad register '{}'", ops[1]))?,
                ops[2],
                Some(ops[3]),
            ),
            _ => unreachable!(),
        };
        if let Some(imm) = parse_imm(rhs) {
            return Ok(if is_sub {
                Instr::SubImm {
                    rd,
                    rn,
                    imm,
                    set_flags,
                }
            } else {
                Instr::AddImm {
                    rd,
                    rn,
                    imm,
                    set_flags,
                }
            });
        }
        let rm = parse_reg(rhs).ok_or_else(|| format!("bad operand '{rhs}'"))?;
        let shift = shift_s.map(parse_shift).transpose()?;
        return Ok(if is_sub {
            Instr::SubReg {
                rd,
                rn,
                rm,
                shift,
                set_flags,
            }
        } else {
            Instr::AddReg {
                rd,
                rn,
                rm,
                shift,
                set_flags,
            }
        });
    }
    // `addw`/`subw rd, rn, #imm12`: the Lean `addImm`/`subImm` without flags.
    if matches!(mn, "addw" | "subw") && (ops.len() == 2 || ops.len() == 3) {
        let rd = parse_reg(ops[0]).ok_or_else(|| format!("bad register '{}'", ops[0]))?;
        let rn = match ops.len() {
            3 => parse_reg(ops[1]).ok_or_else(|| format!("bad register '{}'", ops[1]))?,
            _ => rd,
        };
        let imm = parse_imm(ops[ops.len() - 1])
            .filter(|imm| (0..4096).contains(imm))
            .ok_or_else(|| format!("bad {mn} immediate '{}'", ops[ops.len() - 1]))?;
        return Ok(if mn == "subw" {
            Instr::SubImm {
                rd,
                rn,
                imm,
                set_flags: false,
            }
        } else {
            Instr::AddImm {
                rd,
                rn,
                imm,
                set_flags: false,
            }
        });
    }
    // `rsb rd, rn, rm{, shift}`: an opaque value (the Lean transfer knows at least that much).
    if (mn == "rsb" || mn == "rsbs")
        && (ops.len() == 4 || (ops.len() == 3 && parse_imm(ops[2]).is_none()))
    {
        let rd = parse_reg(ops[0]).ok_or_else(|| format!("bad register '{}'", ops[0]))?;
        for op in &ops[1..3] {
            parse_reg(op).ok_or_else(|| format!("bad register '{op}'"))?;
        }
        if let Some(shift) = ops.get(3) {
            parse_shift(shift)?;
        }
        return Ok(Instr::PureOp {
            rd,
            set_flags: mn == "rsbs",
            dsp: None,
            shift_imm: None,
            divide: false,
            clear_mask: false,
            mask_nonnegative: false,
            mask_reg: None,
            zero_mask: None,
        });
    }
    if (mn == "rsb" || mn == "rsbs") && ops.len() == 3 {
        let rd = parse_reg(ops[0]).ok_or_else(|| format!("bad register '{}'", ops[0]))?;
        let rn = parse_reg(ops[1]).ok_or_else(|| format!("bad register '{}'", ops[1]))?;
        let imm = parse_imm(ops[2]).ok_or_else(|| format!("bad rsb immediate '{}'", ops[2]))?;
        return Ok(Instr::RsbImm {
            rd,
            rn,
            imm,
            set_flags: mn == "rsbs",
        });
    }
    if (mn == "cmp" || mn == "cmn") && ops.len() == 3 {
        let rn = parse_reg(ops[0]).ok_or_else(|| format!("bad register '{}'", ops[0]))?;
        let rm = parse_reg(ops[1]).ok_or_else(|| format!("bad register '{}'", ops[1]))?;
        let (shift, amount) = parse_shift(ops[2])?;
        return Ok(Instr::CmpShifted {
            rn,
            rm,
            shift,
            amount,
            cmn: mn == "cmn",
        });
    }
    if (mn == "cmp" || mn == "cmn") && ops.len() == 2 {
        let rn = parse_reg(ops[0]).ok_or_else(|| format!("bad register '{}'", ops[0]))?;
        if let Some(imm) = parse_imm(ops[1]) {
            return Ok(if mn == "cmp" {
                Instr::CmpImm { rn, imm }
            } else {
                Instr::CmnImm { rn, imm }
            });
        }
        let rm = parse_reg(ops[1]).ok_or_else(|| format!("bad register '{}'", ops[1]))?;
        return Ok(if mn == "cmp" {
            Instr::CmpReg { rn, rm }
        } else {
            Instr::CmnReg { rn, rm }
        });
    }
    if mn == "tst" && ops.len() == 2 {
        let _ = parse_reg(ops[0]).ok_or_else(|| format!("bad register '{}'", ops[0]))?;
        return Ok(Instr::TestFlags);
    }
    if matches!(
        mn,
        "ldr" | "ldrb" | "ldrh" | "ldrsb" | "ldrsh" | "str" | "strb" | "strh"
    ) && ops.len() >= 2
    {
        let rt = parse_reg(ops[0]).ok_or_else(|| format!("bad register '{}'", ops[0]))?;
        let mode = parse_addr_mode(&ops[1..])?;
        let (width, align, signed) = match mn {
            // The Armv7-M model (Lean `Lower/Memory`) faults on an unaligned word or halfword
            // access, so the checker requires natural alignment, as the Lean checker does.
            "ldr" | "str" => (4, 4, false),
            "ldrh" | "strh" => (2, 2, false),
            "ldrsh" => (2, 2, true),
            "ldrb" | "strb" => (1, 1, false),
            "ldrsb" => (1, 1, true),
            _ => unreachable!(),
        };
        return Ok(if mn.starts_with("ldr") {
            Instr::Load {
                rt,
                width,
                align,
                signed,
                mode,
            }
        } else {
            Instr::Store {
                rt,
                width,
                align,
                mode,
            }
        });
    }
    if (mn == "ldrd" || mn == "strd") && ops.len() >= 3 {
        let rt = parse_reg(ops[0]).ok_or_else(|| format!("bad register '{}'", ops[0]))?;
        let rt2 = parse_reg(ops[1]).ok_or_else(|| format!("bad register '{}'", ops[1]))?;
        let mode = parse_addr_mode(&ops[2..])?;
        return Ok(if mn == "ldrd" {
            Instr::Ldrd { rt, rt2, mode }
        } else {
            Instr::Strd { rt, rt2, mode }
        });
    }
    if matches!(mn, "ssat" | "usat") {
        let invalid = || format!("invalid operands for {mn}");
        let [dest, bits, src, rest @ ..] = ops.as_slice() else {
            return Err(invalid());
        };
        let data_reg = |r| parse_reg(r).filter(|&n| matches!(n, 0..=12 | 14));
        let rd = data_reg(dest).ok_or_else(invalid)?;
        data_reg(src).ok_or_else(invalid)?;
        let widths = if mn == "ssat" { 1..=32 } else { 0..=31 };
        if !parse_imm(bits).is_some_and(|n| widths.contains(&n)) {
            return Err(invalid());
        }
        match rest {
            [] => (),
            [shift]
                if shift.split_whitespace().count() == 2
                    && matches!(
                        parse_shift(shift)?,
                        (ShiftKind::Lsl, _) | (ShiftKind::Asr, 1..=31)
                    ) => {}
            _ => return Err(invalid()),
        }
        return Ok(Instr::Saturate { rd });
    }
    let dsp = dsp_operands(mn, &ops)?;
    if dsp.is_some()
        || matches!(
            mn,
            "lsl"
                | "lsls"
                | "lsr"
                | "lsrs"
                | "asr"
                | "asrs"
                | "and"
                | "ands"
                | "orr"
                | "orrs"
                | "eor"
                | "eors"
                | "bic"
                | "bics"
                | "mvn"
                | "mvns"
                | "mul"
                | "muls"
                | "adc"
                | "ror"
                | "mla"
                | "mls"
                | "uxtb"
                | "uxth"
                | "sxtb"
                | "sxth"
                | "ubfx"
                | "sbfx"
                | "udiv"
                | "sdiv"
                // Opaque results in the Lean model too (`Lowering.lower`): a bitfield insert or
                // clear, a count, a bit or byte reversal, an or-not.
                | "clz"
                | "bfi"
                | "bfc"
                | "orn"
                | "orns"
                | "rbit"
                | "rev"
                | "rev16"
                | "revsh"
        ) && !ops.is_empty()
    {
        let rd = parse_reg(ops[0]).ok_or_else(|| format!("bad register '{}'", ops[0]))?;
        let set_flags = matches!(
            mn,
            "lsls" | "lsrs" | "asrs" | "ands" | "orrs" | "eors" | "bics" | "mvns" | "muls" | "orns"
        );
        let shift_kind = match mn {
            "lsl" | "lsls" => Some(ShiftKind::Lsl),
            "lsr" | "lsrs" => Some(ShiftKind::Lsr),
            "asr" | "asrs" => Some(ShiftKind::Asr),
            _ => None,
        };
        let shift_imm = shift_kind.and_then(|kind| {
            let (rn, imm) = match ops.as_slice() {
                [_, rn, imm] => (parse_reg(rn)?, *imm),
                [_, imm] => (rd, *imm),
                _ => return None,
            };
            let amount = parse_imm(imm).and_then(|v| u8::try_from(v).ok())?;
            let ok = match kind {
                ShiftKind::Lsl => amount < 32,
                _ => (1..=32).contains(&amount),
            };
            ok.then_some((kind, rn, amount))
        });
        let mut clear_mask = matches!(mn, "bic" | "bics");
        let mut mask_nonnegative = false;
        let mut mask_reg = None;
        let zero_mask = match mn {
            "and" | "ands" | "bic" | "bics" if ops.len() == 3 => {
                let rn = parse_reg(ops[1]);
                if clear_mask {
                    rn.zip(
                        parse_imm(ops[2])
                            .and_then(|n| u32::try_from(n).ok())
                            .and_then(|n| n.checked_add(1))
                            .filter(|d| d.is_power_of_two())
                            .map(|d| d.trailing_zeros() as u8),
                    )
                } else if let Some((bits, clear, signed)) = parse_imm(ops[2])
                    .and_then(|n| u32::try_from(n).ok())
                    .and_then(and_mask)
                {
                    clear_mask = clear;
                    mask_nonnegative = signed;
                    rn.map(|r| (r, bits))
                } else {
                    mask_reg = rn.zip(parse_reg(ops[2]));
                    None
                }
            }
            "uxtb" if ops.len() == 2 => parse_reg(ops[1]).map(|rn| (rn, 8)),
            "uxth" if ops.len() == 2 => parse_reg(ops[1]).map(|rn| (rn, 16)),
            _ => None,
        };
        return Ok(Instr::PureOp {
            rd,
            set_flags,
            dsp,
            shift_imm,
            divide: matches!(mn, "udiv" | "sdiv"),
            clear_mask,
            mask_nonnegative,
            mask_reg,
            zero_mask,
        });
    }
    Err(format!("unsupported Thumb-2 instruction '{mn_raw} {rest}'"))
}

/// Parse a typed Thumb-2 assembly file into signatures, functions, and annotations.
/// A function left out by `parse_tolerant`: its name, the error, and whether it had a `#: fn`
/// signature (whether it was to be checked).
pub type LeftOut = (String, ParseError, bool);

/// `parse`, with a function whose body does not parse left out: its body and its `#: fn`
/// signature are blanked (line numbers kept) and the text is parsed again. Returns the program and
/// each left-out function. An error outside a function body is returned.
pub fn parse_tolerant(src: &str) -> Result<(Program, Vec<LeftOut>), ParseError> {
    let mut text: Vec<String> = src.lines().map(str::to_owned).collect();
    let mut left_out = Vec::new();
    loop {
        let joined = text.join("\n");
        let error = match parse(&joined) {
            Ok(program) => return Ok((program, left_out)),
            Err(error) => error,
        };
        let functions: std::collections::BTreeSet<String> = text
            .iter()
            .filter_map(|line| {
                let rest = line.trim().strip_prefix(".type")?;
                let (name, kind) = rest.split_once(',')?;
                kind.contains("function").then(|| name.trim().to_owned())
            })
            .collect();
        // The function whose label is the last one before the failing line.
        let at = error
            .line
            .saturating_sub(1)
            .min(text.len().saturating_sub(1));
        let Some((start, name)) = (0..=at).rev().find_map(|i| {
            let label = text[i].trim().strip_suffix(':')?;
            functions.contains(label).then(|| (i, label.to_owned()))
        }) else {
            return Err(error);
        };
        if left_out.iter().any(|(seen, _, _): &LeftOut| *seen == name) {
            return Err(error);
        }
        let end = (start + 1..text.len())
            .find(|&i| {
                let line = text[i].trim();
                line.strip_prefix(".size")
                    .and_then(|rest| rest.split_once(','))
                    .is_some_and(|(sized, _)| sized.trim() == name)
                    || line
                        .strip_suffix(':')
                        .is_some_and(|label| functions.contains(label))
            })
            .unwrap_or(text.len());
        for line in &mut text[start..end] {
            line.clear();
        }
        // Its signature, with continuation lines (`#:` followed by more indentation).
        let header = format!("#: fn {name} ");
        let signed = text.iter().any(|line| line.starts_with(&header));
        if let Some(sig) = text.iter().position(|line| line.starts_with(&header)) {
            text[sig].clear();
            for line in text.iter_mut().skip(sig + 1) {
                if line.starts_with("#:  ") {
                    line.clear();
                } else {
                    break;
                }
            }
        }
        left_out.push((name, error, signed));
    }
}

/// Symbols a `.type NAME,%function` (or `%object`) directive declares.
fn typed_symbols(src: &str, kind: &str) -> std::collections::BTreeSet<String> {
    src.lines()
        .filter_map(|line| {
            let rest = line.trim().strip_prefix(".type")?;
            let (name, ty) = rest.split_once(',')?;
            let ty = ty.trim();
            (ty == format!("%{kind}") || ty == format!("@{kind}")).then(|| name.trim().to_owned())
        })
        .collect()
}

pub fn parse(src: &str) -> Result<Program, ParseError> {
    // In compiler output, where functions are declared (`.type f,%function`), a label that is
    // not a function symbol is a plain label of the enclosing function: MCUboot's `FIH_CALL`
    // puts global inline-asm labels (`FIH_LABEL_FIH_CALL_START_0:`) inside a body. A data
    // object's label (`%object`) is no code label. Without any `.type`, every label that does
    // not start with `.` begins a function.
    let functions = typed_symbols(src, "function");
    let objects = typed_symbols(src, "object");
    let mut sigs: Vec<(SSig, usize)> = Vec::new();
    let mut funcs: Vec<Func> = Vec::new();
    let mut pending_annots: Vec<(usize, Annot)> = Vec::new();
    let mut pending_labels: Vec<(String, usize)> = Vec::new();
    let mut cur: Option<Func> = None;
    let mut cur_sig_lines: Vec<String> = Vec::new();
    let mut cur_sig_start: usize = 0;

    let flush_sig = |lines: &mut Vec<String>,
                     start: usize,
                     sigs: &mut Vec<(SSig, usize)>,
                     pending: &mut Vec<(usize, Annot)>|
     -> Result<(), ParseError> {
        if lines.is_empty() {
            return Ok(());
        }
        let joined = lines.join("\n");
        lines.clear();
        let annot = parse_annot_for(&joined, Target::Thumb)
            .map_err(|msg| ParseError { line: start, msg })?;
        match annot {
            Annot::Sig(s) => sigs.push((s, start)),
            other => pending.push((start, other)),
        }
        Ok(())
    };

    for (idx, raw) in src.lines().enumerate() {
        let line_no = idx + 1;
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.starts_with("#!") {
            flush_sig(
                &mut cur_sig_lines,
                cur_sig_start,
                &mut sigs,
                &mut pending_annots,
            )?;
            continue;
        }
        if let Some(after) = trimmed.strip_prefix("#:") {
            let body = after.trim();
            let starts_new = body.starts_with("fn ")
                || body.starts_with("unsafe ")
                || body.starts_with("extern ")
                || body.starts_with("partial ")
                || body.starts_with("exits ")
                || body.starts_with("inv ")
                || body.starts_with("assert ")
                || body.starts_with("assume ")
                || body.starts_with("ghost ");
            if starts_new && !cur_sig_lines.is_empty() {
                flush_sig(
                    &mut cur_sig_lines,
                    cur_sig_start,
                    &mut sigs,
                    &mut pending_annots,
                )?;
            }
            if cur_sig_lines.is_empty() {
                cur_sig_start = line_no;
            }
            cur_sig_lines.push(body.to_string());
            continue;
        }
        flush_sig(
            &mut cur_sig_lines,
            cur_sig_start,
            &mut sigs,
            &mut pending_annots,
        )?;
        if trimmed.starts_with('#') || trimmed.starts_with("//") || trimmed.starts_with('@') {
            continue;
        }
        // Strip inline `//` or `@` comments (careful: `#` in Thumb is immediate prefix!)
        let code = trimmed
            .split("//")
            .next()
            .unwrap_or("")
            .split('@')
            .next()
            .unwrap_or("")
            .trim();
        if code.is_empty() {
            continue;
        }
        let mut rest = code;
        while let Some(colon) = rest.find(':') {
            let cand = rest[..colon].trim();
            if !cand.is_empty() && !cand.contains(char::is_whitespace) {
                let plain = !functions.is_empty() && !functions.contains(cand);
                if plain && objects.contains(cand) {
                    // a data object's label
                } else if plain && cur.is_some() {
                    pending_labels.push((cand.to_string(), line_no));
                } else if !cand.starts_with('.') {
                    if let Some(f) = cur.take() {
                        funcs.push(f);
                    }
                    cur = Some(Func {
                        name: cand.to_string(),
                        line: line_no,
                        instrs: Vec::new(),
                        labels: BTreeMap::new(),
                    });
                } else {
                    pending_labels.push((cand.to_string(), line_no));
                }
                rest = rest[colon + 1..].trim();
            } else {
                break;
            }
        }
        // LLVM prints its trap (`llc -trap-unreachable`, after a call that never returns) as
        // `.inst.n 0xdefe`: that is `udf #254`.
        if rest
            .strip_prefix(".inst.n")
            .is_some_and(|word| word.trim().eq_ignore_ascii_case("0xdefe"))
        {
            rest = "udf #254";
        }
        if rest.is_empty() || rest.starts_with('.') {
            continue;
        }
        let mut parts = rest.splitn(2, char::is_whitespace);
        let mn = parts.next().unwrap_or("");
        let operands = parts.next().unwrap_or("").trim();
        let instr = parse_instr(mn, operands).map_err(|msg| ParseError { line: line_no, msg })?;
        let func = cur.as_mut().ok_or_else(|| ParseError {
            line: line_no,
            msg: "instruction outside a function".into(),
        })?;
        let pc_idx = func.instrs.len();
        for (label, line) in pending_labels.drain(..) {
            if func.labels.insert(label.clone(), pc_idx).is_some() {
                return Err(ParseError {
                    line,
                    msg: format!("duplicate Thumb label '{label}'"),
                });
            }
        }
        let annots = std::mem::take(&mut pending_annots);
        func.instrs.push(PInstr {
            line: line_no,
            instr,
            annots,
        });
    }
    flush_sig(
        &mut cur_sig_lines,
        cur_sig_start,
        &mut sigs,
        &mut pending_annots,
    )?;
    if let Some(f) = cur {
        funcs.push(f);
    }
    Ok(Program {
        sigs,
        funcs,
        invs: Vec::new(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn barriers_only_with_the_sy_option() {
        for (mn, ops) in [
            ("dmb", "sy"),
            ("dsb", "sy"),
            ("isb", "sy"),
            ("isb", ""),
            ("dsb", "#15"),
        ] {
            assert_eq!(parse_instr(mn, ops), Ok(Instr::Barrier), "{mn} {ops}");
        }
        for (mn, ops) in [
            ("dmb", "ish"),
            ("dsb", "st"),
            ("isb", "#0"),
            ("dmb", "sy, sy"),
        ] {
            assert!(parse_instr(mn, ops).is_err(), "{mn} {ops}");
        }
    }

    #[test]
    fn saturation_operands() {
        for (mn, ops) in [("ssat", "r0, #16, r1, asr #15"), ("usat", "r0, #0, lr")] {
            assert!(matches!(
                parse_instr(mn, ops),
                Ok(Instr::Saturate { rd: 0 })
            ));
        }
        for (mn, ops) in [
            ("ssat", "r0, #0, r1"),
            ("usat", "r0, #32, r2"),
            ("ssat", "r0, #16, r1, asr #0"),
            ("ssat", "sp, #8, r2"),
            ("ssat", "r0, #16, r1, lsr #1"),
        ] {
            assert!(parse_instr(mn, ops).is_err());
        }
    }

    #[test]
    fn dsp_shapes_and_flags() {
        for (mn, operands, effect) in [
            ("pkhbt", "r12, r3, r3, lsl #16", DspEffect::Packed),
            ("sxtab16", "r4, r12, r4, ror #8", DspEffect::Packed),
            ("smultt", "r4, r5, r6", DspEffect::Packed),
            ("qadd", "r0, r0, r1", DspEffect::StickyQ),
            ("smlabb", "r1, r2, r3, lr", DspEffect::StickyQ),
        ] {
            let ins = parse_instr(mn, operands).unwrap();
            assert!(ins.is_dsp());
            assert!(matches!(ins, Instr::PureOp { dsp: Some(e), .. } if e == effect));
        }
        for (mn, operands) in [
            ("smulbb", "r2, r3, r4, lsl #8"),
            ("qadd", "r0, r1"),
            ("qsub", "r0, r1, #3"),
            ("smlatt", "r0, r1, r2"),
            ("qdadd", "r0, r1, r2, r3"),
            ("pkhbt", "r0, sp, r2"),
            ("pkhbt", "r0, r1, r2, lsl #32"),
            ("sxtab16", "r0, r1, r2, ror #7"),
            ("sxtab16", "r0, r1, r2, lsl #8"),
        ] {
            assert!(parse_instr(mn, operands).is_err(), "{mn} {operands}");
        }
    }
}
