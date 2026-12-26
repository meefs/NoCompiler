//! Lower the Thumb profile and check it with the shared point walker.

use super::parse::{AddrMode, Cond, DspEffect, Func, Instr, it_conditions};
use crate::checker::cfg::{Step, check_points};
use crate::checker::diagnostic::{CheckError, Rule};
use crate::checker::point::{Point, StackSlots, slots_after_write};
use crate::checker::program::{
    ContractFailure, ContractGoal, changed_preserved, check_register_contract,
};
use crate::checker::transfer::{
    Access, AccessProof, AddSub, CapabilityValidity, Indexing, Operand, capability_facts,
    equal_modulo,
};
use crate::language::Reg;
use crate::language::sig::{CapKind, Sig, SigCap};
use crate::language::syntax::Mode;
use crate::target::Target;
use nocompiler_logic::integer::checked::formula::Formula;
use nocompiler_logic::integer::checked::lin::{Lin, Names, Var};
use nocompiler_logic::integer::checked::omega::{self, QueryPolicy};
use std::collections::BTreeMap;

const WORD: i128 = 1 << 32;
const SP: u8 = 13;
const LR: u8 = 14;
const PC: u8 = 15;
const KEPT: [u8; 10] = [LR, 4, 5, 6, 7, 8, 9, 10, 11, SP];

type Owned = crate::checker::point::HeldCapability<Var, Option<usize>>;
pub(super) type Ty =
    Point<BTreeMap<u8, Lin>, Formula, StackSlots<i128, ()>, Owned, Option<Compare>>;

/// The operands of the last comparison, at their 32-bit width.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Compare {
    pub(super) zero_only: bool,
    pub(super) left: Lin,
    pub(super) right: Lin,
}

pub(super) struct Loop {
    pub(super) head: usize,
    pub(super) last: usize,
    pub(super) vars: Vec<Var>,
    pub(super) measure: Lin,
}

pub(super) struct Record {
    pub(super) loops: Vec<Loop>,
    pub(super) kept: Vec<(u8, Var)>,
    pub(super) points: Vec<Option<Ty>>,
    pub(super) fresh: usize,
}

fn congruence(a: &Lin, b: &Lin) -> Option<Formula> {
    Some(Formula::Dvd(WORD, a.sub(b)?))
}

fn entails(state: &Ty, base: &[Formula], goal: &Formula) -> bool {
    omega::query(QueryPolicy::ExactFacts(&state.facts), goal, || {
        state.facts.iter().chain(base).cloned().collect()
    })
    .0
}

fn equivalent(state: &Ty, base: &[Formula], a: &Lin, b: &Lin) -> bool {
    equal_modulo(a, b, WORD, |goal| entails(state, base, goal))
}

fn in_word(state: &Ty, base: &[Formula], value: &Lin) -> bool {
    Formula::unsigned_bounds(value, WORD)
        .is_some_and(|bounds| bounds.iter().all(|goal| entails(state, base, goal)))
}

fn condition(state: &Ty, base: &[Formula], cond: Cond) -> Option<(Formula, Formula)> {
    let cmp = state.extra.as_ref()?;
    if cmp.zero_only && !matches!(cond, Cond::Eq | Cond::Ne) {
        return None;
    }
    let (a, b) = (&cmp.left, &cmp.right);
    let bounded = in_word(state, base, a) && in_word(state, base, b);
    match cond {
        Cond::Eq | Cond::Ne => {
            let equal = if bounded {
                Formula::eq(a, b)?
            } else {
                congruence(a, b)?
            };
            Some(crate::checker::transfer::branch_guards(
                equal,
                cond == Cond::Eq,
            ))
        }
        Cond::Lt | Cond::Ge
            if bounded
                && [a, b].into_iter().all(|x| {
                    Formula::lt(x, &Lin::konst(WORD / 2)).is_some_and(|f| entails(state, base, &f))
                }) =>
        {
            Some(if cond == Cond::Lt {
                (Formula::lt(a, b)?, Formula::le(b, a)?)
            } else {
                (Formula::le(b, a)?, Formula::lt(a, b)?)
            })
        }
        Cond::Cs | Cond::Cc if bounded => Some(if cond == Cond::Cs {
            (Formula::le(b, a)?, Formula::lt(a, b)?)
        } else {
            (Formula::lt(a, b)?, Formula::le(b, a)?)
        }),
        Cond::Hi | Cond::Ls if bounded => Some(if cond == Cond::Hi {
            (Formula::lt(b, a)?, Formula::le(a, b)?)
        } else {
            (Formula::le(a, b)?, Formula::lt(b, a)?)
        }),
        _ => None,
    }
}

/// IT blocks: each instruction an `it` covers has the block's condition
/// for its slot, no predicated instruction stands outside a block, and no edge enters a block
/// except from its `it`. Then the checker's split of a predicated instruction into a taken and a
/// skipped edge is the Lean checker's IT tracking (`Ty.it`).
fn check_it_blocks(func: &Func, successors: &[Vec<usize>]) -> Result<(), CheckError> {
    let mut slots = BTreeMap::new();
    for (index, p) in func.instrs.iter().enumerate() {
        if let Instr::It { it_state, .. } = p.instr {
            for (k, cond) in it_conditions(it_state).into_iter().enumerate() {
                slots.insert(index + 1 + k, (index, cond));
            }
        }
    }
    for (index, p) in func.instrs.iter().enumerate() {
        let bad = |msg: &str| Err(CheckError::new(Rule::Profile, p.line, msg));
        match (&p.instr, slots.get(&index)) {
            (Instr::Predicated { cond, instr }, Some((_, slot))) => {
                if cond != slot {
                    return bad("predicated instruction does not match its IT condition");
                }
                if matches!(**instr, Instr::Pop { pop_pc: true, .. })
                    && !slots.contains_key(&(index + 1))
                {
                    continue;
                }
                if !super::parse::predicable(instr) {
                    return bad("unsupported instruction in an IT block");
                }
            }
            (Instr::Predicated { .. }, None) => {
                return bad("predicated instruction outside an IT block");
            }
            (_, Some(_)) => return bad("unsupported instruction in an IT block"),
            _ => {}
        }
    }
    for (from, next) in successors.iter().enumerate() {
        for to in next {
            if let Some((it, _)) = slots.get(to)
                && from + 1 != *to
                && from != *it
            {
                return Err(CheckError::new(
                    Rule::Cfg,
                    func.instrs[from].line,
                    "edge enters the middle of an IT block",
                ));
            }
        }
    }
    Ok(())
}

fn conditional_edges(
    state: &Ty,
    target: usize,
    fallthrough: usize,
    guards: Option<(Formula, Formula)>,
) -> Step<Ty, Ty> {
    let (yes, no) = guards.map_or((None, None), |(yes, no)| (Some(yes), Some(no)));
    Step::Edges(crate::checker::transfer::branch(
        state,
        [(target, yes), (fallthrough, no)],
        &[],
        |point, facts| {
            let mut point = point.clone();
            point.facts.splice(0..0, facts);
            Some(point)
        },
    ))
}

fn memory_address(
    state: &Ty,
    facts: &[Formula],
    mode: &AddrMode,
    data: u8,
) -> Option<(Lin, Option<(u8, Lin)>)> {
    let (base, offset, indexing) = match *mode {
        AddrMode::Offset { rn, imm } => (rn, Lin::konst(imm as i128), Indexing::Offset),
        AddrMode::PreIndex { rn, imm } => (rn, Lin::konst(imm as i128), Indexing::Before),
        AddrMode::PostIndex { rn, imm } => (rn, Lin::konst(imm as i128), Indexing::After),
        AddrMode::RegOffset { rn, rm, shift } if shift < 32 => (
            rn,
            state.regs.get(&rm)?.scale(1i128 << shift)?,
            Indexing::Offset,
        ),
        _ => return None,
    };
    let (address, writeback) = crate::checker::transfer::address(
        state.regs.get(&base)?.clone(),
        &offset,
        indexing,
        || Err(()),
    )
    .ok()?;
    if let Some(value) = &writeback {
        if base == data || base >= PC {
            return None;
        }
        if base == SP && !entails(state, facts, &Formula::Dvd(4, value.clone())) {
            return None;
        }
    }
    Some((address, writeback.map(|value| (base, value))))
}

fn preserves_readonly_fields(
    sig: &Sig,
    start: &Lin,
    end: &Lin,
    prove: impl Fn(Formula) -> bool,
) -> bool {
    sig.borrow.iter().all(|clause| {
        let CapKind::Bytes {
            base,
            fields,
            u8s,
            mode: Mode::Ro,
            ..
        } = &clause.kind
        else {
            return true;
        };
        let writes = std::iter::once((start, end));
        let apart = |goal: &Formula| {
            prove(crate::checker::transfer::guarded_fact(
                &clause.guard,
                goal.clone(),
            ))
        };
        crate::checker::transfer::fields_unaffected(base, fields, writes, apart)
            .is_some_and(|kept| kept.len() == fields.len())
            && u8s.keys().all(|&offset| {
                base.add_const(offset)
                    .and_then(|byte| {
                        crate::checker::transfer::ranges_apart(
                            (start, end),
                            (&byte, &byte.add_const(1)?),
                        )
                    })
                    .is_some_and(|goal| apart(&goal))
            })
    })
}

/// The offset of `address` from `base`: a constant difference, or (as the Lean `fieldAddr?`)
/// one that follows after replacing the entry `sp` variable by its `in sp` value (`alias`).
fn field_offset(
    state: &Ty,
    facts: &[Formula],
    address: &Lin,
    base: &Lin,
    alias: Option<&(Lin, Lin)>,
) -> Option<i128> {
    let diff = address.sub(base)?;
    diff.as_const().or_else(|| {
        let (entry, value) = alias?;
        let offset = diff.sub(&entry.sub(value)?)?.as_const()?;
        entails(state, facts, &Formula::eq(&diff, &Lin::konst(offset))?).then_some(offset)
    })
}

fn read_field(
    state: &Ty,
    facts: &[Formula],
    address: &Lin,
    width: u8,
    signed: bool,
    alias: Option<&(Lin, Lin)>,
) -> Option<Lin> {
    state.caps.iter().find_map(|clause| {
        if !entails(state, facts, &clause.guard) {
            return None;
        }
        let CapKind::Bytes {
            base,
            fields,
            u8s,
            i32s,
            ..
        } = &clause.kind
        else {
            return None;
        };
        let offset = field_offset(state, facts, address, base, alias)?;
        match (width, signed) {
            (1, false) => u8s.get(&offset).cloned(),
            // As the Lean entry field facts: an `i32` field is the word there modulo 2^32.
            (4, _) if i32s.contains_key(&offset) => i32s.get(&offset).cloned(),
            (4, _) => fields.get(&offset).cloned().or_else(|| {
                let whole = fields.get(&offset.checked_sub(4)?)?;
                whole
                    .as_const()
                    .map(|value| Lin::konst(value.div_euclid(WORD).rem_euclid(WORD)))
                    .or_else(|| in_word(state, facts, whole).then(|| Lin::konst(0)))
            }),
            _ => None,
        }
    })
}

#[derive(Clone, Copy)]
enum Memory {
    Borrowed,
    Stack,
}

fn memory_region(
    state: &Ty,
    base: &[Formula],
    sig: &Sig,
    stack_start: &Lin,
    access: Access<'_>,
    align: u8,
    write: bool,
) -> Option<Memory> {
    let prove = |goal: &Formula| entails(state, base, goal);
    if align > 1 && !prove(&Formula::Dvd(align as i128, access.address.clone())) {
        return None;
    }
    let borrowed = state
        .caps
        .iter()
        .map(|cap| (&cap.guard, &cap.kind))
        .any(|(guard, kind)| {
            let CapKind::Bytes {
                base: start,
                len,
                mode,
                ..
            } = kind
            else {
                return false;
            };
            (!write || *mode == Mode::Rw)
                && access
                    .covered(
                        (start, len),
                        guard,
                        AccessProof::BoundsThenGuard,
                        |_, goal| prove(goal),
                    )
                    .unwrap_or(false)
        });
    if borrowed {
        return Some(Memory::Borrowed);
    }
    access
        .covered(
            (stack_start, &Lin::konst(sig.stack)),
            &Formula::True,
            AccessProof::BoundsThenGuard,
            |_, goal| prove(goal),
        )
        .is_some_and(|covered| covered)
        .then_some(Memory::Stack)
}

fn retained_fields<'a>(
    state: &Ty,
    facts: &[Formula],
    writes: impl Iterator<Item = (&'a Lin, &'a Lin)> + Clone,
) -> Option<BTreeMap<Var, BTreeMap<i128, Lin>>> {
    state
        .caps
        .iter()
        .filter_map(|cap| {
            let CapKind::Bytes {
                base,
                fields,
                mode: Mode::Rw,
                ..
            } = &cap.kind
            else {
                return None;
            };
            Some(
                crate::checker::transfer::fields_unaffected(base, fields, writes.clone(), |goal| {
                    entails(state, facts, goal)
                })
                .map(|fields| (cap.id, fields)),
            )
        })
        .collect()
}

fn write_fields(
    state: &mut Ty,
    facts: &[Formula],
    names: &mut Names,
    start: &Lin,
    width: u8,
    value: Option<&Lin>,
    in_frame: bool,
) -> Option<()> {
    let end = start.add_const(width as i128)?;
    // An `i32` field of a writable borrow survives a store only when its word is apart from the
    // stored bytes (the Lean `fieldsAfterStore` keeps at least that much); a store in the
    // function's own frame keeps every field (Lean `storeUpdate`).
    let kept_words: Vec<Option<BTreeMap<i128, Lin>>> = state
        .caps
        .iter()
        .map(|cap| match &cap.kind {
            CapKind::Bytes {
                base,
                i32s,
                mode: Mode::Rw,
                ..
            } if !i32s.is_empty() && !in_frame => Some(
                i32s.iter()
                    .filter(|(offset, _)| {
                        // one order or the other (the disjunction, as `sepOk`)
                        base.add_const(**offset).is_some_and(|word| {
                            word.add_const(4).is_some_and(|word_end| {
                                match (Formula::le(&end, &word), Formula::le(&word_end, start)) {
                                    (Some(x), Some(y)) => {
                                        entails(state, facts, &Formula::or(vec![x, y]))
                                    }
                                    _ => false,
                                }
                            })
                        })
                    })
                    .map(|(offset, value)| (*offset, value.clone()))
                    .collect(),
            ),
            _ => None,
        })
        .collect();
    for (cap, kept) in state.caps.iter_mut().zip(kept_words) {
        if let (Some(kept), CapKind::Bytes { i32s, .. }) = (kept, &mut cap.kind) {
            *i32s = kept;
        }
    }
    let mut retained = retained_fields(state, facts, std::iter::once((start, &end)))?;
    let mut derived = Vec::new();
    if let Some(value) = value.filter(|_| matches!(width, 1 | 2 | 4)) {
        let mut fresh = || Lin::var(names.fresh("q"));
        let mut slice = |value, offset, width| {
            crate::checker::transfer::byte_slice(
                value,
                offset,
                width,
                &mut fresh,
                &mut derived,
                |goal| entails(state, facts, goal),
            )
        };
        for cap in &state.caps {
            let CapKind::Bytes {
                base,
                fields,
                mode: Mode::Rw,
                ..
            } = &cap.kind
            else {
                continue;
            };
            let Some(offset) = start.sub(base)?.as_const() else {
                continue;
            };
            for (&field, old) in fields {
                let displacement = offset.checked_sub(field)?;
                let low = displacement.max(0);
                let high = displacement.checked_add(width.into())?.min(8);
                if low >= high {
                    continue;
                }
                let count = (high - low) as u32;
                let from = (low - displacement) as u32;
                let stored = slice(value, from, count)?;
                let old_slice = slice(old, low as u32, count)?;
                let delta = stored.sub(&old_slice)?.scale(1_i128 << (8 * low))?;
                retained.get_mut(&cap.id)?.insert(field, old.add(&delta)?);
            }
        }
    }
    for cap in &mut state.caps {
        if let (CapKind::Bytes { fields, .. }, Some(known)) =
            (&mut cap.kind, retained.remove(&cap.id))
        {
            *fields = known;
        }
    }
    state.facts.extend(derived);
    Some(())
}

fn stack_block(
    state: &mut Ty,
    base: &[Formula],
    entry_sp: &Lin,
    budget: i128,
    regs: &[u8],
    pop: bool,
) -> Option<Option<Lin>> {
    if regs.is_empty() || regs.contains(&SP) || regs.windows(2).any(|pair| pair[0] >= pair[1]) {
        return None;
    }
    let sp = state.regs.get(&SP)?;
    let size = 4 * regs.len() as i128;
    let position = sp.sub(entry_sp)?.as_const()?;
    let low = if pop {
        position
    } else {
        position.checked_sub(size)?
    };
    if low < -budget
        || low.checked_add(size)? > 0
        || !entails(state, base, &Formula::Dvd(4, sp.clone()))
    {
        return None;
    }
    let mut target = None;
    for (index, &reg) in regs.iter().enumerate() {
        let offset = low + 4 * index as i128;
        if pop {
            let value = state.slots.wide.get(&offset)?.clone();
            if reg == PC {
                target = Some(value);
            } else {
                state.regs.insert(reg, value);
            }
        } else {
            let value = state.regs.get(&reg).cloned();
            state.slots.wide = slots_after_write(&state.slots.wide, Some(offset), 4, 4, value);
        }
    }
    state
        .regs
        .insert(SP, entry_sp.add_const(if pop { low + size } else { low })?);
    Some(target)
}

fn effect(instr: &Instr, state: &Ty, base: &[Formula]) -> Option<(u8, AddSub<u8>)> {
    use Operand::{Immediate, Register, ScaledRegister};
    let (rd, lhs, rhs, subtract) = match *instr {
        Instr::MovImm { rd, imm, .. } => (
            rd,
            Immediate(0),
            Immediate((imm as i128).rem_euclid(WORD)),
            false,
        ),
        Instr::Movw { rd, imm } => (rd, Immediate(0), Immediate(imm as i128), false),
        Instr::MovReg { rd, rm, .. } if rm < PC => (rd, Register(rm), Immediate(0), false),
        Instr::AddImm { rd, rn, imm, .. } | Instr::SubImm { rd, rn, imm, .. } if rn < PC => (
            rd,
            Register(rn),
            Immediate((imm as i128).rem_euclid(WORD)),
            matches!(instr, Instr::SubImm { .. }),
        ),
        Instr::AddReg {
            rd,
            rn,
            rm,
            ref shift,
            ..
        }
        | Instr::SubReg {
            rd,
            rn,
            rm,
            ref shift,
            ..
        } if rn < PC && rm < PC => {
            let rhs = match shift {
                None => Register(rm),
                Some((super::parse::ShiftKind::Lsl, amount)) if *amount < 32 => {
                    ScaledRegister(rm, 1i128 << amount)
                }
                Some((super::parse::ShiftKind::Lsr, _))
                    if state
                        .regs
                        .get(&rm)
                        .is_some_and(|x| equivalent(state, base, x, &Lin::konst(0))) =>
                {
                    Immediate(0)
                }
                _ => return None,
            };
            (rd, Register(rn), rhs, matches!(instr, Instr::SubReg { .. }))
        }
        // `rsb rd, rn, #imm`: imm - rn (the Lean lowering's affine subtraction).
        Instr::RsbImm { rd, rn, imm, .. } if rn < PC => (
            rd,
            Immediate((imm as i128).rem_euclid(WORD)),
            Register(rn),
            true,
        ),
        _ => return None,
    };
    let stack_adjustment = matches!(
        instr,
        Instr::AddImm { rn: SP, .. } | Instr::SubImm { rn: SP, .. }
    );
    (rd < SP || rd == LR || rd == SP && stack_adjustment)
        .then_some((rd, AddSub { lhs, rhs, subtract }))
}

/// A `bl` target: a checked (`fn`) function, or an assumed contract (`extern fn`, `unsafe fn`)
/// whose body is not checked. A call of an assumed contract is sound only under that contract;
/// the CLI reports it as an assumption.
pub(crate) fn callable(sig: &Sig) -> bool {
    matches!(
        sig.kind,
        crate::language::syntax::FnKind::Safe
            | crate::language::syntax::FnKind::Extern
            | crate::language::syntax::FnKind::Unsafe
    ) && supported_signature(sig)
}

fn supported_signature(sig: &Sig) -> bool {
    !(sig.syscall
        || sig.frame.is_some()
        || sig
            .take
            .iter()
            .chain(&sig.give)
            .any(|clause| match &clause.kind {
                CapKind::Token(_) => false,
                CapKind::Bytes { heap, mode, .. } => !heap || *mode != Mode::Rw,
            })
        || sig
            .borrow
            .iter()
            .any(|clause| !matches!(&clause.kind, CapKind::Bytes { heap: false, .. }))
        || sig.ins.iter().any(|(reg, _)| reg.0 >= LR)
        || sig.outs.iter().any(|(reg, _)| reg.0 >= PC))
}

pub(super) fn supports_lean(sig: &Sig) -> bool {
    supported_signature(sig)
        && sig.take.is_empty()
        && sig.give.is_empty()
        && sig.borrow.iter().all(|clause| {
            clause.guard == Formula::True
                && clause.exit_fields().is_empty()
                && matches!(
                    &clause.kind, CapKind::Bytes {fields, u8s, ..}
                        if fields.is_empty() && u8s.is_empty(),
                )
        })
}

fn field_requirements(
    required: &BTreeMap<i128, Lin>,
    known: &BTreeMap<i128, Lin>,
    shift: i128,
    resolve: impl Fn(&Lin) -> Option<Lin>,
    modulus: Option<i128>,
) -> Option<Vec<Formula>> {
    required
        .iter()
        .map(|(&offset, expected)| {
            let difference = known
                .get(&shift.checked_add(offset)?)?
                .sub(&resolve(expected)?)?;
            Some(match modulus {
                Some(modulus) => Formula::Dvd(modulus, difference),
                None => Formula::Eq(difference),
            })
        })
        .collect()
}

fn match_owned(
    state: &Ty,
    base: &[Formula],
    clauses: impl IntoIterator<Item = Option<SigCap>>,
) -> Option<Vec<Var>> {
    let mut used = Vec::new();
    for clause in clauses {
        let clause = clause?;
        if entails(state, base, &Formula::negate(clause.guard.clone())) {
            continue;
        }
        let under_guard = |goal| {
            entails(
                state,
                base,
                &crate::checker::transfer::guarded_fact(&clause.guard, goal),
            )
        };
        let cap = state.caps.iter().find(|cap| {
            cap.origin.is_none()
                && !used.contains(&cap.id)
                && under_guard(cap.guard.clone())
                && entails(
                    state,
                    base,
                    &crate::checker::transfer::guarded_fact(&cap.guard, clause.guard.clone()),
                )
                && match (&cap.kind, &clause.kind) {
                    (CapKind::Token(a), CapKind::Token(b)) => a == b,
                    (
                        CapKind::Bytes {
                            base: a,
                            len: l,
                            fields: known,
                            heap: true,
                            mode: Mode::Rw,
                            ..
                        },
                        CapKind::Bytes {
                            base: b,
                            len: m,
                            fields: required,
                            heap: true,
                            mode: Mode::Rw,
                            ..
                        },
                    ) => {
                        Formula::eq(a, b).is_some_and(under_guard)
                            && Formula::eq(l, m).is_some_and(under_guard)
                            && field_requirements(
                                required,
                                known,
                                0,
                                |value| Some(value.clone()),
                                Some(1_i128 << 64),
                            )
                            .is_some_and(|facts| facts.into_iter().all(under_guard))
                    }
                    _ => false,
                }
        })?;
        used.push(cap.id);
    }
    Some(used)
}

fn call(
    state: &mut Ty,
    names: &mut Names,
    callee: &Sig,
    caller: &Sig,
    base: &[Formula],
    entry_sp: &Lin,
    line: usize,
) -> Result<(), CheckError> {
    crate::checker::program::check_partial_call(caller, callee, line, &callee.name)?;
    let error = |rule, message| CheckError::new(rule, line, message);
    let prove = |goal: &Formula| entails(state, base, goal);
    let le = |a: &Lin, b: &Lin| Formula::le(a, b).is_some_and(|g| prove(&g));
    let stack_start = entry_sp
        .add_const(-caller.stack)
        .ok_or_else(|| error(Rule::CallStack, "caller stack range overflows"))?;
    let sp = state
        .regs
        .get(&SP)
        .filter(|sp| {
            prove(&Formula::Dvd(8, (*sp).clone()))
                && le(sp, entry_sp)
                && sp
                    .add_const(-callee.stack)
                    .is_some_and(|low| le(&stack_start, &low))
        })
        .ok_or_else(|| {
            error(
                Rule::CallStack,
                "callee stack must fit and be 8-byte aligned",
            )
        })?;
    let mut input = BTreeMap::new();
    crate::checker::point::seed_bindings(
        &mut input,
        &callee.params,
        callee
            .ins
            .iter()
            .filter_map(|(r, expected)| state.regs.get(&r.0).map(|actual| (expected, actual))),
    );
    // As the Lean `slotBinds` (`wordAt`): a parameter that only an `i32` field of a callee borrow
    // names (a stack argument, or a pointer field `p ↦ {20: i32(q)}`) is the caller's stack slot at
    // that address, or else a held `i32` field there. The field's check below decides.
    for clause in &callee.borrow {
        let CapKind::Bytes {
            base: address,
            i32s,
            ..
        } = &clause.kind
        else {
            continue;
        };
        for (&offset, value) in i32s {
            let Some(param) = value
                .as_var()
                .filter(|v| callee.params.contains(v) && !input.contains_key(v))
            else {
                continue;
            };
            let Some(word) = address
                .subst_all(&input)
                .and_then(|address| address.add_const(offset))
            else {
                continue;
            };
            let slot = state.slots.wide.iter().find(|(slot, _)| {
                entry_sp
                    .add_const(**slot)
                    .and_then(|at| Formula::eq(&at, &word))
                    .is_some_and(|goal| prove(&goal))
            });
            if let Some((_, slot_value)) = slot {
                input.insert(param, slot_value.clone());
                continue;
            }
            let held = state.caps.iter().find_map(|cap| {
                let CapKind::Bytes { base, i32s, .. } = &cap.kind else {
                    return None;
                };
                i32s.iter().find_map(|(&at, held_value)| {
                    base.add_const(at)
                        .and_then(|at| Formula::eq(&at, &word))
                        .is_some_and(|goal| prove(&goal))
                        .then(|| held_value.clone())
                })
            });
            if let Some(held_value) = held {
                input.insert(param, held_value);
            }
        }
    }
    if callee.params.iter().any(|param| !input.contains_key(param)) {
        return Err(error(Rule::CallInst, "cannot infer callee parameters"));
    }
    check_register_contract(
        &callee.ins,
        &callee.pre,
        &input,
        |r| state.regs.get(&r.0),
        |goal| match goal {
            ContractGoal::Register(have, want) => equivalent(state, base, have, want),
            ContractGoal::Condition(goal) => prove(goal),
        },
    )
    .map_err(|failure| match failure {
        ContractFailure::Register(_) => {
            error(Rule::CallArg, "callee input binding does not follow")
        }
        ContractFailure::Condition(Some(goal)) => CheckError::new(
            Rule::CallPre,
            line,
            format!(
                "callee precondition does not follow: {}",
                goal.display(names)
            ),
        ),
        ContractFailure::Condition(None) => {
            error(Rule::CallPre, "callee precondition does not follow")
        }
    })?;
    let taken = match_owned(
        state,
        base,
        callee
            .take
            .iter()
            .map(|clause| clause.instantiate_output(&input)),
    )
    .ok_or_else(|| {
        error(
            Rule::CallCap,
            "callee takes a capability the caller does not own",
        )
    })?;
    for cap in state.caps.iter().filter(|cap| taken.contains(&cap.id)) {
        if let CapKind::Bytes {
            base: start, len, ..
        } = &cap.kind
        {
            if !start.add(len).is_some_and(|end| {
                preserves_readonly_fields(caller, start, &end, |goal| prove(&goal))
            }) {
                return Err(error(
                    Rule::CallCap,
                    "callee takes storage that may contain a read-only field",
                ));
            }
        }
    }
    let mut loans = Vec::new();
    let mut frame_writes = Vec::new();
    for clause in &callee.borrow {
        let CapKind::Bytes {
            base: address,
            len,
            mode,
            fields,
            u8s,
            i32s,
            ..
        } = &clause.kind
        else {
            return Err(error(Rule::CallCap, "expected a byte borrow"));
        };
        let invalid = || error(Rule::CallCap, "overflow in callee borrow");
        // As the Lean `calleeFieldOk`: each `i32` field of a callee borrow is a signed 32-bit
        // value inside the borrow (and below, the same word as a held `i32` field).
        for (&offset, value) in i32s {
            let value = value.subst_all(&input).ok_or_else(invalid)?;
            let length = len.subst_all(&input).ok_or_else(invalid)?;
            let inside = Formula::and(vec![
                Formula::le(&Lin::konst(offset + 4), &length).ok_or_else(invalid)?,
                Formula::le(&Lin::konst(-(1 << 31)), &value).ok_or_else(invalid)?,
                Formula::le(&value, &Lin::konst((1 << 31) - 1)).ok_or_else(invalid)?,
            ]);
            if !prove(&inside) {
                return Err(error(
                    Rule::CallCap,
                    "callee i32 field is not a signed word inside its borrow",
                ));
            }
        }
        let guard = clause
            .guard
            .map_lin(&mut |e| e.subst_all(&input))
            .ok_or_else(invalid)?;
        let under_guard = |goal| prove(&crate::checker::transfer::guarded_fact(&guard, goal));
        if under_guard(Formula::False) {
            continue;
        }
        let (address, length, end) =
            crate::checker::transfer::instantiated_range(address, len, &input)
                .ok_or_else(invalid)?;
        let valid = Formula::and(vec![
            Formula::Ge(address.clone()),
            Formula::Ge(length.clone()),
            Formula::le(&end, &Lin::konst(WORD)).ok_or_else(invalid)?,
        ]);
        let mut sources = Vec::new();
        let held = state
            .caps
            .iter()
            .filter(|cap| !taken.contains(&cap.id))
            .map(|cap| (&cap.guard, &cap.kind));
        for (held_guard, kind) in held {
            let CapKind::Bytes {
                base,
                len,
                mode: held_mode,
                fields: held_fields,
                u8s: held_u8s,
                i32s: held_i32s,
                ..
            } = kind
            else {
                continue;
            };
            if held_mode.permits(*mode) {
                let limit = base.add(len).ok_or_else(invalid)?;
                let bounds = crate::checker::transfer::loan_bounds(
                    &address, &length, &end, base, &limit, false,
                )
                .ok_or_else(invalid)?;
                let mut requirements = vec![held_guard.clone(), bounds];
                let shift = address.sub(base).and_then(|diff| diff.as_const());
                if !fields.is_empty() || !u8s.is_empty() || !i32s.is_empty() {
                    let Some(shift) = shift else { continue };
                    for (required, known, modulus) in [
                        (fields, held_fields, Some(1_i128 << 64)),
                        (u8s, held_u8s, None),
                        (i32s, held_i32s, Some(WORD)),
                    ] {
                        let Some(conditions) = field_requirements(
                            required,
                            known,
                            shift,
                            |expr| expr.subst_all(&input),
                            modulus,
                        ) else {
                            requirements.push(Formula::False);
                            break;
                        };
                        requirements.extend(conditions);
                    }
                }
                sources.push(Formula::and(requirements));
            }
        }
        // As the Lean `callerCovers`: some held borrow covers the loan; otherwise the loan
        // must lie in the caller's own frame at or above the current sp (`frameCovers`: an
        // sret result slot or outgoing stack arguments), unguarded and without fields.
        let held_cover = under_guard(Formula::or(sources.clone()));
        // As the Lean `calleeFieldOk` with a caller slot: an `i32` field of a loan in the frame is
        // the caller's stack slot at its (4-aligned) address.
        let slot_fields = i32s.iter().all(|(&offset, value)| {
            let (Some(word), Some(value)) = (address.add_const(offset), value.subst_all(&input))
            else {
                return false;
            };
            prove(&Formula::Dvd(4, word.clone()))
                && state.slots.wide.iter().any(|(slot, slot_value)| {
                    entry_sp
                        .add_const(*slot)
                        .and_then(|at| Formula::eq(&at, &word))
                        .is_some_and(|goal| prove(&goal))
                        && slot_value
                            .sub(&value)
                            .is_some_and(|difference| prove(&Formula::Dvd(WORD, difference)))
                })
        });
        let in_frame = fields.is_empty()
            && u8s.is_empty()
            && slot_fields
            && clause.guard == Formula::True
            && under_guard(Formula::and(vec![
                Formula::le(sp, &address).ok_or_else(invalid)?,
                Formula::le(&end, entry_sp).ok_or_else(invalid)?,
            ]));
        if !under_guard(valid) || !(held_cover || in_frame) {
            return Err(error(
                Rule::CallCap,
                "callee borrow is outside caller permissions",
            ));
        }
        // As the Lean `sepOk`: one loan in the caller's frame and the other in a held borrow are
        // apart (the caller's borrows lie outside its stack region).
        let frame_only = in_frame && !held_cover;
        for (other_start, other_end, other_mode, other_guard, other_frame, other_held) in &loans {
            if (frame_only && *other_held) || (*other_frame && held_cover) {
                continue;
            }
            if *mode == Mode::Rw || *other_mode == Mode::Rw {
                let apart = Formula::or(vec![
                    Formula::le(&end, other_start).ok_or_else(invalid)?,
                    Formula::le(other_end, &address).ok_or_else(invalid)?,
                ]);
                if !under_guard(crate::checker::transfer::guarded_fact(other_guard, apart)) {
                    return Err(error(Rule::CallCap, "callee mutable borrows may overlap"));
                }
            }
        }
        if *mode == Mode::Rw && !preserves_readonly_fields(caller, &address, &end, under_guard) {
            return Err(error(
                Rule::CallCap,
                "callee may overwrite a read-only field",
            ));
        }
        if *mode == Mode::Rw && !held_cover {
            frame_writes.push((address.clone(), end.clone()));
        }
        loans.push((address, end, *mode, guard, frame_only, held_cover));
    }

    // As the Lean `slotKept`: a slot survives when it is at or above sp and apart from each
    // writable loan of the caller's frame.
    let slots =
        crate::checker::point::stable_slots(&state.slots.wide, std::iter::empty(), |offset| {
            entry_sp.add_const(offset).is_some_and(|address| {
                le(sp, &address)
                    && frame_writes.iter().all(|(start, end)| {
                        le(end, &address)
                            || address
                                .add_const(4)
                                .is_some_and(|slot_end| le(&slot_end, start))
                    })
            })
        });
    let overflow = || error(Rule::Syntax, "overflow in call result");
    let (regs, output) = crate::checker::program::call_registers(
        names,
        callee,
        input,
        |names, _, _| names.fresh("x"),
        |_| {
            state
                .regs
                .iter()
                .filter(|(r, _)| **r != LR && KEPT.contains(r))
                .map(|(&r, value)| (r, value.clone()))
                .collect::<BTreeMap<_, _>>()
        },
        |regs, r, value| {
            regs.insert(r.0, value);
        },
        overflow,
    )?;
    for fact in &callee.post {
        state.facts.push(
            fact.map_lin(&mut |e| e.subst_all(&output))
                .ok_or_else(overflow)?,
        );
    }
    let taken_ranges = state
        .caps
        .iter()
        .filter(|cap| taken.contains(&cap.id))
        .filter_map(|cap| match &cap.kind {
            CapKind::Bytes { base, len, .. } => Some(base.add(len).map(|end| (base, end))),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()
        .ok_or_else(overflow)?;
    let writes = loans
        .iter()
        .filter(|(_, _, mode, guard, _, _)| {
            *mode == Mode::Rw && !entails(state, base, &Formula::negate(guard.clone()))
        })
        .map(|(start, end, _, _, _, _)| (start, end))
        .chain(taken_ranges.iter().map(|(start, end)| (*start, end)));
    let writes: Vec<(&Lin, &Lin)> = writes.collect();
    // As the Lean `fldKept`: an `i32` field survives the call when its word is apart from every
    // writable loan (the callee's stack is apart from the caller's borrows).
    let kept_i32s: Vec<BTreeMap<i128, Lin>> = state
        .caps
        .iter()
        .map(|cap| match &cap.kind {
            CapKind::Bytes {
                base: start, i32s, ..
            } => i32s
                .iter()
                .filter(|(offset, _)| {
                    start.add_const(**offset).is_some_and(|word| {
                        word.add_const(4).is_some_and(|word_end| {
                            let below = |a: &Lin, b: &Lin| {
                                Formula::le(a, b).is_some_and(|goal| entails(state, base, &goal))
                            };
                            // one order, or their disjunction (as `sepOk`)
                            let either = |a: &Lin, b: &Lin, c: &Lin, d: &Lin| match (
                                Formula::le(a, b),
                                Formula::le(c, d),
                            ) {
                                (Some(x), Some(y)) => {
                                    entails(state, base, &Formula::or(vec![x, y]))
                                }
                                _ => false,
                            };
                            writes.iter().all(|(loan, loan_end)| {
                                below(loan_end, &word)
                                    || below(&word_end, loan)
                                    || either(loan_end, &word, &word_end, loan)
                            })
                        })
                    })
                })
                .map(|(offset, value)| (*offset, value.clone()))
                .collect(),
            CapKind::Token(_) => BTreeMap::new(),
        })
        .collect();
    let retained = retained_fields(state, base, writes.iter().copied()).ok_or_else(overflow)?;
    for (cap, kept) in state.caps.iter_mut().zip(kept_i32s) {
        if let CapKind::Bytes { i32s, .. } = &mut cap.kind {
            *i32s = kept;
        }
    }
    crate::checker::program::restore_borrowed_fields(&mut state.caps, callee, &output, retained)
        .ok_or_else(overflow)?;
    crate::checker::program::remove_taken(&mut state.caps, taken);
    for clause in crate::checker::program::given_capabilities(callee, &output) {
        let clause = clause.ok_or_else(overflow)?;
        if let Some(fact) = capability_facts(
            &clause.guard,
            &clause.kind,
            CapabilityValidity::FieldBounds,
            WORD,
        ) {
            state.facts.push(fact);
        }
        state
            .caps
            .push(Owned::from_clause(names.fresh("cap"), None, clause));
    }
    state.regs = regs;
    state.slots.wide = slots;
    state.extra = None;
    Ok(())
}

pub(super) fn function(
    func: &Func,
    sig: &Sig,
    signatures: &BTreeMap<String, Sig>,
    // Callees a `blx` may resolve to, with their entry addresses in the linked image (the Lean
    // `Fn.callees` of the function).
    pointers: &[(String, u64)],
    names: &mut Names,
) -> Result<Record, CheckError> {
    let error = |rule, line, message: &str| CheckError::new(rule, line, message);
    if !supported_signature(sig) {
        return Err(error(
            Rule::Profile,
            sig.line,
            "signature outside the Thumb profile",
        ));
    }
    let count = func.instrs.len();
    if count == 0 {
        return Err(error(Rule::Cfg, func.line, "empty Thumb function"));
    }

    let kept: Vec<_> = KEPT
        .into_iter()
        .map(|r| (r, names.fresh(Target::Thumb.reg_name(Reg(r)))))
        .collect();
    let mut entry = Ty {
        regs: kept.iter().map(|&(r, v)| (r, Lin::var(v))).collect(),
        facts: sig.pre.clone(),
        caps: sig
            .borrow
            .iter()
            .cloned()
            .enumerate()
            .map(|(index, clause)| (Some(index), clause))
            .chain(sig.take.iter().cloned().map(|clause| (None, clause)))
            .map(|(origin, clause)| Owned::from_clause(names.fresh("cap"), origin, clause))
            .collect(),
        ..Default::default()
    };
    for (r, value) in &sig.ins {
        if let Some(existing) = entry.regs.get(&r.0) {
            entry
                .facts
                .push(congruence(existing, value).ok_or_else(|| {
                    error(Rule::Syntax, sig.line, "overflow in an entry binding")
                })?);
        } else {
            entry.regs.insert(r.0, value.clone());
        }
    }
    let mut base: Vec<_> = sig
        .entry_caps()
        .filter(|clause| matches!(clause.kind, CapKind::Bytes { .. }))
        .map(|clause| {
            capability_facts(
                &clause.guard,
                &clause.kind,
                CapabilityValidity::FieldBounds,
                WORD,
            )
            .ok_or_else(|| error(Rule::Sig, sig.line, "overflow in capability bounds"))
        })
        .collect::<Result<_, _>>()?;
    for clause in &sig.borrow {
        if let CapKind::Bytes { u8s, len, .. } = &clause.kind {
            for (&offset, value) in u8s {
                let invalid = || error(Rule::Sig, sig.line, "overflow in byte field");
                let mut facts = Formula::unsigned_bounds(value, 256)
                    .ok_or_else(invalid)?
                    .to_vec();
                facts.push(Formula::le(&Lin::konst(offset + 1), len).ok_or_else(invalid)?);
                base.push(crate::checker::transfer::guarded_fact(
                    &clause.guard,
                    Formula::and(facts),
                ));
            }
        }
    }
    // As the Lean `baseFacts`: an `in` binding of a kept register (`in sp: int(e)`, the
    // caller's stacked arguments) is congruent to its entry variable at every point.
    let mut sp_alias = None;
    for (r, value) in &sig.ins {
        if let Some(&(_, var)) = kept.iter().find(|(k, _)| *k == r.0) {
            base.push(
                congruence(&Lin::var(var), value)
                    .ok_or_else(|| error(Rule::Syntax, sig.line, "overflow in an entry binding"))?,
            );
            if r.0 == SP {
                sp_alias = Some((Lin::var(var), value.clone()));
            }
        }
    }
    let entry_sp = &entry.regs[&SP];
    let stack_start = entry_sp
        .add_const(-sig.stack)
        .ok_or_else(|| error(Rule::Sig, sig.line, "overflow in the stack range"))?;
    base.extend([
        Formula::le(&Lin::konst(sig.stack), entry_sp).unwrap(),
        Formula::lt(entry_sp, &Lin::konst(WORD)).unwrap(),
        Formula::Dvd(8, entry_sp.clone()),
    ]);
    let entry_lr = entry.regs[&LR].clone();
    base.extend(Formula::unsigned_bounds(&entry_lr, WORD).unwrap());
    let entry_sp = entry_sp.clone();
    let slot = |address: &Lin| address.sub(&entry_sp).and_then(|offset| offset.as_const());
    let target_index = |index: usize, label: &str| {
        func.labels
            .get(label)
            .copied()
            // `b f` inside `f` (as `while (1)` written in assembly): back to the entry point.
            .or_else(|| (label == func.name).then_some(0))
            .filter(|&target| target < count)
            .ok_or_else(|| {
                error(
                    Rule::Cfg,
                    func.instrs[index].line,
                    "branch target outside function",
                )
            })
    };
    let successors = func
        .instrs
        .iter()
        .enumerate()
        .map(|(index, p)| {
            let mut next = Vec::new();
            match &p.instr {
                Instr::B { target } => next.push(target_index(index, target)?),
                Instr::BCond { target, .. } | Instr::Cbz { target, .. } => {
                    next.push(target_index(index, target)?);
                    next.extend((index + 1 < count).then_some(index + 1));
                }
                Instr::Bx { .. } | Instr::Pop { pop_pc: true, .. } => {}
                _ => next.extend((index + 1 < count).then_some(index + 1)),
            }
            Ok(next)
        })
        .collect::<Result<Vec<_>, CheckError>>()?;
    check_it_blocks(func, &successors)?;
    let layout = crate::checker::cfg::interval_layout(successors, |_, _| Ok::<_, CheckError>(()))?;
    let spans = crate::checker::cfg::loop_spans(&layout.bodies, |index| index);
    if let Some(head) = crate::checker::cfg::crossing_loop(&spans) {
        return Err(error(
            Rule::Cfg,
            func.instrs[head].line,
            "crossing loop intervals",
        ));
    }
    for (from, next) in layout.successors.iter().enumerate() {
        if next
            .iter()
            .any(|&to| spans.iter().any(|span| span.enters_middle(from, to)))
        {
            return Err(error(
                Rule::Cfg,
                func.instrs[from].line,
                "edge enters the middle of a loop",
            ));
        }
    }
    let mut invariants = BTreeMap::new();
    let mut loops = Vec::new();
    for (index, p) in func.instrs.iter().enumerate() {
        let annotation = match (layout.bodies.get(&index), p.annots.as_slice()) {
            (None, []) => continue,
            (None, [(_, crate::language::syntax::Annot::Inv(inv))])
                if !inv.is_loop && inv.decreases.is_none() =>
            {
                inv
            }
            (Some(_), [(_, crate::language::syntax::Annot::Inv(inv))]) if inv.is_loop => inv,
            _ => {
                return Err(error(
                    Rule::LoopInv,
                    p.line,
                    "expected one invariant per Thumb loop head",
                ));
            }
        };
        let mut scope = sig
            .src_names
            .iter()
            .filter(|(var, _)| sig.params.contains(var))
            .map(|(&var, name)| (name.clone(), var))
            .collect::<crate::language::sig::Scope>();
        for &(reg, var) in &kept {
            scope
                .entry(format!("entry_{}", Target::Thumb.reg_name(Reg(reg))))
                .or_insert(var);
        }
        let vars = crate::language::sig::bind_point_variables(&annotation.vars, &mut scope, names);
        let (mut facts, measure) = crate::language::sig::point_constraints(annotation, &scope)
            .map_err(|msg| CheckError::new(Rule::LoopInv, p.line, msg))?;
        if annotation.is_loop && measure.is_none() && !sig.partial {
            return Err(error(
                Rule::LoopDecreases,
                p.line,
                "missing decreases measure",
            ));
        }
        // The signature's entry facts are over its parameters, which no instruction changes:
        // every annotated point keeps them (each incoming edge still has to establish them,
        // in Lean by `Fn.sub`).
        for fact in &sig.pre {
            if !facts.contains(fact) {
                facts.push(fact.clone());
            }
        }
        let binding = |binding: &crate::language::syntax::SRegTy, facts: &mut Vec<Formula>| {
            let expr = binding.expr.as_ref().ok_or_else(|| {
                error(
                    Rule::LoopInv,
                    p.line,
                    "an invariant binding needs an affine expression",
                )
            })?;
            let value = crate::language::sig::lin(expr, &scope)
                .map_err(|msg| CheckError::new(Rule::LoopInv, p.line, msg))?;
            if let Some(range) = binding.range {
                facts.push(crate::language::sig::range_fact(range, &value));
            }
            Ok(value)
        };
        let mut regs: BTreeMap<_, _> = kept
            .iter()
            .map(|&(reg, var)| (reg, Lin::var(var)))
            .collect();
        for reg in &annotation.regs {
            if reg.reg.0 >= PC {
                return Err(error(Rule::LoopInv, p.line, "invariants cannot bind PC"));
            }
            regs.insert(reg.reg.0, binding(reg, &mut facts)?);
        }
        let mut wide = BTreeMap::new();
        for (offset, width, slot_binding) in &annotation.slots {
            let offset = regs
                .get(&SP)
                .and_then(|sp| sp.sub(&entry_sp))
                .and_then(|sp| sp.add_const(*offset))
                .and_then(|address| address.as_const())
                .filter(|_| *width == 4)
                .ok_or_else(|| {
                    error(
                        Rule::LoopInv,
                        p.line,
                        "expected a 4-byte slot at a fixed stack offset",
                    )
                })?;
            wide.insert(offset, binding(slot_binding, &mut facts)?);
        }
        // A spilled incoming value remains available in its stack slot.
        for &(reg, var) in &kept {
            if reg != SP
                && wide.values().any(|v| *v == Lin::var(var))
                && !annotation.regs.iter().any(|r| r.reg.0 == reg)
            {
                regs.remove(&reg);
            }
        }
        let explicit_owned = annotation
            .owns
            .as_ref()
            .map(|clauses| {
                clauses
                    .iter()
                    .map(|clause| {
                        let cap = crate::language::sig::cap(clause, &scope)
                            .map_err(|msg| CheckError::new(Rule::LoopInv, p.line, msg))?;
                        if !matches!(
                            cap.kind,
                            CapKind::Token(_)
                                | CapKind::Bytes {
                                    heap: true,
                                    mode: Mode::Rw,
                                    ..
                                }
                        ) {
                            return Err(error(
                                Rule::LoopInv,
                                p.line,
                                "'owns' expects tokens or writable heap capabilities",
                            ));
                        }
                        Ok(Owned::from_clause(names.fresh("cap"), None, cap))
                    })
                    .collect::<Result<Vec<_>, _>>()
            })
            .transpose()?;
        if let Some(measure) = measure.clone() {
            loops.push(Loop {
                head: index,
                last: *layout.bodies[&index].last().unwrap(),
                vars: vars.clone(),
                measure,
            });
        }
        invariants.insert(
            index,
            crate::checker::point::Annotation {
                state: Ty {
                    regs,
                    facts,
                    slots: StackSlots { wide, narrow: () },
                    ..Default::default()
                },
                bound: vars,
                measure,
                line: p.line,
                extra: explicit_owned,
            },
        );
    }
    // `from`: the edge's source instruction (None: the function's entry); `back`: a back edge.
    let check_invariant = |names: &mut Names,
                           target: usize,
                           incoming: &Ty,
                           expected: &[Owned],
                           from: Option<usize>,
                           back: bool| {
        let invariant = &invariants[&target];
        // the loop's number as `nocompiler.inv` counts it: annotated heads in address order
        let order = 1 + invariants
            .keys()
            .take_while(|&&head| head != target)
            .count();
        let edge = match (from, back) {
            (None, _) => "the function's entry".to_owned(),
            (Some(from), true) => format!("the back edge from line {}", func.instrs[from].line),
            (Some(from), false) => format!("the entry edge from line {}", func.instrs[from].line),
        };
        let fail_with = |what: String| {
            CheckError::new(
                Rule::LoopInv,
                invariant.line,
                format!(
                    "loop {order} (head at line {}): {edge} does not establish the invariant: {what}",
                    invariant.line
                ),
            )
        };
        let fail = || fail_with("its capabilities".to_owned());
        invariant.check_edge(
            names,
            incoming,
            |names, ann, source| {
                let mut subst = BTreeMap::new();
                crate::checker::point::seed_bindings(
                    &mut subst,
                    &ann.bound,
                    ann.state.regs.iter().filter_map(|(reg, expected)| {
                        source.regs.get(reg).map(|actual| (expected, actual))
                    }),
                );
                crate::checker::point::seed_bindings(
                    &mut subst,
                    &ann.bound,
                    ann.state.slots.wide.iter().filter_map(|(slot, expected)| {
                        source.slots.wide.get(slot).map(|actual| (expected, actual))
                    }),
                );
                if let Some(v) = ann.bound.iter().find(|v| !subst.contains_key(v)) {
                    return Err(fail_with(format!(
                        "no incoming register or slot binds its variable {}",
                        Lin::var(*v).display(names)
                    )));
                }
                Ok(subst)
            },
            |names, ann, source, subst| {
                crate::checker::point::check_bindings(
                    &source.regs,
                    &ann.state.regs,
                    subst,
                    |a, b| equivalent(source, &base, a, b),
                )
                .map_err(|error| match error {
                    crate::checker::point::BindingMismatch::Value { key, .. } => {
                        fail_with(format!("the value of {}", Target::Thumb.reg_name(Reg(key))))
                    }
                    crate::checker::point::BindingMismatch::Overflow => {
                        fail_with("a register value (overflow)".to_owned())
                    }
                })?;
                crate::checker::point::check_bindings(
                    &source.slots.wide,
                    &ann.state.slots.wide,
                    subst,
                    |a, b| equivalent(source, &base, a, b),
                )
                .map_err(|error| match error {
                    crate::checker::point::BindingMismatch::Value { key, .. } => {
                        fail_with(format!("the stack slot at entry sp {key:+}"))
                    }
                    crate::checker::point::BindingMismatch::Overflow => {
                        fail_with("a stack slot (overflow)".to_owned())
                    }
                })?;
                let expected_owned = expected
                    .iter()
                    .filter(|cap| cap.origin.is_none())
                    .map(|cap| cap.clause().instantiate_output(subst));
                if match_owned(source, &base, expected_owned).is_none_or(|matched| {
                    matched.len()
                        != source
                            .caps
                            .iter()
                            .filter(|cap| {
                                cap.origin.is_none()
                                    && !entails(source, &base, &Formula::negate(cap.guard.clone()))
                            })
                            .count()
                }) {
                    return Err(fail());
                }
                for cap in expected.iter().filter(|cap| cap.origin.is_some()) {
                    let Some(actual) = source.caps.iter().find(|other| other.origin == cap.origin)
                    else {
                        return Err(fail());
                    };
                    let CapKind::Bytes {
                        fields: wanted,
                        u8s: wanted_bytes,
                        ..
                    } = &cap.kind
                    else {
                        return Err(fail());
                    };
                    let CapKind::Bytes {
                        fields: known,
                        u8s: known_bytes,
                        ..
                    } = &actual.kind
                    else {
                        return Err(fail());
                    };
                    let guard = cap
                        .guard
                        .map_lin(&mut |e| e.subst_all(subst))
                        .ok_or_else(fail)?;
                    let implies = |fact| {
                        entails(
                            source,
                            &base,
                            &crate::checker::transfer::guarded_fact(&guard, fact),
                        )
                    };
                    if !implies(actual.guard.clone()) {
                        return Err(fail());
                    }
                    if !implies(Formula::False) {
                        for (needed, have, modulus) in [
                            (wanted, known, Some(1_i128 << 64)),
                            (wanted_bytes, known_bytes, None),
                        ] {
                            let goals = field_requirements(
                                needed,
                                have,
                                0,
                                |e| e.subst_all(subst),
                                modulus,
                            )
                            .ok_or_else(fail)?;
                            if !goals.into_iter().all(implies) {
                                return Err(fail());
                            }
                        }
                    }
                }
                // conjunct by conjunct, to name the first one that does not follow
                for fact in &ann.state.facts {
                    let Some(goal) = fact.map_lin(&mut |e| e.subst_all(subst)) else {
                        return Err(fail_with(format!(
                            "the conjunct {} (overflow)",
                            fact.display(names)
                        )));
                    };
                    if !entails(source, &base, &goal) {
                        return Err(fail_with(format!(
                            "the conjunct {} (on this edge: {})",
                            fact.display(names),
                            goal.display(names)
                        )));
                    }
                }
                Ok(())
            },
        )
    };
    let mut points = vec![None; count];
    let mut context = (&mut *names, BTreeMap::<usize, Vec<Owned>>::new());
    // The source of each forward edge into each point, in the order `check_points` delivers
    // them (None: the function's entry), for the loop invariant diagnostics.
    let edge_sources = std::cell::RefCell::new(vec![Vec::<Option<usize>>::new(); count]);
    if count > 0 {
        edge_sources.borrow_mut()[0].push(None);
    }
    check_points(
        &mut context,
        layout.order,
        count,
        entry,
        crate::checker::cfg::PointPolicy {
            point: &mut |(names, loop_caps), index, incoming| {
                let state = match incoming.as_slice() {
                    [] => None,
                    edges if invariants.contains_key(&index) => {
                        let invariant = &invariants[&index];
                        let mut head = invariant.state.clone();
                        head.caps = edges[0].caps.clone();
                        if let Some(explicit) = &invariant.extra {
                            head.caps.retain(|cap| cap.origin.is_some());
                            head.caps.extend(explicit.iter().cloned());
                        }
                        let from = edge_sources.borrow()[index].clone();
                        for (at, edge) in edges.iter().enumerate() {
                            check_invariant(
                                names,
                                index,
                                edge,
                                &head.caps,
                                from.get(at).copied().flatten(),
                                false,
                            )?;
                        }
                        loop_caps.insert(index, head.caps.clone());
                        for cap in head.caps.iter().filter(|cap| cap.origin.is_none()) {
                            if let Some(fact) = capability_facts(
                                &cap.guard,
                                &cap.kind,
                                CapabilityValidity::FieldBounds,
                                WORD,
                            ) {
                                head.facts.push(fact);
                            }
                        }
                        Some(head)
                    }
                    [state] => Some(state.clone()),
                    [first, peers @ ..] => {
                        let caps = crate::checker::point::join_capabilities(
                            &first.caps,
                            peers.iter().map(|point| point.caps.as_slice()),
                            |a, b| a.id == b.id,
                            crate::checker::point::merge_capability,
                        );
                        if caps.len() != first.caps.len()
                            || peers.iter().any(|point| point.caps.len() != caps.len())
                        {
                            return Err(error(
                                Rule::Join,
                                func.instrs[index].line,
                                "incoming ownership differs",
                            ));
                        }
                        let (mut facts, wide) = first.join_facts_and_slots(peers, |fact| fact);
                        let regs = crate::checker::point::join_sparse_registers(
                            &first.regs,
                            peers.iter().map(|p| &p.regs),
                            |_| names.fresh("x"),
                        );
                        // A register whose incoming values differ is a fresh value at the join;
                        // when every edge has it in a word, the join says so (each edge is
                        // checked against this point, in Lean too).
                        for (reg, joined) in &regs {
                            if first.regs.get(reg) != Some(joined)
                                && std::iter::once(first).chain(peers).all(|edge| {
                                    edge.regs
                                        .get(reg)
                                        .is_some_and(|value| in_word(edge, &base, value))
                                })
                                && let Some(bounds) = Formula::unsigned_bounds(joined, WORD)
                            {
                                facts.extend(bounds);
                            }
                        }
                        // ... and the range every edge has it in: the hull of constants
                        // (`movs r1, #20` and `#28` join to 20 <= x <= 28), else a byte or
                        // halfword bound each edge entails.
                        for (reg, joined) in &regs {
                            if first.regs.get(reg) == Some(joined) {
                                continue;
                            }
                            let values: Vec<&Lin> = std::iter::once(first)
                                .chain(peers)
                                .filter_map(|edge| edge.regs.get(reg))
                                .collect();
                            if values.len() != peers.len() + 1 {
                                continue;
                            }
                            let constants: Option<Vec<i128>> =
                                values.iter().map(|v| v.as_const()).collect();
                            let range = match constants {
                                Some(cs) => cs
                                    .iter()
                                    .min()
                                    .zip(cs.iter().max())
                                    .map(|(&lo, &hi)| (lo, hi)),
                                None => [255, 65535].into_iter().find_map(|ceiling| {
                                    std::iter::once(first)
                                        .chain(peers)
                                        .zip(&values)
                                        .all(|(edge, value)| {
                                            [
                                                Formula::le(&Lin::konst(0), value),
                                                Formula::le(value, &Lin::konst(ceiling)),
                                            ]
                                            .into_iter()
                                            .all(|g| g.is_some_and(|g| entails(edge, &base, &g)))
                                        })
                                        .then_some((0, ceiling))
                                }),
                            };
                            if let Some((lo, hi)) = range {
                                facts.extend(Formula::le(&Lin::konst(lo), joined));
                                facts.extend(Formula::le(joined, &Lin::konst(hi)));
                            }
                        }
                        // ... and a bound by a register value all edges agree on, when every
                        // edge has it (`min(a, b) <= a` survives a join of a and b).
                        for (reg, joined) in &regs {
                            if first.regs.get(reg) == Some(joined) {
                                continue;
                            }
                            for (other, bound) in &regs {
                                if other == reg || first.regs.get(other) != Some(bound) {
                                    continue;
                                }
                                for below in [true, false] {
                                    let holds = std::iter::once(first).chain(peers).all(|edge| {
                                        edge.regs.get(reg).is_some_and(|value| {
                                            let goal = if below {
                                                Formula::le(value, bound)
                                            } else {
                                                Formula::le(bound, value)
                                            };
                                            goal.is_some_and(|goal| entails(edge, &base, &goal))
                                        })
                                    });
                                    let fact = if below {
                                        Formula::le(joined, bound)
                                    } else {
                                        Formula::le(bound, joined)
                                    };
                                    if holds && let Some(fact) = fact {
                                        facts.push(fact);
                                    }
                                }
                            }
                        }
                        Some(Ty {
                            regs,
                            facts,
                            caps,
                            slots: StackSlots { wide, narrow: () },
                            extra: crate::checker::point::agreed(
                                &first.extra,
                                peers.iter().map(|p| &p.extra),
                            )
                            .flatten(),
                        })
                    }
                };
                points[index] = state.clone();
                Ok(state)
            },
            transfer: &mut |context, index, state| {
                let body = |(names, _): &mut (&mut Names, BTreeMap<usize, Vec<Owned>>),
                            index: usize,
                            mut state: Ty|
                 -> Result<Step<Ty, Ty>, CheckError> {
                    let p = &func.instrs[index];
                    let store = |state: &mut Ty,
                                 names: &mut Names,
                                 address: &Lin,
                                 rt: u8,
                                 width: u8,
                                 align: u8,
                                 line: usize|
                     -> Result<(), CheckError> {
                        let address = address.clone();
                        let access = Access {
                            address: &address,
                            width: width as i128,
                        };
                        let region =
                            memory_region(&*state, &base, sig, &stack_start, access, align, true)
                                .ok_or_else(|| {
                                error(
                                    Rule::MemWrite,
                                    line,
                                    "store is not covered by an aligned writable range",
                                )
                            })?;
                        if !address.add_const(width as i128).is_some_and(|end| {
                            preserves_readonly_fields(sig, &address, &end, |goal| {
                                entails(&*state, &base, &goal)
                            })
                        }) {
                            return Err(error(
                                Rule::MemWrite,
                                line,
                                "store may overwrite a read-only field",
                            ));
                        }
                        let stored = state.regs.get(&rt).cloned();
                        let in_frame = matches!(region, Memory::Stack);
                        write_fields(
                            &mut *state,
                            &base,
                            names,
                            &address,
                            width,
                            stored.as_ref(),
                            in_frame,
                        )
                        .ok_or_else(|| error(Rule::MemWrite, line, "overflow in field update"))?;
                        if matches!(region, Memory::Stack) {
                            let offset = slot(&address);
                            let value = offset
                                .filter(|off| off % 4 == 0)
                                .and_then(|_| state.regs.get(&rt))
                                .cloned();
                            state.slots.wide = slots_after_write(
                                &state.slots.wide,
                                offset,
                                width as i128,
                                4,
                                value,
                            );
                        }
                        Ok(())
                    };
                    // POP to PC in the final IT slot has two successors. Check
                    // the taken return normally and propagate the skipped state.
                    // Any other predicated instruction: its ordinary step from the state with the
                    // condition's fact, and the skipped edge to the next instruction with the
                    // negated fact (as the Lean checker's IT handling).
                    let mut skip_edge = None;
                    let (operation, skipped) = match &p.instr {
                        Instr::Predicated { cond, instr }
                            if matches!(**instr, Instr::Pop { pop_pc: true, .. }) =>
                        {
                            let mut skipped = state.clone();
                            if let Some((yes, no)) = condition(&state, &base, *cond) {
                                state.facts.insert(0, yes);
                                skipped.facts.insert(0, no);
                            }
                            (&**instr, Some(skipped))
                        }
                        Instr::Predicated { cond, instr } => {
                            let mut skipped = state.clone();
                            if let Some((yes, no)) = condition(&state, &base, *cond) {
                                state.facts.insert(0, yes);
                                skipped.facts.insert(0, no);
                            }
                            skip_edge = Some(skipped);
                            (&**instr, None)
                        }
                        other => (other, None),
                    };
                    let mut resolved = match operation {
                        // As the Lean lowering: the load (the monitor is not in the typed state).
                        Instr::Ldrex { rt, rn, imm, width } => Instr::Load {
                            rt: *rt,
                            width: *width,
                            align: *width,
                            signed: false,
                            mode: AddrMode::Offset { rn: *rn, imm: *imm },
                        },
                        Instr::Clrex | Instr::Msr { .. } | Instr::Cps => Instr::Nop,
                        other => other.clone(),
                    };
                    if let Instr::PureOp {
                        mask_reg: Some((rn, rm)),
                        zero_mask,
                        clear_mask,
                        mask_nonnegative,
                        ..
                    } = &mut resolved
                        && let Some((bits, clear, signed)) = state
                            .regs
                            .get(rm)
                            .and_then(Lin::as_const)
                            .map(|n| n.rem_euclid(WORD) as u32)
                            .and_then(super::parse::and_mask)
                    {
                        *zero_mask = Some((*rn, bits));
                        *clear_mask = clear;
                        *mask_nonnegative = signed;
                    }
                    let operation = &resolved;
                    let step = (|| {
                        match operation {
                            Instr::Bx { rm: LR, cond: None } => {
                                if !state.regs.get(&LR).is_some_and(|value| {
                                    equivalent(&state, &base, value, &entry_lr)
                                }) {
                                    return Err(error(
                                        Rule::RetPreserved,
                                        p.line,
                                        "lr does not hold the return address",
                                    ));
                                }
                                return Ok(Step::Return(state));
                            }
                            Instr::Push { regs } => {
                                stack_block(&mut state, &base, &entry_sp, sig.stack, regs, false)
                                    .ok_or_else(|| {
                                    error(
                                        Rule::StackShape,
                                        p.line,
                                        "push exceeds the aligned stack frame",
                                    )
                                })?;
                                let start = state.regs[&SP].clone();
                                let width = (4 * regs.len()) as u8;
                                let end = start.add_const(width as i128).ok_or_else(|| {
                                    error(Rule::StackShape, p.line, "overflow in push range")
                                })?;
                                if !preserves_readonly_fields(sig, &start, &end, |goal| {
                                    entails(&state, &base, &goal)
                                }) {
                                    return Err(error(
                                        Rule::MemWrite,
                                        p.line,
                                        "push may overwrite a read-only field",
                                    ));
                                }
                                write_fields(&mut state, &base, names, &start, width, None, true)
                                    .ok_or_else(|| {
                                    error(Rule::MemWrite, p.line, "overflow in push field update")
                                })?;
                            }
                            Instr::Pop { regs, pop_pc } => {
                                let mut regs = regs.clone();
                                if *pop_pc {
                                    if regs.contains(&LR) {
                                        return Err(error(
                                            Rule::Profile,
                                            p.line,
                                            "pop cannot restore both lr and pc",
                                        ));
                                    }
                                    regs.push(PC);
                                }
                                let target = stack_block(
                                    &mut state, &base, &entry_sp, sig.stack, &regs, true,
                                )
                                .ok_or_else(|| {
                                    error(
                                        Rule::StackShape,
                                        p.line,
                                        "pop requires known aligned stack slots",
                                    )
                                })?;
                                if let Some(target) = target {
                                    if !equivalent(&state, &base, &target, &entry_lr) {
                                        return Err(error(
                                            Rule::RetPreserved,
                                            p.line,
                                            "popped pc does not hold the return address",
                                        ));
                                    }
                                    return Ok(match skipped {
                                        Some(next) => {
                                            Step::ConditionalReturn(state, index + 1, next)
                                        }
                                        None => Step::Return(state),
                                    });
                                }
                            }
                            Instr::B { target } => {
                                return Ok(Step::Edges(vec![(
                                    target_index(index, target)?,
                                    state,
                                )]));
                            }
                            Instr::Cbz { nz, rn, target } => {
                                let target = target_index(index, target)?;
                                let guards = state.regs.get(rn).map(|value| {
                                    let bounded = in_word(&state, &base, value);
                                    let zero = if bounded {
                                        Formula::Eq(value.clone())
                                    } else {
                                        Formula::Dvd(WORD, value.clone())
                                    };
                                    crate::checker::transfer::branch_guards(zero, !nz)
                                });
                                return Ok(conditional_edges(&state, target, index + 1, guards));
                            }
                            Instr::It { .. } | Instr::Nop | Instr::Barrier => {}
                            Instr::BCond { cond, target } => {
                                return Ok(conditional_edges(
                                    &state,
                                    target_index(index, target)?,
                                    index + 1,
                                    condition(&state, &base, *cond),
                                ));
                            }
                            Instr::Bl { .. } | Instr::Blx { .. } => {
                                let callee = match operation {
                                    Instr::Bl { target } => signatures.get(target),
                                    // As the Lean `ValueFlow.calleePointer`: the register holds a
                                    // callee's entry with the Thumb bit set.
                                    Instr::Blx { rm } => {
                                        let value = state.regs.get(rm).ok_or_else(|| {
                                            error(
                                                Rule::CallSig,
                                                p.line,
                                                "blx target is not a known value",
                                            )
                                        })?;
                                        pointers
                                            .iter()
                                            .find(|(_, entry)| {
                                                equivalent(
                                                    &state,
                                                    &base,
                                                    value,
                                                    &Lin::konst(i128::from(*entry) + 1),
                                                )
                                            })
                                            .and_then(|(name, _)| signatures.get(name))
                                    }
                                    _ => None,
                                }
                                .filter(|sig| callable(sig))
                                .ok_or_else(|| {
                                    error(
                                        Rule::CallSig,
                                        p.line,
                                        "expected a safe, extern or unsafe Thumb callee signature",
                                    )
                                })?;
                                call(&mut state, names, callee, sig, &base, &entry_sp, p.line)?;
                                // A callee that never returns (`post false`): the code after the call
                                // is unreachable. Its return address must still lie in this function
                                // (the Lean `Fn.callNext`), so a trailing call needs an instruction after
                                // it (a trap).
                                if callee.no_return() {
                                    if index + 1 >= func.instrs.len() {
                                        return Err(error(
                                            Rule::Cfg,
                                            p.line,
                                            "a call that never returns must not be the last instruction",
                                        ));
                                    }
                                    return Ok(Step::Edges(Vec::new()));
                                }
                            }
                            Instr::Movt { rd, imm } if *rd < SP || *rd == LR => {
                                let old = state.regs.get(rd).and_then(Lin::as_const).ok_or_else(
                                    || {
                                        error(
                                            Rule::Profile,
                                            p.line,
                                            "movt requires a constant prior register value",
                                        )
                                    },
                                )?;
                                state.regs.insert(
                                    *rd,
                                    crate::checker::transfer::replace_halfword(old, *imm, 16, true),
                                );
                            }
                            Instr::CmpImm { rn, imm } => {
                                state.extra = state.regs.get(rn).map(|left| Compare {
                                    zero_only: false,
                                    left: left.clone(),
                                    right: Lin::konst((*imm as i128).rem_euclid(WORD)),
                                });
                            }
                            Instr::CmpReg { rn, rm } => {
                                state.extra = state.regs.get(rn).zip(state.regs.get(rm)).map(
                                    |(left, right)| Compare {
                                        zero_only: false,
                                        left: left.clone(),
                                        right: right.clone(),
                                    },
                                );
                            }
                            Instr::CmpShifted {
                                rn,
                                rm,
                                shift: super::parse::ShiftKind::Lsl,
                                amount,
                                cmn: false,
                            } => {
                                // As the Lean affine operand: `rm << k` is `rm * 2^k` modulo 2^32.
                                state.extra = state
                                    .regs
                                    .get(rn)
                                    .zip(state.regs.get(rm).and_then(|r| r.scale(1i128 << amount)))
                                    .map(|(left, right)| Compare {
                                        zero_only: false,
                                        left: left.clone(),
                                        right,
                                    });
                            }
                            Instr::CmpShifted {
                                rn,
                                rm,
                                shift: super::parse::ShiftKind::Lsr,
                                amount: amount @ 1..=31,
                                cmn: false,
                            } if state.regs.contains_key(rn)
                                && state
                                    .regs
                                    .get(rm)
                                    .is_some_and(|v| in_word(&state, &base, v)) =>
                            {
                                // As the Lean `setFlagsTy`: `rm >> k` is a fresh q with
                                // 2^k q <= rm < 2^k q + 2^k, compared with `rn`.
                                let n = state.regs[rm].clone();
                                let q = Lin::var(names.fresh("bits"));
                                let d = 1i128 << amount;
                                let overflow =
                                    || error(Rule::Syntax, p.line, "overflow in bit slice");
                                let low = q.scale(d).ok_or_else(overflow)?;
                                let mut facts =
                                    Formula::unsigned_bounds(&q, WORD).unwrap().to_vec();
                                facts.push(Formula::le(&low, &n).ok_or_else(overflow)?);
                                facts.push(
                                    Formula::lt(&n, &low.add_const(d).ok_or_else(overflow)?)
                                        .ok_or_else(overflow)?,
                                );
                                state.facts.splice(0..0, facts);
                                state.extra = Some(Compare {
                                    zero_only: false,
                                    left: state.regs[rn].clone(),
                                    right: q,
                                });
                            }
                            Instr::CmnImm { .. }
                            | Instr::CmnReg { .. }
                            | Instr::CmpShifted { .. }
                            | Instr::TestFlags => {
                                // CMN sets flags from addition, not subtraction; another shifted
                                // operand and TST (flags of an AND) are not tracked.
                                state.extra = None;
                            }
                            Instr::Load {
                                rt,
                                width,
                                align,
                                signed,
                                mode,
                            } => {
                                let (address, writeback) = memory_address(&state, &base, mode, *rt)
                                    .ok_or_else(|| {
                                        error(
                                            Rule::Profile,
                                            p.line,
                                            "unsupported or unknown Thumb load address",
                                        )
                                    })?;
                                let access = Access {
                                    address: &address,
                                    width: *width as i128,
                                };
                                if *rt == SP
                                    || *rt >= PC
                                    || memory_region(
                                        &state,
                                        &base,
                                        sig,
                                        &stack_start,
                                        access,
                                        *align,
                                        false,
                                    )
                                    .is_none()
                                {
                                    return Err(error(
                                        Rule::MemBounds,
                                        p.line,
                                        "load is not covered by an aligned byte range",
                                    ));
                                }
                                let field = read_field(
                                    &state,
                                    &base,
                                    &address,
                                    *width,
                                    *signed,
                                    sp_alias.as_ref(),
                                );
                                if let Some((reg, value)) = writeback {
                                    state.regs.insert(reg, value);
                                }
                                if let Some(value) = field {
                                    state.regs.insert(*rt, value);
                                    return Ok(Step::Edges(vec![(index + 1, state)]));
                                }
                                if *width == 4
                                    && let Some(value) = slot(&address)
                                        .and_then(|offset| state.slots.wide.get(&offset))
                                        .cloned()
                                {
                                    state.regs.insert(*rt, value);
                                    return Ok(Step::Edges(vec![(index + 1, state)]));
                                }
                                let value = Lin::var(names.fresh("x"));
                                let extension = if *signed {
                                    crate::checker::transfer::LoadExtension::Word
                                } else {
                                    crate::checker::transfer::LoadExtension::Zero
                                };
                                let (_, bound) = crate::checker::transfer::load_limits(
                                    4,
                                    *width as i128,
                                    extension,
                                );
                                state
                                    .facts
                                    .splice(0..0, Formula::unsigned_bounds(&value, bound).unwrap());
                                state.regs.insert(*rt, value);
                            }
                            Instr::Store {
                                rt,
                                width,
                                align,
                                mode,
                            } => {
                                let (address, writeback) = memory_address(&state, &base, mode, *rt)
                                    .ok_or_else(|| {
                                        error(
                                            Rule::Profile,
                                            p.line,
                                            "unsupported or unknown Thumb store address",
                                        )
                                    })?;
                                store(&mut state, names, &address, *rt, *width, *align, p.line)?;
                                if let Some((reg, value)) = writeback {
                                    state.regs.insert(reg, value);
                                }
                            }
                            Instr::MulLong { lo, hi, .. }
                                if (*lo < SP || *lo == LR)
                                    && (*hi < SP || *hi == LR)
                                    && lo != hi =>
                            {
                                // As the Lean transfer (`wideMultiply`, `writeUnknowns`): two fresh
                                // words in [0, 2^32); the flags are unchanged.
                                for reg in [*lo, *hi] {
                                    let value = Lin::var(names.fresh("x"));
                                    state.facts.splice(
                                        0..0,
                                        Formula::unsigned_bounds(&value, WORD).unwrap(),
                                    );
                                    state.regs.insert(reg, value);
                                }
                            }
                            Instr::Ldrd {
                                rt,
                                rt2,
                                mode:
                                    mode @ (AddrMode::Offset { .. }
                                    | AddrMode::PreIndex { .. }
                                    | AddrMode::PostIndex { .. }),
                            } if (*rt < SP || *rt == LR)
                                && (*rt2 < SP || *rt2 == LR)
                                && rt != rt2 =>
                            {
                                // As the Lean `loadDual`: the address once, a 4-aligned word load into
                                // `rt`, a word load at address + 4 into `rt2`, then the writeback (the
                                // decoder refuses a base that is either target, or sp with writeback).
                                let (address, writeback) = memory_address(&state, &base, mode, *rt)
                                    .filter(|(_, wb)| {
                                        wb.as_ref().is_none_or(|(reg, _)| reg != rt2 && *reg != SP)
                                    })
                                    .ok_or_else(|| {
                                        error(
                                            Rule::Profile,
                                            p.line,
                                            "unsupported or unknown Thumb load address",
                                        )
                                    })?;
                                let second = address.add_const(4).ok_or_else(|| {
                                    error(Rule::Syntax, p.line, "overflow in an index expression")
                                })?;
                                let mut values = Vec::new();
                                for (address, align) in [(&address, 4), (&second, 1)] {
                                    let access = Access { address, width: 4 };
                                    if memory_region(
                                        &state,
                                        &base,
                                        sig,
                                        &stack_start,
                                        access,
                                        align,
                                        false,
                                    )
                                    .is_none()
                                    {
                                        return Err(error(
                                            Rule::MemBounds,
                                            p.line,
                                            "load is not covered by an aligned byte range",
                                        ));
                                    }
                                    let known = read_field(
                                        &state,
                                        &base,
                                        address,
                                        4,
                                        false,
                                        sp_alias.as_ref(),
                                    )
                                    .or_else(|| {
                                        slot(address)
                                            .and_then(|offset| state.slots.wide.get(&offset))
                                            .cloned()
                                    });
                                    values.push(match known {
                                        Some(value) => value,
                                        None => {
                                            let value = Lin::var(names.fresh("x"));
                                            state.facts.splice(
                                                0..0,
                                                Formula::unsigned_bounds(&value, WORD).unwrap(),
                                            );
                                            value
                                        }
                                    });
                                }
                                state.regs.insert(*rt, values[0].clone());
                                state.regs.insert(*rt2, values[1].clone());
                                if let Some((reg, value)) = writeback {
                                    state.regs.insert(reg, value);
                                }
                            }
                            Instr::Ldm {
                                rn,
                                regs,
                                writeback,
                            } if regs.iter().all(|r| *r < SP || *r == LR)
                                && !(*writeback && regs.contains(rn)) =>
                            {
                                // As the Lean `ldm`: a 4-aligned base, the words at base + 4i into the
                                // listed registers in ascending order, then `rn += 4n` with `!` (the
                                // decoder refuses a written-back base in the list).
                                let mode = if *writeback {
                                    AddrMode::PostIndex {
                                        rn: *rn,
                                        imm: 4 * regs.len() as i64,
                                    }
                                } else {
                                    AddrMode::Offset { rn: *rn, imm: 0 }
                                };
                                let (address, writeback) = memory_address(&state, &base, &mode, PC)
                                    .ok_or_else(|| {
                                        error(
                                            Rule::Profile,
                                            p.line,
                                            "unsupported or unknown Thumb load address",
                                        )
                                    })?;
                                let mut values = Vec::new();
                                for slot_index in 0..regs.len() {
                                    let word = address
                                        .add_const(4 * slot_index as i128)
                                        .ok_or_else(|| {
                                            error(
                                                Rule::Syntax,
                                                p.line,
                                                "overflow in an index expression",
                                            )
                                        })?;
                                    let align = if slot_index == 0 { 4 } else { 1 };
                                    let access = Access {
                                        address: &word,
                                        width: 4,
                                    };
                                    if memory_region(
                                        &state,
                                        &base,
                                        sig,
                                        &stack_start,
                                        access,
                                        align,
                                        false,
                                    )
                                    .is_none()
                                    {
                                        return Err(error(
                                            Rule::MemBounds,
                                            p.line,
                                            "load is not covered by an aligned byte range",
                                        ));
                                    }
                                    let known = read_field(
                                        &state,
                                        &base,
                                        &word,
                                        4,
                                        false,
                                        sp_alias.as_ref(),
                                    )
                                    .or_else(|| {
                                        slot(&word)
                                            .and_then(|offset| state.slots.wide.get(&offset))
                                            .cloned()
                                    });
                                    values.push(match known {
                                        Some(value) => value,
                                        None => {
                                            let value = Lin::var(names.fresh("x"));
                                            state.facts.splice(
                                                0..0,
                                                Formula::unsigned_bounds(&value, WORD).unwrap(),
                                            );
                                            value
                                        }
                                    });
                                }
                                for (reg, value) in regs.iter().zip(values) {
                                    state.regs.insert(*reg, value);
                                }
                                if let Some((reg, value)) = writeback {
                                    state.regs.insert(reg, value);
                                }
                            }
                            Instr::Stm {
                                rn,
                                regs,
                                writeback,
                            } if regs.iter().all(|r| *r < SP || *r == LR)
                                && !(*writeback && regs.contains(rn)) =>
                            {
                                // As the Lean `stm`: the listed registers (their values before the
                                // instruction) to base + 4i from a 4-aligned base, then the writeback.
                                let mode = if *writeback {
                                    AddrMode::PostIndex {
                                        rn: *rn,
                                        imm: 4 * regs.len() as i64,
                                    }
                                } else {
                                    AddrMode::Offset { rn: *rn, imm: 0 }
                                };
                                let (address, writeback) = memory_address(&state, &base, &mode, PC)
                                    .ok_or_else(|| {
                                        error(
                                            Rule::Profile,
                                            p.line,
                                            "unsupported or unknown Thumb store address",
                                        )
                                    })?;
                                for (slot_index, rt) in regs.iter().enumerate() {
                                    let word = address
                                        .add_const(4 * slot_index as i128)
                                        .ok_or_else(|| {
                                            error(
                                                Rule::Syntax,
                                                p.line,
                                                "overflow in an index expression",
                                            )
                                        })?;
                                    let align = if slot_index == 0 { 4 } else { 1 };
                                    store(&mut state, names, &word, *rt, 4, align, p.line)?;
                                }
                                if let Some((reg, value)) = writeback {
                                    state.regs.insert(reg, value);
                                }
                            }
                            Instr::Mrs { rd } if *rd != SP && *rd != PC => {
                                // As the Lean lowering: a fresh value in [0, 2).
                                let value = Lin::var(names.fresh("x"));
                                state
                                    .facts
                                    .splice(0..0, Formula::unsigned_bounds(&value, 2).unwrap());
                                state.regs.insert(*rd, value);
                                return Ok(Step::Edges(vec![(index + 1, state)]));
                            }
                            Instr::Strex {
                                rd,
                                rt,
                                rn,
                                imm,
                                width,
                            } if *rd != SP
                                && *rd != PC
                                && *rt != SP
                                && *rt != PC
                                && *rn != PC
                                && rd != rt
                                && rd != rn =>
                            {
                                // As the Lean lowering: the address aligned (else no step either
                                // way), a status in [0, 2) in `rd`, then two edges to the next
                                // instruction: the store done, or nothing stored.
                                let mode = AddrMode::Offset { rn: *rn, imm: *imm };
                                let (address, _) = memory_address(&state, &base, &mode, PC)
                                    .ok_or_else(|| {
                                        error(
                                            Rule::Profile,
                                            p.line,
                                            "unsupported or unknown Thumb store address",
                                        )
                                    })?;
                                if *width > 1
                                    && !entails(
                                        &state,
                                        &base,
                                        &Formula::Dvd(i128::from(*width), address.clone()),
                                    )
                                {
                                    return Err(error(
                                        Rule::MemWrite,
                                        p.line,
                                        "store is not covered by an aligned writable range",
                                    ));
                                }
                                let status = Lin::var(names.fresh("x"));
                                state
                                    .facts
                                    .splice(0..0, Formula::unsigned_bounds(&status, 2).unwrap());
                                let mut stored = state.clone();
                                store(&mut stored, names, &address, *rt, *width, *width, p.line)?;
                                stored.regs.insert(*rd, status.clone());
                                state.regs.insert(*rd, status);
                                return Ok(Step::Edges(vec![
                                    (index + 1, stored),
                                    (index + 1, state),
                                ]));
                            }
                            Instr::Strd { rt, rt2, mode }
                                if (*rt < SP || *rt == LR) && (*rt2 < SP || *rt2 == LR) =>
                            {
                                // As the Lean `storeDual`: a word store at the address (4-aligned), one
                                // at address + 4, then the writeback (the base must be neither source).
                                let (address, writeback) = memory_address(&state, &base, mode, *rt)
                                    .filter(|(_, wb)| wb.as_ref().is_none_or(|(reg, _)| reg != rt2))
                                    .ok_or_else(|| {
                                        error(
                                            Rule::Profile,
                                            p.line,
                                            "unsupported or unknown Thumb store address",
                                        )
                                    })?;
                                let second = address.add_const(4).ok_or_else(|| {
                                    error(Rule::Syntax, p.line, "overflow in an index expression")
                                })?;
                                store(&mut state, names, &address, *rt, 4, 4, p.line)?;
                                store(&mut state, names, &second, *rt2, 4, 1, p.line)?;
                                if let Some((reg, value)) = writeback {
                                    state.regs.insert(reg, value);
                                }
                            }
                            Instr::PureOp {
                                rd,
                                set_flags,
                                shift_imm:
                                    Some((
                                        super::parse::ShiftKind::Lsr | super::parse::ShiftKind::Asr,
                                        rn,
                                        bits,
                                    )),
                                ..
                            }
                            | Instr::PureOp {
                                rd,
                                set_flags,
                                zero_mask: Some((rn, bits)),
                                ..
                            } if (*rd < SP || *rd == LR)
                                && *rn < SP
                                && state.regs.get(rn).is_some_and(|v| {
                                    in_word(&state, &base, v)
                                        && (!matches!(
                                            operation,
                                            Instr::PureOp {
                                                shift_imm: Some((super::parse::ShiftKind::Asr, ..)),
                                                ..
                                            } | Instr::PureOp {
                                                mask_nonnegative: true,
                                                ..
                                            }
                                        ) || Formula::lt(v, &Lin::konst(WORD / 2))
                                            .is_some_and(|f| entails(&state, &base, &f)))
                                }) =>
                            {
                                let n = state.regs[rn].clone();
                                let q = if matches!(
                                    operation,
                                    Instr::PureOp {
                                        shift_imm: Some((super::parse::ShiftKind::Asr, _, 31..)),
                                        ..
                                    }
                                ) {
                                    Lin::konst(0)
                                } else {
                                    Lin::var(names.fresh("bits"))
                                };
                                let d = 1i128 << *bits;
                                let mut facts =
                                    Formula::unsigned_bounds(&q, WORD).unwrap().to_vec();
                                let overflow =
                                    || error(Rule::Syntax, p.line, "overflow in bit slice");
                                if matches!(
                                    operation,
                                    Instr::PureOp {
                                        shift_imm: Some(_),
                                        ..
                                    }
                                ) {
                                    let low = q.scale(d).ok_or_else(overflow)?;
                                    facts.push(Formula::le(&low, &n).ok_or_else(overflow)?);
                                    facts.push(
                                        Formula::lt(&n, &low.add_const(d).ok_or_else(overflow)?)
                                            .ok_or_else(overflow)?,
                                    );
                                    if matches!(
                                        operation,
                                        Instr::PureOp {
                                            shift_imm: Some((super::parse::ShiftKind::Asr, ..)),
                                            ..
                                        }
                                    ) {
                                        facts.push(
                                            Formula::lt(&low, &Lin::konst(WORD / 2))
                                                .ok_or_else(overflow)?,
                                        );
                                    }
                                } else if matches!(
                                    operation,
                                    Instr::PureOp {
                                        clear_mask: true,
                                        ..
                                    }
                                ) {
                                    facts.push(Formula::Dvd(d, q.clone()));
                                    facts.push(Formula::le(&q, &n).ok_or_else(overflow)?);
                                    facts.push(
                                        Formula::lt(
                                            &n,
                                            &q.add(&Lin::konst(d)).ok_or_else(overflow)?,
                                        )
                                        .ok_or_else(overflow)?,
                                    );
                                } else {
                                    facts.push(
                                        Formula::lt(&q, &Lin::konst(d)).ok_or_else(overflow)?,
                                    );
                                    facts.push(Formula::Dvd(d, n.sub(&q).ok_or_else(overflow)?));
                                }
                                state.facts.splice(0..0, facts);
                                if *set_flags {
                                    state.extra = Some(Compare {
                                        zero_only: true,
                                        left: q.clone(),
                                        right: Lin::konst(0),
                                    });
                                }
                                state.regs.insert(*rd, q);
                            }
                            Instr::PureOp {
                                rd,
                                set_flags,
                                dsp: None,
                                shift_imm: Some((kind, rn, amount)),
                                ..
                            } if (*rd < SP || *rd == LR) && *rn < SP => {
                                // Shift by an immediate, as the Lean transfer (`Lowering.affine` of the
                                // lowered `shiftImm`): `lsl #k` is the affine `rn·2^k` (mod 2^32, like
                                // every register value here); `lsr`/`asr`, or an `lsl` of an unknown
                                // register, is a fresh word in [0, 2^32).
                                let shifted = match kind {
                                    super::parse::ShiftKind::Lsl => state
                                        .regs
                                        .get(rn)
                                        .and_then(|value| value.scale(1i128 << *amount)),
                                    _ => None,
                                };
                                let value = shifted.unwrap_or_else(|| {
                                    let value = Lin::var(names.fresh("x"));
                                    state.facts.splice(
                                        0..0,
                                        Formula::unsigned_bounds(&value, WORD).unwrap(),
                                    );
                                    value
                                });
                                if *set_flags {
                                    state.extra = None;
                                }
                                state.regs.insert(*rd, value);
                            }
                            Instr::Saturate { rd } => {
                                // Q cannot affect an IT/branch condition. The lowered Lean
                                // transfer checks both clamp branches and the in-range case.
                                state.regs.insert(*rd, Lin::var(names.fresh("sat")));
                            }
                            Instr::PureOp {
                                rd,
                                set_flags,
                                dsp: None | Some(DspEffect::Packed),
                                divide: false,
                                ..
                            } if *rd < SP || *rd == LR => {
                                // Any other data-processing result (eor, orr, and, bic, mvn, mul, extends,
                                // bitfields): a fresh value with no facts. The Lean transfer knows at
                                // least that much (`Lowering.affine`, e.g. `mvn` is `-1 - x`, else a fresh
                                // word), so Lean's state is a subtype of this point.
                                let value = Lin::var(names.fresh("x"));
                                if *set_flags {
                                    state.extra = None;
                                }
                                state.regs.insert(*rd, value);
                            }
                            instr => {
                                let (dest, lowered) =
                                    effect(instr, &state, &base).ok_or_else(|| {
                                        error(
                                            Rule::Profile,
                                            p.line,
                                            "instruction outside the Thumb profile",
                                        )
                                    })?;
                                let result = lowered
                                    .evaluate(|r| state.regs.get(&r).cloned())
                                    .map_err(|_| {
                                        error(
                                            Rule::Syntax,
                                            p.line,
                                            "overflow in an index expression",
                                        )
                                    })?
                                    .ok_or_else(|| {
                                        error(
                                            Rule::Profile,
                                            p.line,
                                            "register operand has no known value",
                                        )
                                    })?;
                                if dest == SP
                                    && !entails(
                                        &state,
                                        &base,
                                        &Formula::Dvd(4, result.value.clone()),
                                    )
                                {
                                    return Err(error(
                                        Rule::StackShape,
                                        p.line,
                                        "stack adjustment is not aligned",
                                    ));
                                }
                                match instr {
                                    Instr::SubImm {
                                        rn,
                                        imm,
                                        set_flags: true,
                                        ..
                                    } => {
                                        state.extra = state.regs.get(rn).map(|left| Compare {
                                            zero_only: false,
                                            left: left.clone(),
                                            right: Lin::konst((*imm as i128).rem_euclid(WORD)),
                                        });
                                    }
                                    Instr::MovImm {
                                        set_flags: true, ..
                                    }
                                    | Instr::MovReg {
                                        set_flags: true, ..
                                    }
                                    | Instr::AddImm {
                                        set_flags: true, ..
                                    }
                                    | Instr::AddReg {
                                        set_flags: true, ..
                                    }
                                    | Instr::SubReg {
                                        set_flags: true, ..
                                    }
                                    | Instr::RsbImm {
                                        set_flags: true, ..
                                    } => {
                                        state.extra = None;
                                    }
                                    _ => {}
                                }
                                state.regs.insert(dest, result.value);
                            }
                        }
                        Ok(Step::Edges(vec![(index + 1, state)]))
                    })();
                    match (step, skip_edge) {
                        (Ok(Step::Edges(mut edges)), Some(skipped)) => {
                            edges.push((index + 1, skipped));
                            Ok(Step::Edges(edges))
                        }
                        (Ok(_), Some(_)) => Err(error(
                            Rule::Profile,
                            p.line,
                            "unsupported instruction in an IT block",
                        )),
                        (Err(error), _) => Err(error),
                        (step, None) => step,
                    }
                };
                let step = body(context, index, state)?;
                let mut sources = edge_sources.borrow_mut();
                match &step {
                    Step::Edges(edges) => {
                        for (target, _) in edges {
                            if *target > index && *target < count {
                                sources[*target].push(Some(index));
                            }
                        }
                    }
                    Step::ConditionalReturn(_, target, _) if *target > index && *target < count => {
                        sources[*target].push(Some(index));
                    }
                    _ => {}
                }
                Ok(step)
            },
            check_return: &mut |_, index, state| {
                let line = func.instrs[index].line;
                if let Some((reg, _)) = changed_preserved(
                    kept.iter().copied().filter(|&(reg, _)| reg != LR),
                    |r| state.regs.get(&r),
                    |a, b| equivalent(&state, &base, a, b),
                ) {
                    return Err(CheckError::new(
                        Rule::RetPreserved,
                        line,
                        format!(
                            "{} does not hold its entry value",
                            Target::Thumb.reg_name(Reg(reg)),
                        ),
                    ));
                }
                let mut output = BTreeMap::new();
                crate::checker::point::seed_bindings(
                    &mut output,
                    &sig.out_vars,
                    sig.outs.iter().filter_map(|(r, expected)| {
                        state.regs.get(&r.0).map(|actual| (expected, actual))
                    }),
                );
                let mut fields = Vec::new();
                for (index, clause) in sig.borrow.iter().enumerate() {
                    if entails(&state, &base, &Formula::negate(clause.guard.clone())) {
                        continue;
                    }
                    let cap = state
                        .caps
                        .iter()
                        .find(|cap| cap.origin == Some(index))
                        .unwrap();
                    if let CapKind::Bytes { fields: known, .. } = &cap.kind {
                        for (offset, expected) in clause.exit_fields() {
                            let actual = known.get(&offset).ok_or_else(|| {
                                error(
                                    Rule::RetBorrow,
                                    line,
                                    "borrowed field value is unknown at return",
                                )
                            })?;
                            fields.push((&clause.guard, expected, actual));
                        }
                    }
                }
                crate::checker::point::seed_bindings(
                    &mut output,
                    &sig.out_vars,
                    fields
                        .iter()
                        .filter(|(guard, _, _)| entails(&state, &base, guard))
                        .map(|(_, expected, actual)| (expected, *actual)),
                );
                for (guard, expected, actual) in fields {
                    if !expected
                        .subst_all(&output)
                        .and_then(|value| actual.sub(&value))
                        .is_some_and(|diff| {
                            entails(
                                &state,
                                &base,
                                &crate::checker::transfer::guarded_fact(
                                    guard,
                                    Formula::Dvd(1_i128 << 64, diff),
                                ),
                            )
                        })
                    {
                        return Err(error(
                            Rule::RetBorrow,
                            line,
                            "borrowed field does not satisfy its exit binding",
                        ));
                    }
                }
                check_register_contract(
                    &sig.outs,
                    &sig.post,
                    &output,
                    |r| state.regs.get(&r.0),
                    |goal| match goal {
                        ContractGoal::Register(have, want) => equivalent(&state, &base, have, want),
                        ContractGoal::Condition(goal) => entails(&state, &base, goal),
                    },
                )
                .map_err(|failure| {
                    let message = match failure {
                        ContractFailure::Register(_) => {
                            "return register does not satisfy its output binding"
                        }
                        ContractFailure::Condition(_) => "return postcondition does not follow",
                    };
                    error(Rule::RetOut, line, message)
                })?;
                if match_owned(
                    &state,
                    &base,
                    crate::checker::program::given_capabilities(sig, &output),
                )
                .is_none_or(|given| {
                    given.len()
                        != state
                            .caps
                            .iter()
                            .filter(|cap| {
                                cap.origin.is_none()
                                    && !entails(&state, &base, &Formula::negate(cap.guard.clone()))
                            })
                            .count()
                }) {
                    return Err(error(
                        Rule::RetGive,
                        line,
                        "return must transfer the declared capabilities",
                    ));
                }
                Ok(())
            },
            falls_off: &mut |_, index| {
                error(
                    Rule::Cfg,
                    func.instrs[index].line,
                    "control falls off the end of the function",
                )
            },
            backward: &mut |_, from, to| to <= from,
            back_edge: &mut |(names, loop_caps), from, to, state| {
                let substitution =
                    check_invariant(names, to, &state, &loop_caps[&to], Some(from), true)?;
                let Some(measure) = &invariants[&to].measure else {
                    return Ok(());
                };
                crate::checker::transfer::check_decrease(
                    measure,
                    &substitution,
                    crate::checker::transfer::DecreaseProof::SeparateGoals,
                    |fact| entails(&state, &base, fact),
                )
                .map_err(|_| {
                    error(
                        Rule::LoopDecreases,
                        func.instrs[from].line,
                        "loop measure must be nonnegative and decrease",
                    )
                })
            },
        },
    )?;
    Ok(Record {
        loops,
        kept,
        points,
        fresh: names.len(),
    })
}
