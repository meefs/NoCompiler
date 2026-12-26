//! Thumb-2 (ARMv7E-M) assembly analysis and annotation candidate emission.
//!
//! All emitted annotations are untrusted hints validated by `nocompiler safe check --target thumb`
//! (and with `--prove`, by the Lean `Armv7em` kernel checker).
use crate::{
    abi::{Arg, Layout},
    contract_ir::{Access, Expr, Input, Summary},
    flow::State as EntryState,
    heap,
    memory::{Region, Regions, Requirements},
    target::Target,
};
use nocompiler_logic::integer::checked::lin::{Lin, Var};
use nocompiler_typed::{
    language::Reg,
    thumb::parse::{AddrMode, Func, Instr, ShiftKind},
};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

const SP_NUM: u8 = 13;
const LR_NUM: u8 = 14;

fn is_preserved(reg: u8) -> bool {
    (4..=11).contains(&reg) || reg == SP_NUM
}

fn reg_name(reg: u8) -> &'static str {
    Target::Thumb.reg_name(Reg(reg))
}

/// Direct calls `(callee_symbol, is_tail_call)` in a Thumb-2 function.
pub fn calls(func: &Func) -> Vec<(&str, bool)> {
    func.instrs
        .iter()
        .filter_map(|p| match &p.instr {
            Instr::Bl { target } => Some((target.as_str(), false)),
            Instr::B { target } if !func.labels.contains_key(target) => {
                Some((target.as_str(), true))
            }
            _ => None,
        })
        .collect()
}

/// Indirect branches/calls (`bx rN` with `rN != lr`) for call-scope diagnostics.
pub fn indirect_calls(func: &Func) -> Vec<(usize, &'static str, i64)> {
    func.instrs
        .iter()
        .filter_map(|p| match p.instr {
            Instr::Bx { rm, .. } if rm != LR_NUM => Some((p.line, reg_name(rm), 0)),
            _ => None,
        })
        .collect()
}

fn successors(func: &Func, index: usize) -> Vec<usize> {
    let n = func.instrs.len();
    let next = (index + 1 < n).then_some(index + 1);
    let label = |name: &str| func.labels.get(name).copied().filter(|&t| t < n);
    match &func.instrs[index].instr {
        Instr::Bx { cond: None, .. } | Instr::Pop { pop_pc: true, .. } => vec![],
        Instr::Bx { cond: Some(_), .. } => next.into_iter().collect(),
        Instr::B { target } => label(target).into_iter().collect(),
        Instr::BCond { target, .. } | Instr::Cbz { target, .. } => {
            let mut out = Vec::new();
            if let Some(t) = label(target) {
                out.push(t);
            }
            if let Some(f) = next
                && !out.contains(&f)
            {
                out.push(f);
            }
            out
        }
        _ => next.into_iter().collect(),
    }
}

fn build_successors(func: &Func) -> Vec<Vec<usize>> {
    (0..func.instrs.len())
        .map(|i| successors(func, i))
        .collect()
}

fn addr_sp_delta(mode: &AddrMode) -> i128 {
    match *mode {
        AddrMode::PreIndex { rn: SP_NUM, imm } | AddrMode::PostIndex { rn: SP_NUM, imm } => {
            i128::from(imm)
        }
        _ => 0,
    }
}

/// The stack frame on entry to instruction `head`, from the straight-line code laid out before it:
/// the depth below the entry `sp` and the 4-byte slots (offset from the entry `sp`, register)
/// written by `push` of a register that still held its entry value. `None` when the code before
/// `head` pops, or moves `sp` by an amount the walk does not know.
fn saved_frame(func: &Func, head: usize) -> Option<(i128, Vec<(i128, u8)>)> {
    let mut depth = 0i128;
    let mut slots = Vec::new();
    let mut written = BTreeSet::new();
    for point in &func.instrs[..head] {
        match &point.instr {
            // An epilogue that returns: the code after it is reached by branches from before it,
            // at the depth before it (a candidate; the checker validates the invariant).
            Instr::Pop { pop_pc: true, .. } => {}
            Instr::Pop { .. } => return None,
            Instr::Push { regs } => {
                let mut sorted = regs.clone();
                sorted.sort_unstable();
                let base = depth - 4 * i128::try_from(sorted.len()).ok()?;
                for (k, &reg) in sorted.iter().enumerate() {
                    if (is_preserved(reg) || reg == LR_NUM) && !written.contains(&reg) {
                        slots.push((base + 4 * i128::try_from(k).ok()?, reg));
                    }
                }
                depth = base;
            }
            instr => {
                depth += instr_sp_delta(instr)?;
                written.extend(written_regs(instr));
            }
        }
    }
    Some((depth, slots))
}

/// Registers an instruction may write: destinations, base-register writeback, and the
/// registers a call clobbers.
pub(crate) fn written_regs(instr: &Instr) -> Vec<u8> {
    let writeback = |mode: &AddrMode| match *mode {
        AddrMode::PreIndex { rn, .. } | AddrMode::PostIndex { rn, .. } => Some(rn),
        AddrMode::Offset { .. } | AddrMode::RegOffset { .. } => None,
    };
    match instr {
        Instr::MovImm { rd, .. }
        | Instr::MovReg { rd, .. }
        | Instr::Movw { rd, .. }
        | Instr::Movt { rd, .. }
        | Instr::AddImm { rd, .. }
        | Instr::SubImm { rd, .. }
        | Instr::AddReg { rd, .. }
        | Instr::SubReg { rd, .. }
        | Instr::RsbImm { rd, .. }
        | Instr::Saturate { rd }
        | Instr::PureOp { rd, .. } => vec![*rd],
        Instr::Load { rt, mode, .. } => std::iter::once(*rt).chain(writeback(mode)).collect(),
        Instr::Ldrd { rt, rt2, mode } => [*rt, *rt2].into_iter().chain(writeback(mode)).collect(),
        Instr::Store { mode, .. } | Instr::Strd { mode, .. } => {
            writeback(mode).into_iter().collect()
        }
        Instr::MulLong { lo, hi, .. } => vec![*lo, *hi],
        Instr::Pop { regs, .. } => regs.clone(),
        Instr::Ldm {
            rn,
            regs,
            writeback,
        } => regs
            .iter()
            .copied()
            .chain(writeback.then_some(*rn))
            .collect(),
        Instr::Stm { rn, writeback, .. } => writeback.then_some(*rn).into_iter().collect(),
        Instr::Ldrex { rt, .. } => vec![*rt],
        Instr::Strex { rd, .. } | Instr::Mrs { rd } => vec![*rd],
        Instr::Predicated { instr, .. } => written_regs(instr),
        Instr::Bl { .. } | Instr::Blx { .. } => vec![0, 1, 2, 3, 12, LR_NUM],
        _ => vec![],
    }
}

/// Loop invariants generated for a head reached below the entry `sp` (after a `push` or a frame
/// allocation) must say so: the Thumb checker otherwise expects `sp` and the callee-saved
/// registers at their entry values there, and no edge establishes it. Add `sp` and the `push`
/// slots that keep the entry values of saved registers (and `lr`) to each such invariant. These
/// are candidates like the rest of the invariant; the checker validates them.
pub fn bind_saved_frame(
    func: &Func,
    annotations: BTreeMap<usize, String>,
) -> BTreeMap<usize, String> {
    // Registers holding a stack address (`mov r7, sp`): their value at each point as the entry
    // `sp` plus a constant, from the forward analysis.
    let entry_sp = Var(u32::MAX - 1);
    let mut start = ThumbState::default();
    start.regs.insert(SP_NUM, Lin::var(entry_sp));
    let states = analyze_forward(func, start, &BTreeSet::new());
    annotations
        .into_iter()
        .map(|(line, text)| {
            let patched = (|| {
                let rest = text.strip_prefix("\t#: inv ")?;
                let head = func.instrs.iter().position(|p| p.line == line)?;
                let (depth, slots) = saved_frame(func, head)?;
                if depth == 0 || rest.contains("sp: ") || rest.contains("[sp") {
                    return None;
                }
                let mut extra = vec![format!("sp: int(entry_sp - {})", -depth)];
                // and each register the loop does not name that holds a stack address there
                if let Some(state) = states.get(head).and_then(Option::as_ref) {
                    for (&reg, value) in &state.regs {
                        let name = reg_name(reg);
                        let named = rest.contains(&format!(" {name}: "))
                            || rest.contains(&format!(",{name}: "));
                        if reg == SP_NUM
                            || named
                            || value.terms.len() != 1
                            || value.terms.get(&entry_sp) != Some(&1)
                            || value.konst > 0
                        {
                            continue;
                        }
                        extra.push(format!("{name}: int(entry_sp - {})", -value.konst));
                    }
                }
                for (offset, reg) in slots {
                    extra.push(format!(
                        "[sp + {}, 4]: int(entry_{})",
                        offset - depth,
                        reg_name(reg)
                    ));
                }
                // Before the facts, the measure, or at the end of an invariant with neither.
                let at = rest
                    .find(" where ")
                    .or_else(|| rest.find(" decreases "))
                    .unwrap_or(rest.trim_end_matches('\n').len());
                let (before, after) = rest.split_at(at);
                // `[] ` (no register bindings yet): no comma after the variable list
                let before = before.trim_end();
                let separator = if before.ends_with(']') || before.is_empty() {
                    " "
                } else {
                    ", "
                };
                Some(format!(
                    "\t#: inv {before}{separator}{}{after}",
                    extra.join(", ")
                ))
            })();
            (line, patched.unwrap_or(text))
        })
        .collect()
}

fn instr_sp_delta(instr: &Instr) -> Option<i128> {
    match instr {
        Instr::SubImm {
            rd: SP_NUM,
            rn: SP_NUM,
            imm,
            ..
        } => Some(-i128::from(*imm)),
        Instr::AddImm {
            rd: SP_NUM,
            rn: SP_NUM,
            imm,
            ..
        } => Some(i128::from(*imm)),
        Instr::Push { regs } => Some(-4 * i128::try_from(regs.len()).ok()?),
        Instr::Pop { regs, pop_pc } => {
            let count = regs.len() + usize::from(*pop_pc);
            Some(4 * i128::try_from(count).ok()?)
        }
        Instr::Load { mode, .. }
        | Instr::Store { mode, .. }
        | Instr::Ldrd { mode, .. }
        | Instr::Strd { mode, .. } => Some(addr_sp_delta(mode)),
        Instr::MovImm { rd: SP_NUM, .. }
        | Instr::MovReg { rd: SP_NUM, .. }
        | Instr::Movw { rd: SP_NUM, .. }
        | Instr::Movt { rd: SP_NUM, .. }
        | Instr::AddImm { rd: SP_NUM, .. }
        | Instr::SubImm { rd: SP_NUM, .. }
        | Instr::AddReg { rd: SP_NUM, .. }
        | Instr::SubReg { rd: SP_NUM, .. }
        | Instr::RsbImm { rd: SP_NUM, .. }
        | Instr::PureOp { rd: SP_NUM, .. } => None,
        _ => Some(0),
    }
}

/// Maximum stack allocation depth of one Thumb-2 function (in bytes, 8-byte aligned).
fn local_stack_size(func: &Func) -> i128 {
    let n = func.instrs.len();
    if n == 0 {
        return 0;
    }
    let succs = build_successors(func);
    let mut depths: Vec<Option<i128>> = vec![None; n];
    depths[0] = Some(0);
    let mut queue = VecDeque::from([0usize]);
    let mut max_depth = 0i128;
    while let Some(i) = queue.pop_front() {
        let Some(cur) = depths[i] else { continue };
        let Some(delta) = instr_sp_delta(&func.instrs[i].instr) else {
            continue;
        };
        let next_depth = cur - delta;
        if next_depth > max_depth {
            max_depth = next_depth;
        }
        for &s in &succs[i] {
            if depths[s].is_none() {
                depths[s] = Some(next_depth);
                queue.push_back(s);
            }
        }
    }
    if max_depth <= 0 {
        0
    } else {
        (max_depth + 7) / 8 * 8
    }
}

/// Compute `stack N` clauses for Thumb-2 functions, propagating callee budgets.
pub fn stack(funcs: &[Func], mut budgets: BTreeMap<String, i128>) -> BTreeMap<String, String> {
    let local: BTreeMap<String, i128> = funcs
        .iter()
        .map(|f| (f.name.clone(), local_stack_size(f)))
        .collect();
    loop {
        let ready: Vec<_> = funcs
            .iter()
            .filter(|f| {
                !budgets.contains_key(&f.name)
                    && calls(f).iter().all(|(c, _)| budgets.contains_key(*c))
            })
            .map(|f| {
                let size = local[&f.name];
                let total = calls(f)
                    .into_iter()
                    .filter_map(|(c, tail)| budgets[c].checked_add(if tail { 0 } else { size }))
                    .fold(size, i128::max);
                (f.name.clone(), total)
            })
            .collect();
        if ready.is_empty() {
            // A callee outside the unit without a stack (no contract: the call is rejected
            // anyway) counts as 0, so that its in-unit callers still add up their own frames
            // (a caller checked against a rejected callee's generated contract then has room
            // for it). The checker verifies every stack clause.
            let defined: BTreeSet<&str> = funcs.iter().map(|f| f.name.as_str()).collect();
            let unknown: Vec<String> = funcs
                .iter()
                .filter(|f| !budgets.contains_key(&f.name))
                .flat_map(|f| calls(f).into_iter().map(|(c, _)| c.to_owned()))
                .filter(|c| !defined.contains(c.as_str()) && !budgets.contains_key(c))
                .collect();
            if unknown.is_empty() {
                break;
            }
            budgets.extend(unknown.into_iter().map(|c| (c, 0)));
            continue;
        }
        budgets.extend(ready);
    }
    local
        .into_iter()
        .map(|(name, size)| {
            let total = budgets.get(&name).copied().unwrap_or(size);
            (name, format!("stack {total}"))
        })
        .collect()
}

#[derive(Clone, Default, PartialEq, Eq)]
struct ThumbState {
    regs: BTreeMap<u8, Lin>,
    /// A word loaded from a pointer parameter at a constant offset is named (`field_var`), so that
    /// the accesses through it can be lent as a nested borrow (`nested_requirements`).
    fields: bool,
}

/// Tag of the variables that name a word loaded from a pointer parameter (`field_var`).
const FIELD_TAG: u32 = 0x4000_0000;

/// The variable naming the word at `param + offset` (a pointer field), if `offset` is encodable.
fn field_var(param: Var, offset: i128) -> Option<Var> {
    (param.0 < 0x4000 && (0..0x1_0000).contains(&offset))
        .then_some(Var(FIELD_TAG | (param.0 << 16) | offset as u32))
}

/// The pointer parameter and offset a `field_var` names.
fn field_of(var: Var) -> Option<(Var, i128)> {
    (var.0 & FIELD_TAG != 0).then(|| (Var((var.0 & !FIELD_TAG) >> 16), i128::from(var.0 & 0xffff)))
}

impl ThumbState {
    fn reg(&self, r: u8) -> Option<Lin> {
        self.regs.get(&r).cloned()
    }

    fn set(&mut self, r: u8, value: Option<Lin>) {
        if let Some(val) = value {
            self.regs.insert(r, val);
        } else {
            self.regs.remove(&r);
        }
    }

    fn apply_writeback(&mut self, mode: &AddrMode) {
        if let AddrMode::PreIndex { rn, imm } | AddrMode::PostIndex { rn, imm } = *mode {
            let next = self.reg(rn).and_then(|v| v.add_const(i128::from(imm)));
            self.set(rn, next);
        }
    }

    fn effective_address(&self, mode: &AddrMode) -> Option<Lin> {
        match *mode {
            AddrMode::Offset { rn, imm } | AddrMode::PreIndex { rn, imm } => {
                self.reg(rn)?.add_const(i128::from(imm))
            }
            AddrMode::PostIndex { rn, .. } => self.reg(rn),
            AddrMode::RegOffset { rn, rm, shift } if shift < 32 => {
                let b = self.reg(rn)?;
                let idx = self.reg(rm)?.scale(1i128 << shift)?;
                b.add(&idx)
            }
            AddrMode::RegOffset { .. } => None,
        }
    }

    fn after_call(&mut self) {
        self.regs.retain(|&r, _| is_preserved(r));
    }

    fn step(&mut self, instr: &Instr) {
        match instr {
            Instr::Udf => self.regs.clear(),
            Instr::MovImm { rd, imm, .. } => {
                self.set(*rd, Some(Lin::konst(i128::from(*imm))));
            }
            Instr::Movw { rd, imm } => {
                self.set(*rd, Some(Lin::konst(i128::from(*imm))));
            }
            Instr::MovReg { rd, rm, .. } => {
                let v = self.reg(*rm);
                self.set(*rd, v);
            }
            Instr::Movt { rd, .. } => {
                self.set(*rd, None);
            }
            Instr::AddImm { rd, rn, imm, .. } => {
                let out = self.reg(*rn).and_then(|v| v.add_const(i128::from(*imm)));
                self.set(*rd, out);
            }
            Instr::SubImm { rd, rn, imm, .. } => {
                let out = self.reg(*rn).and_then(|v| v.add_const(-i128::from(*imm)));
                self.set(*rd, out);
            }
            Instr::AddReg {
                rd, rn, rm, shift, ..
            } => {
                let rhs = match shift {
                    None => self.reg(*rm),
                    Some((ShiftKind::Lsl, sh)) if *sh < 32 => {
                        self.reg(*rm).and_then(|v| v.scale(1i128 << *sh))
                    }
                    _ => None,
                };
                let out = self.reg(*rn).zip(rhs).and_then(|(a, b)| a.add(&b));
                self.set(*rd, out);
            }
            Instr::SubReg {
                rd, rn, rm, shift, ..
            } => {
                let rhs = match shift {
                    None => self.reg(*rm),
                    Some((ShiftKind::Lsl, sh)) if *sh < 32 => {
                        self.reg(*rm).and_then(|v| v.scale(1i128 << *sh))
                    }
                    _ => None,
                };
                let out = self.reg(*rn).zip(rhs).and_then(|(a, b)| a.sub(&b));
                self.set(*rd, out);
            }
            Instr::RsbImm { rd, rn, imm, .. } => {
                let out = self
                    .reg(*rn)
                    .and_then(|v| Lin::konst(i128::from(*imm)).sub(&v));
                self.set(*rd, out);
            }
            Instr::Saturate { rd } => self.set(*rd, None),
            Instr::PureOp { rd, shift_imm, .. } => {
                let out = match *shift_imm {
                    Some((ShiftKind::Lsl, rn, sh)) => {
                        self.reg(rn).and_then(|v| v.scale(1i128 << sh))
                    }
                    _ => None,
                };
                self.set(*rd, out);
            }
            Instr::Load {
                rt, mode, width, ..
            } => {
                let field = (self.fields && *width == 4)
                    .then(|| self.effective_address(mode))
                    .flatten()
                    .and_then(|ea| {
                        let (&var, &coeff) = ea.terms.first_key_value()?;
                        (ea.terms.len() == 1 && coeff == 1 && field_of(var).is_none())
                            .then_some(())?;
                        field_var(var, ea.konst)
                    });
                self.apply_writeback(mode);
                self.set(*rt, field.map(Lin::var));
            }
            Instr::Store { mode, .. } | Instr::Strd { mode, .. } => {
                self.apply_writeback(mode);
            }
            Instr::Ldrd { rt, rt2, mode } => {
                self.apply_writeback(mode);
                self.set(*rt, None);
                self.set(*rt2, None);
            }
            Instr::Push { regs } => {
                let delta = -4 * i128::from(regs.len() as u64);
                let next = self.reg(SP_NUM).and_then(|v| v.add_const(delta));
                self.set(SP_NUM, next);
            }
            Instr::Pop { regs, pop_pc } => {
                let count = regs.len() + usize::from(*pop_pc);
                let delta = 4 * i128::from(count as u64);
                let next = self.reg(SP_NUM).and_then(|v| v.add_const(delta));
                self.set(SP_NUM, next);
                for &r in regs {
                    self.set(r, None);
                }
            }
            Instr::Bl { .. } | Instr::Blx { .. } => self.after_call(),
            Instr::CmpImm { .. }
            | Instr::CmpReg { .. }
            | Instr::CmnImm { .. }
            | Instr::CmnReg { .. }
            | Instr::CmpShifted { .. }
            | Instr::TestFlags
            | Instr::Nop
            | Instr::Barrier
            | Instr::B { .. }
            | Instr::BCond { .. }
            | Instr::Cbz { .. }
            | Instr::Bx { .. }
            | Instr::It { .. } => {}
            Instr::MulLong { lo, hi, .. } => {
                self.set(*lo, None);
                self.set(*hi, None);
            }
            Instr::Predicated { instr, .. } => {
                for reg in written_regs(instr) {
                    self.set(reg, None);
                }
            }
            Instr::Ldm {
                rn,
                regs,
                writeback,
            } => {
                if *writeback {
                    let delta = 4 * i128::from(regs.len() as u64);
                    let next = self.reg(*rn).and_then(|v| v.add_const(delta));
                    self.set(*rn, next);
                }
                for &r in regs {
                    self.set(r, None);
                }
            }
            Instr::Stm {
                rn,
                regs,
                writeback: true,
            } => {
                let delta = 4 * i128::from(regs.len() as u64);
                let next = self.reg(*rn).and_then(|v| v.add_const(delta));
                self.set(*rn, next);
            }
            Instr::Stm { .. } | Instr::Clrex | Instr::Msr { .. } | Instr::Cps => {}
            Instr::Mrs { rd } => self.set(*rd, None),
            Instr::Ldrex { rt, .. } => self.set(*rt, None),
            Instr::Strex { rd, .. } => self.set(*rd, None),
        }
    }

    fn join(&self, other: &Self) -> Self {
        let regs = self
            .regs
            .iter()
            .filter(|&(&r, v)| other.regs.get(&r) == Some(v))
            .map(|(&r, v)| (r, v.clone()))
            .collect();
        Self {
            regs,
            fields: self.fields,
        }
    }
}

fn mem_access(instr: &Instr) -> Option<(&AddrMode, i128, i128, bool)> {
    // Lean's Armv7EM lowering (`Lowering.Memory`) checks natural alignment (`size.bytes`) on
    // single loads/stores and 4-byte alignment on `ldrd`/`strd`.
    match instr {
        Instr::Load {
            width, align, mode, ..
        } => Some((
            mode,
            i128::from(*width),
            i128::from(*align).max(i128::from(*width)),
            false,
        )),
        Instr::Store {
            width, align, mode, ..
        } => Some((
            mode,
            i128::from(*width),
            i128::from(*align).max(i128::from(*width)),
            true,
        )),
        Instr::Ldrd { mode, .. } => Some((mode, 8, 4, false)),
        Instr::Strd { mode, .. } => Some((mode, 8, 4, true)),
        _ => None,
    }
}

fn analyze_forward(
    func: &Func,
    start: ThumbState,
    pruned: &BTreeSet<(usize, usize)>,
) -> Vec<Option<ThumbState>> {
    let n = func.instrs.len();
    if n == 0 {
        return vec![];
    }
    let succs = build_successors(func);
    let mut states: Vec<Option<ThumbState>> = vec![None; n];
    states[0] = Some(start);
    let mut queue = VecDeque::from([0usize]);
    let mut queued = vec![false; n];
    queued[0] = true;
    while let Some(i) = queue.pop_front() {
        queued[i] = false;
        let Some(mut post) = states[i].clone() else {
            continue;
        };
        post.step(&func.instrs[i].instr);
        for &s in &succs[i] {
            if pruned.contains(&(i, s)) {
                continue;
            }
            let changed = match &mut states[s] {
                None => {
                    states[s] = Some(post.clone());
                    true
                }
                Some(existing) => {
                    let joined = existing.join(&post);
                    if joined != *existing {
                        *existing = joined;
                        true
                    } else {
                        false
                    }
                }
            };
            if changed && !queued[s] {
                queue.push_back(s);
                queued[s] = true;
            }
        }
    }
    states
}

/// The length of an assumed callee's byte borrow: a constant, or `scale` times the value of an
/// argument register at the call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CalleeLen {
    Const(i128),
    Reg(u8, i128),
}

/// A byte borrow of an assumed callee's contract at the pointer in argument register `reg`, or,
/// with `field`, at the pointer stored in the word `field` bytes past it (`p ↦ {20: i32(q)}, q ↦
/// bytes[16]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CalleeBorrow {
    pub reg: u8,
    /// The borrow starts `shift` bytes past the pointer (a piece of a split borrow).
    pub shift: i128,
    pub field: Option<i128>,
    pub len: CalleeLen,
    pub align: i128,
    pub writable: bool,
}

/// The byte borrows of a Thumb contract text (`#: extern fn f [d, n] in r0: int(d), r2: int(n)
/// borrow d |-> bytes[n] rw where 4 | d`) whose base and length are parameters bound to argument
/// registers (or constants): what a caller must lend at the call.
pub fn callee_borrows(text: &str) -> Vec<CalleeBorrow> {
    // Input registers are bound before ` out `; borrows may follow it (a generated contract
    // appends the nested borrows of stored pointers at the end).
    let text = text.replace('↦', "|->");
    let head = text.split(" out ").next().unwrap_or_default().to_owned();
    let mut regs = BTreeMap::new();
    for reg in 0..4u8 {
        let key = format!("r{reg}: int(");
        if let Some(at) = head.find(&key) {
            let rest = &text[at + key.len()..];
            if let Some(close) = rest.find(')') {
                regs.insert(rest[..close].trim().to_owned(), reg);
            }
        }
    }
    let align = |name: &str| {
        [8, 4, 2]
            .into_iter()
            .find(|k| {
                text.contains(&format!("{k} | {name},"))
                    || text.ends_with(&format!("{k} | {name}"))
                    || text.contains(&format!("{k} | {name} "))
            })
            .unwrap_or(1)
    };
    // names bound by an `i32` field of a borrow at an argument register: (register, offset)
    let mut fields = BTreeMap::new();
    let mut rest = text.as_str();
    while let Some(at) = rest.find(" |-> bytes[") {
        // `NAME` or `NAME + K` (a piece of a split borrow)
        let words: Vec<&str> = rest[..at].rsplit([' ', ',']).take(3).collect();
        let (base, shift) = match words.as_slice() {
            [k, "+", name, ..] if k.parse::<i128>().is_ok() => {
                ((*name).to_owned(), k.parse::<i128>().unwrap_or(0))
            }
            [name, ..] => ((*name).to_owned(), 0),
            [] => (String::new(), 0),
        };
        let after = &rest[at + " |-> bytes[".len()..];
        rest = after;
        let Some(&reg) = regs.get(&base) else {
            continue;
        };
        let Some(close) = after.find(']') else { break };
        let tail = after[close + 1..].trim_start();
        let tail = tail
            .strip_prefix("rw")
            .or_else(|| tail.strip_prefix("ro"))
            .unwrap_or(tail);
        let Some(body) = tail.trim_start().strip_prefix('{') else {
            continue;
        };
        let Some(end) = body.find('}') else { continue };
        for entry in body[..end].split(',') {
            if let Some((offset, value)) = entry.split_once(':')
                && let Ok(offset) = offset.trim().parse::<i128>()
                && let Some(name) = value
                    .trim()
                    .strip_prefix("i32(")
                    .and_then(|v| v.strip_suffix(')'))
            {
                fields.insert(name.trim().to_owned(), (reg, shift + offset));
            }
        }
    }
    let mut out = Vec::new();
    let mut rest = text.as_str();
    while let Some(at) = rest.find(" |-> bytes[") {
        let words: Vec<&str> = rest[..at].rsplit([' ', ',']).take(3).collect();
        let (base, shift) = match words.as_slice() {
            [k, "+", name, ..] if k.parse::<i128>().is_ok() => {
                ((*name).to_owned(), k.parse::<i128>().unwrap_or(0))
            }
            [name, ..] => ((*name).to_owned(), 0),
            [] => (String::new(), 0),
        };
        let after = &rest[at + " |-> bytes[".len()..];
        let Some(close) = after.find(']') else { break };
        let length = after[..close].trim();
        let writable = after[close + 1..].trim_start().starts_with("rw");
        rest = &after[close + 1..];
        let (reg, field) = match (regs.get(&base), fields.get(&base)) {
            (Some(&reg), _) => (reg, None),
            (None, Some(&(reg, offset))) if shift == 0 => (reg, Some(offset)),
            _ => continue,
        };
        let len = if let Ok(n) = length.parse::<i128>() {
            CalleeLen::Const(n)
        } else {
            let (scale, name) = match length.split_once('*') {
                Some((k, name)) => match k.trim().parse::<i128>() {
                    Ok(k) => (k, name.trim()),
                    Err(_) => continue,
                },
                None => (1, length),
            };
            match regs.get(name) {
                Some(&r) => CalleeLen::Reg(r, scale),
                None => continue,
            }
        };
        out.push(CalleeBorrow {
            reg,
            shift: if field.is_some() { 0 } else { shift },
            field,
            len,
            align: align(&base),
            writable,
        });
    }
    out
}

/// Infer fixed-offset raw-pointer regions from Thumb-2 loads/stores, from the regions of the
/// in-unit callees, and from the byte borrows of assumed callees (`callee_borrows`) at the
/// pointer a parameter passes on.
pub fn requirements(
    funcs: &[Func],
    pointers: &BTreeMap<String, BTreeMap<Reg, Var>>,
    pruned_edges: &BTreeMap<String, BTreeSet<(usize, usize)>>,
    callee_borrows: &BTreeMap<String, Vec<CalleeBorrow>>,
) -> Requirements {
    let empty_pruned = BTreeSet::new();
    let mut pending: BTreeMap<_, _> = funcs
        .iter()
        .filter(|f| pointers.get(&f.name).is_some_and(|p| !p.is_empty()))
        .map(|f| (f.name.clone(), f))
        .collect();
    let mut all = Requirements::new();
    loop {
        let ready: Vec<_> = pending
            .values()
            .copied()
            .filter(|f| calls(f).iter().all(|(c, _)| !pending.contains_key(*c)))
            .collect();
        if ready.is_empty() {
            break;
        }
        for f in ready {
            let vars = &pointers[&f.name];
            let mut start = ThumbState::default();
            for (&reg, &var) in vars {
                start.regs.insert(reg.0, Lin::var(var));
            }
            let pruned = pruned_edges.get(&f.name).unwrap_or(&empty_pruned);
            let states = analyze_forward(f, start, pruned);
            let mut regions = Regions::new();
            let mut record = |addr: Lin, bytes: i128, align: i128, write: bool| {
                let Some((&var, &1)) = addr.terms.first_key_value() else {
                    return;
                };
                if addr.terms.len() != 1 || addr.konst < 0 {
                    return;
                }
                let Some((&reg, _)) = vars.iter().find(|&(_, &v)| v == var) else {
                    return;
                };
                if align > 1 && addr.konst % align != 0 {
                    return;
                }
                let Some(end) = addr
                    .konst
                    .checked_add(bytes)
                    .filter(|&e| e <= i128::from(i32::MAX))
                else {
                    return;
                };
                let entry = regions.entry(reg).or_insert(Region {
                    bytes: 0,
                    alignment: 1,
                    writable: false,
                });
                entry.bytes = entry.bytes.max(end);
                entry.alignment = entry.alignment.max(align);
                entry.writable |= write;
            };
            for (point, state) in f.instrs.iter().zip(states.iter()) {
                let Some(state) = state else { continue };
                if let Some((mode, bytes, align, write)) = mem_access(&point.instr)
                    && let Some(ea) = state.effective_address(mode)
                {
                    record(ea, bytes, align, write);
                }
                let callee = match &point.instr {
                    Instr::Bl { target } => Some(target.as_str()),
                    Instr::B { target } if !f.labels.contains_key(target) => Some(target.as_str()),
                    _ => None,
                };
                if let Some(callee) = callee
                    && let Some(callee_regions) = all.get(callee)
                {
                    for (&reg, region) in callee_regions {
                        if let Some(ea) = state.regs.get(&reg.0).cloned() {
                            record(ea, region.bytes, region.alignment, region.writable);
                        }
                    }
                } else if let Some(callee) = callee
                    && let Some(borrows) = callee_borrows.get(callee)
                {
                    for borrow in borrows.iter().filter(|b| b.field.is_none()) {
                        let bytes = match borrow.len {
                            CalleeLen::Const(n) => Some(n),
                            CalleeLen::Reg(r, scale) => state
                                .regs
                                .get(&r)
                                .and_then(Lin::as_const)
                                .and_then(|n| n.checked_mul(scale)),
                        };
                        if let Some(bytes) = bytes.filter(|&n| n > 0)
                            && let Some(ea) = state
                                .regs
                                .get(&borrow.reg)
                                .and_then(|v| v.add_const(borrow.shift))
                        {
                            record(ea, bytes, borrow.align, borrow.writable);
                        }
                    }
                }
            }
            all.insert(f.name.clone(), regions);
            pending.remove(&f.name);
        }
    }
    all
}

/// Nested byte regions of a function, by (pointer parameter register, field offset): the region
/// at the pointer stored in the word `offset` bytes past that parameter.
pub type Nested = BTreeMap<(Reg, i128), Region>;

/// The regions a function reaches through a pointer stored in a field of a pointer parameter
/// (one level): its own accesses through the loaded word, those of in-unit callees it passes the
/// loaded word to (`plain`, their regions) or the parameter to (their nested regions), and the
/// borrows of assumed callees (`callee_borrows`) at either.
pub fn nested_requirements(
    funcs: &[Func],
    pointers: &BTreeMap<String, BTreeMap<Reg, Var>>,
    pruned_edges: &BTreeMap<String, BTreeSet<(usize, usize)>>,
    plain: &Requirements,
    callee_borrows: &BTreeMap<String, Vec<CalleeBorrow>>,
) -> BTreeMap<String, Nested> {
    let empty_pruned = BTreeSet::new();
    let mut pending: BTreeMap<_, _> = funcs
        .iter()
        .filter(|f| pointers.get(&f.name).is_some_and(|p| !p.is_empty()))
        .map(|f| (f.name.clone(), f))
        .collect();
    let mut all: BTreeMap<String, Nested> = BTreeMap::new();
    loop {
        let ready: Vec<_> = pending
            .values()
            .copied()
            .filter(|f| calls(f).iter().all(|(c, _)| !pending.contains_key(*c)))
            .collect();
        if ready.is_empty() {
            break;
        }
        for f in ready {
            let vars = &pointers[&f.name];
            let reg_of = |var: Var| vars.iter().find(|&(_, &v)| v == var).map(|(&r, _)| r);
            let mut start = ThumbState {
                fields: true,
                ..ThumbState::default()
            };
            for (&reg, &var) in vars {
                start.regs.insert(reg.0, Lin::var(var));
            }
            let pruned = pruned_edges.get(&f.name).unwrap_or(&empty_pruned);
            let states = analyze_forward(f, start, pruned);
            let mut nested = Nested::new();
            let mut insert = |key: (Reg, i128), end: i128, align: i128, write: bool| {
                if end <= 0 || end > i128::from(i32::MAX) || key.1 < 0 || key.1 % 4 != 0 {
                    return;
                }
                let entry = nested.entry(key).or_insert(Region {
                    bytes: 0,
                    alignment: 1,
                    writable: false,
                });
                entry.bytes = entry.bytes.max(end);
                entry.alignment = entry.alignment.max(align);
                entry.writable |= write;
            };
            // An access at `addr` (`bytes` long) through a loaded field pointer: the key and end.
            let through = |addr: &Lin, bytes: i128, align: i128| {
                let (&var, &coeff) = addr.terms.first_key_value()?;
                if addr.terms.len() != 1
                    || coeff != 1
                    || addr.konst < 0
                    || (align > 1 && addr.konst % align != 0)
                {
                    return None;
                }
                let (param, offset) = field_of(var)?;
                Some(((reg_of(param)?, offset), addr.konst + bytes))
            };
            // A parameter (plus a constant) passed on: its register and the constant.
            let param_at = |value: &Lin| {
                let (&var, &coeff) = value.terms.first_key_value()?;
                if value.terms.len() != 1 || coeff != 1 || field_of(var).is_some() {
                    return None;
                }
                Some((reg_of(var)?, value.konst))
            };
            for (point, state) in f.instrs.iter().zip(states.iter()) {
                let Some(state) = state else { continue };
                if let Some((mode, bytes, align, write)) = mem_access(&point.instr)
                    && let Some(ea) = state.effective_address(mode)
                    && let Some((key, end)) = through(&ea, bytes, align)
                {
                    insert(key, end, align, write);
                }
                let callee = match &point.instr {
                    Instr::Bl { target } => Some(target.as_str()),
                    Instr::B { target } if !f.labels.contains_key(target) => Some(target.as_str()),
                    _ => None,
                };
                let Some(callee) = callee else { continue };
                if let Some(regions) = plain.get(callee) {
                    for (&reg, region) in regions {
                        if let Some(value) = state.regs.get(&reg.0)
                            && let Some((key, end)) = through(value, region.bytes, region.alignment)
                        {
                            insert(key, end, region.alignment, region.writable);
                        }
                    }
                }
                if let Some(inner) = all.get(callee) {
                    for (&(reg, offset), region) in inner {
                        if let Some((at, shift)) = state.regs.get(&reg.0).and_then(param_at) {
                            insert(
                                (at, shift + offset),
                                region.bytes,
                                region.alignment,
                                region.writable,
                            );
                        }
                    }
                }
                for borrow in callee_borrows.get(callee).into_iter().flatten() {
                    let bytes = match borrow.len {
                        CalleeLen::Const(n) => Some(n),
                        CalleeLen::Reg(r, scale) => state
                            .regs
                            .get(&r)
                            .and_then(Lin::as_const)
                            .and_then(|n| n.checked_mul(scale)),
                    };
                    let (Some(bytes), Some(value)) = (bytes, state.regs.get(&borrow.reg)) else {
                        continue;
                    };
                    match borrow.field {
                        None => {
                            if let Some((key, end)) = value
                                .add_const(borrow.shift)
                                .and_then(|value| through(&value, bytes, borrow.align))
                            {
                                insert(key, end, borrow.align, borrow.writable);
                            }
                        }
                        Some(offset) => {
                            if let Some((at, shift)) = param_at(value) {
                                insert((at, shift + offset), bytes, borrow.align, borrow.writable);
                            }
                        }
                    }
                }
            }
            all.insert(f.name.clone(), nested);
            pending.remove(&f.name);
        }
    }
    all.retain(|_, nested| !nested.is_empty());
    all
}

/// Lift Thumb-2 affine memory accesses relative to pointer + unsigned integer arguments.
pub fn symbolic_requirements(
    funcs: &[Func],
    layouts: &BTreeMap<String, Layout>,
) -> BTreeMap<String, Summary> {
    let mut summaries = BTreeMap::new();
    let mut pending: BTreeMap<_, _> = funcs
        .iter()
        .filter(|f| layouts[&f.name].is_unsafe && layouts[&f.name].has_raw_pointer())
        .map(|f| (f.name.as_str(), f))
        .collect();
    loop {
        let ready: Vec<_> = pending
            .values()
            .copied()
            .filter(|f| calls(f).iter().all(|(c, _)| !pending.contains_key(*c)))
            .collect();
        if ready.is_empty() {
            return summaries;
        }
        for f in ready {
            let layout = &layouts[&f.name];
            let mut start = ThumbState::default();
            let mut bases = BTreeMap::new();
            let mut scalars = BTreeMap::new();
            for (index, arg, reg) in layout.registers_for(Target::Thumb) {
                let id = Var(u32::from(reg));
                if *arg == Arg::Ptr {
                    start.regs.insert(reg, Lin::var(id));
                    bases.insert(id, index);
                } else if arg.is_nonnegative_int_for(Target::Thumb) {
                    start.regs.insert(reg, Lin::var(id));
                    scalars.insert(id, Input::Value(index));
                } else if let Arg::Slice { .. } = arg {
                    let len_id = Var(u32::from(reg + 1));
                    start.regs.insert(reg + 1, Lin::var(len_id));
                    scalars.insert(len_id, Input::Length(index));
                }
            }
            let mut accesses = BTreeSet::new();
            if !bases.is_empty() {
                for (point, state) in
                    f.instrs
                        .iter()
                        .zip(analyze_forward(f, start, &BTreeSet::new()))
                {
                    let Some(state) = state else { continue };
                    let Some((mode, width, align, write)) = mem_access(&point.instr) else {
                        continue;
                    };
                    let Some(ea) = state.effective_address(mode) else {
                        continue;
                    };
                    if ea.konst < 0 {
                        continue;
                    }
                    let mut root = None;
                    let mut offset = Expr::constant(ea.konst);
                    let mut ok = true;
                    for (&id, &coef) in &ea.terms {
                        if let Some(&index) = bases.get(&id) {
                            if coef != 1 || root.replace(index).is_some() {
                                ok = false;
                                break;
                            }
                        } else if let Some(&input) = scalars.get(&id) {
                            if coef <= 0 {
                                ok = false;
                                break;
                            }
                            let Some(next) = offset.add(&Expr::input(input), coef) else {
                                ok = false;
                                break;
                            };
                            offset = next;
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok
                        && let Some(argument) = root
                        && let Ok(alignment) = u64::try_from(align)
                    {
                        accesses.insert(Access {
                            argument,
                            offset,
                            bytes: Expr::constant(width),
                            alignment,
                            write,
                        });
                    }
                }
            }
            summaries.insert(
                f.name.clone(),
                Summary {
                    accesses,
                    ..Summary::default()
                },
            );
            pending.remove(f.name.as_str());
        }
    }
}

/// Discover Rust global-allocator symbols and Thumb-2 forwarding shims.
pub fn discover_allocators<'a>(
    funcs: &[Func],
    shims: &[Func],
    linked: impl Iterator<Item = &'a String>,
    stack: u64,
) -> heap::Specs {
    let references: BTreeSet<_> = funcs.iter().flat_map(calls).map(|(c, _)| c).collect();
    let mut specs = heap::Specs::new();
    for name in linked {
        if references.contains(name.as_str())
            && let Some(op) = heap::operation(name)
        {
            specs.insert(
                name.clone(),
                json!({"operation": op, "stack": if op.contains("no_alloc_shim") { 0 } else { stack }}),
            );
        }
    }
    let mut ambiguous = BTreeSet::new();
    for shim in shims {
        let Some(op) = heap::operation(&shim.name) else {
            continue;
        };
        let count: u8 = match op {
            "rust_alloc" | "rust_alloc_zeroed" => 2,
            "rust_dealloc" => 3,
            "rust_realloc" => 4,
            _ => continue,
        };
        let Some((last, moves)) = shim.instrs.split_last() else {
            continue;
        };
        let Instr::B { target: callee } = &last.instr else {
            continue;
        };
        if shim.labels.contains_key(callee)
            || !references.contains(callee.as_str())
            || funcs.iter().any(|f| f.name == *callee)
        {
            continue;
        }
        let mut values: BTreeMap<u8, u8> = (0..count).map(|i| (i, i)).collect();
        let mut changed = vec![];
        let mut valid = true;
        for p in moves {
            let mv = match p.instr {
                Instr::MovReg { rd, rm, .. } => Some((rd, rm)),
                Instr::AddImm { rd, rn, imm: 0, .. } => Some((rd, rn)),
                _ => None,
            };
            if let Some((rd, rs)) = mv
                && rd < 4
                && let Some(&value) = values.get(&rs)
            {
                values.insert(rd, value);
                changed.push(rd);
            } else {
                valid = false;
                break;
            }
        }
        if !valid {
            continue;
        }
        let mut regs = BTreeMap::new();
        for reg in changed.into_iter().rev().chain(values.keys().copied()) {
            regs.entry(reg_name(values[&reg])).or_insert(reg_name(reg));
        }
        if regs.len() != usize::from(count) {
            continue;
        }
        let spec = json!({"operation": op, "stack": stack, "registers": regs, "forwarding_shim": shim.name});
        if let Some(previous) = specs.get(callee.as_str())
            && (previous["operation"] != spec["operation"]
                || previous["registers"] != spec["registers"])
        {
            ambiguous.insert(callee.as_str());
        }
        specs.insert(callee.clone(), spec);
    }
    specs.retain(|name, _| !ambiguous.contains(name.as_str()));
    specs
}

/// Match LLVM IR affine expressions to live Thumb-2 registers at each instruction.
pub fn affine_locations(
    func: &Func,
    entry_state: &EntryState,
    values: &BTreeMap<String, Expr>,
) -> Vec<serde_json::Value> {
    let mut by_expression = BTreeMap::<Lin, Vec<&str>>::new();
    for (name, expr) in values {
        let lowered =
            expr.terms
                .iter()
                .try_fold(Lin::konst(expr.constant), |sum, (&input, &coef)| {
                    let Input::Value(index) = input else {
                        return None;
                    };
                    let reg = Reg(u8::try_from(index).ok()?);
                    sum.add(&entry_state.reg(reg)?.scale(coef)?)
                });
        if let Some(lowered) = lowered {
            by_expression.entry(lowered).or_default().push(name);
        }
    }
    let mut start = ThumbState::default();
    for (&reg, val) in &entry_state.regs {
        if reg.0 < SP_NUM {
            start.regs.insert(reg.0, val.clone());
        }
    }
    let mut result = Vec::new();
    for (index, state) in analyze_forward(func, start, &BTreeSet::new())
        .into_iter()
        .enumerate()
    {
        let Some(state) = state else { continue };
        for (&reg, expr) in &state.regs {
            if let Some(vals) = by_expression.get(expr) {
                result
                    .push(json!({"instruction": index, "register": reg_name(reg), "values": vals}));
            }
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        abi::{FieldKind, Permission},
        machine::MachineFunc,
    };

    #[test]
    fn nested_borrows_of_an_assumed_callee_contract() {
        // a nested borrow at the pointer stored in a field, also of a split borrow
        let text = "extern fn g [a, b, c] in r0: int(a) borrow a |-> bytes[20] rw, a + 20 |-> \
                    bytes[4] ro {0: i32(b)}, a + 24 |-> bytes[4] ro {0: i32(c)}, b |-> bytes[16] \
                    ro, c |-> bytes[8] rw where 4 | a, 4 | b out r0: int stack 0";
        let borrows = callee_borrows(text);
        let at = |field| borrows.iter().find(|b| b.field == Some(field)).copied();
        assert_eq!(
            at(20),
            Some(CalleeBorrow {
                reg: 0,
                shift: 0,
                field: Some(20),
                len: CalleeLen::Const(16),
                align: 4,
                writable: false,
            })
        );
        assert_eq!(
            at(24).map(|b| (b.len, b.writable)),
            Some((CalleeLen::Const(8), true))
        );
        // the pieces of the split borrow at the argument itself
        assert!(borrows.iter().any(|b| b.field.is_none() && b.shift == 20));
        // a generated contract puts the nested borrow after the output (`mbedtls_mpi_lset`)
        let generated = "#: extern fn mbedtls_mpi_lset [p0, x1, p0_f0] in r0: int(p0), r1: int(x1) \
                         borrow p0 |-> bytes[4] ro {0: i32(p0_f0)}, p0 + 4 |-> bytes[4] rw where \
                         4 | p0 out r0: int borrow 0x20000078 |-> bytes[4] ro borrow p0_f0 |-> \
                         bytes[4] rw requires p0_f0 < 2147483648, 4 | p0_f0 stack 0";
        let borrows = callee_borrows(generated);
        assert_eq!(
            borrows
                .iter()
                .find(|b| b.field == Some(0))
                .map(|b| (b.reg, b.len, b.align, b.writable)),
            Some((0, CalleeLen::Const(4), 4, true))
        );
        // the static after `out` is not an argument's
        assert_eq!(borrows.len(), 3);
    }

    #[test]
    fn borrows_of_an_assumed_callee_contract() {
        let memcpy = "#: extern fn memcpy [d, s, n] in r0: int(d), r1: int(s), r2: int(n) \
                      borrow d |-> bytes[n] rw, s |-> bytes[n] ro where d + n <= 4294967296, \
                      0 <= n out r0: int(d) stack 64";
        assert_eq!(
            callee_borrows(memcpy),
            vec![
                CalleeBorrow {
                    reg: 0,
                    shift: 0,
                    field: None,
                    len: CalleeLen::Reg(2, 1),
                    align: 1,
                    writable: true
                },
                CalleeBorrow {
                    reg: 1,
                    shift: 0,
                    field: None,
                    len: CalleeLen::Reg(2, 1),
                    align: 1,
                    writable: false
                },
            ]
        );
        // a static's borrow and the result are not the caller's to lend at a parameter
        let open = "#: partial extern fn flash_area_open [x0, p1] in r0: int(x0), r1: int(p1) \
                    borrow p1 |-> bytes[4] rw where 0 <= x0 < 256, 4 | p1 out r0: int borrow \
                    0x800e170 |-> bytes[16] ro stack 0";
        assert_eq!(
            callee_borrows(open),
            vec![CalleeBorrow {
                reg: 1,
                shift: 0,
                field: None,
                len: CalleeLen::Const(4),
                align: 4,
                writable: true
            }]
        );
        let words = "#: extern fn z [p0, x1] in r0: int(p0), r1: int(x1) borrow p0 |-> bytes[4*x1] rw \
                     where 4 | p0 stack 0";
        assert_eq!(callee_borrows(words)[0].len, CalleeLen::Reg(1, 4));
    }

    #[test]
    fn thumb_stack_and_raw_pointer_requirements() {
        let asm = "\
.syntax unified
.thumb
.text
.globl get2
.thumb_func
.type get2,%function
get2:
    ldr r0, [r0, #4]
    bx lr
.size get2, .-get2
.globl call_get2
.thumb_func
.type call_get2,%function
call_get2:
    push {r7, lr}
    bl get2
    adds r0, #1
    pop {r7, pc}
.size call_get2, .-call_get2
";
        let prog = nocompiler_typed::thumb::parse::parse(asm).unwrap();
        let stacks = stack(&prog.funcs, BTreeMap::new());
        assert_eq!(stacks["get2"], "stack 0");
        assert_eq!(stacks["call_get2"], "stack 8");

        let raw = BTreeMap::from([
            ("get2".to_owned(), BTreeMap::from([(Reg(0), Var(0))])),
            ("call_get2".to_owned(), BTreeMap::from([(Reg(0), Var(0))])),
        ]);
        let reqs = requirements(&prog.funcs, &raw, &BTreeMap::new(), &BTreeMap::new());
        assert_eq!(reqs["get2"][&Reg(0)].bytes, 8);
        assert_eq!(reqs["get2"][&Reg(0)].alignment, 4);
        assert!(!reqs["get2"][&Reg(0)].writable);
        assert_eq!(reqs["call_get2"][&Reg(0)].bytes, 8);
    }

    #[test]
    fn nested_regions_through_a_stored_pointer() {
        // dev reads 8 bytes through the pointer at offset 20; call_dev passes its parameter on,
        // and pass_dev passes the stored pointer to an in-unit callee that reads 4 bytes there
        let asm = "\
.syntax unified
.thumb
.text
.globl dev
.thumb_func
.type dev,%function
dev:
    ldr r1, [r0, #20]
    ldr r0, [r1, #4]
    bx lr
.size dev, .-dev
.globl call_dev
.thumb_func
.type call_dev,%function
call_dev:
    push {r7, lr}
    bl dev
    pop {r7, pc}
.size call_dev, .-call_dev
.globl get
.thumb_func
.type get,%function
get:
    ldr r0, [r0]
    bx lr
.size get, .-get
.globl pass_dev
.thumb_func
.type pass_dev,%function
pass_dev:
    push {r7, lr}
    ldr r0, [r0, #8]
    bl get
    pop {r7, pc}
.size pass_dev, .-pass_dev
";
        let prog = nocompiler_typed::thumb::parse::parse(asm).unwrap();
        let one = BTreeMap::from([(Reg(0), Var(0))]);
        let raw: BTreeMap<_, _> = ["dev", "call_dev", "get", "pass_dev"]
            .into_iter()
            .map(|f| (f.to_owned(), one.clone()))
            .collect();
        let plain = requirements(&prog.funcs, &raw, &BTreeMap::new(), &BTreeMap::new());
        let nested = nested_requirements(
            &prog.funcs,
            &raw,
            &BTreeMap::new(),
            &plain,
            &BTreeMap::new(),
        );
        let at = |f: &str, offset| nested[f][&(Reg(0), offset)];
        assert_eq!((at("dev", 20).bytes, at("dev", 20).alignment), (8, 4));
        assert_eq!(at("call_dev", 20).bytes, 8);
        assert_eq!(at("pass_dev", 8).bytes, 4);
        assert!(!nested.contains_key("get"));
    }

    #[test]
    fn stack_adds_in_unit_callees_past_a_callee_without_contract() {
        // grow calls calloc, which has no stack here (no contract): grow and its caller still
        // count their own frames, so the caller has room for grow's generated contract
        let asm = "\
.syntax unified
.thumb
.text
.globl set_bit
.thumb_func
.type set_bit,%function
set_bit:
    push {r4, r5, r6, r7, lr}
    sub sp, #4
    bl grow
    add sp, #4
    pop {r4, r5, r6, r7, pc}
.size set_bit, .-set_bit
.globl grow
.thumb_func
.type grow,%function
grow:
    push {r4, r5, r7, lr}
    bl calloc
    pop {r4, r5, r7, pc}
.size grow, .-grow
";
        let parsed = nocompiler_typed::thumb::parse::parse(asm).unwrap();
        let stacks = stack(&parsed.funcs, BTreeMap::new());
        assert_eq!(stacks["grow"], "stack 16");
        assert_eq!(stacks["set_bit"], "stack 40");
    }

    #[test]
    fn loop_head_binds_a_register_holding_a_stack_address() {
        // `mov r7, sp` before the loop: r7 points to a local the loop passes to a callee
        let asm = "\
.syntax unified
.thumb
.text
.globl poll
.thumb_func
.type poll,%function
poll:
    push {r7, lr}
    sub sp, #8
    mov r7, sp
.LBB0_1:
    #: inv [m] r1: int(m) where 1 <= m decreases m
    mov r0, r7
    subs r1, #1
    bne .LBB0_1
    add sp, #8
    pop {r7, pc}
.size poll, .-poll
";
        let parsed = nocompiler_typed::thumb::parse::parse(asm).unwrap();
        let func = &parsed.funcs[0];
        let head = func
            .instrs
            .iter()
            .find(|p| !p.annots.is_empty())
            .unwrap()
            .line;
        let generated = "\t#: inv [m] r1: int(m) where 1 <= m decreases m\n";
        let patched = bind_saved_frame(func, BTreeMap::from([(head, generated.to_owned())]));
        assert_eq!(
            patched[&head],
            "\t#: inv [m] r1: int(m), sp: int(entry_sp - 16), r7: int(entry_sp - 16), [sp + 8, \
             4]: int(entry_r7), [sp + 12, 4]: int(entry_lr) where 1 <= m decreases m\n"
        );
    }

    #[test]
    fn loop_head_after_an_early_return_binds_saved_slots() {
        // A `pop {..., pc}` return before the loop (in address order) does not end the scan:
        // the loop is reached by a branch from before it, at the depth after the `push`.
        let asm = "\
.syntax unified
.thumb
.text
.globl clear_or_quit
.thumb_func
.type clear_or_quit,%function
clear_or_quit:
    push {r4, lr}
    cmp r1, #0
    bne .LBB0_2
    pop {r4, pc}
.LBB0_2:
    movs r4, #0
.LBB0_3:
    #: inv [m] r1: int(m) where 1 <= m decreases m
    str r4, [r0], #4
    subs r1, #1
    bne .LBB0_3
    pop {r4, pc}
.size clear_or_quit, .-clear_or_quit
";
        let parsed = nocompiler_typed::thumb::parse::parse(asm).unwrap();
        let func = &parsed.funcs[0];
        let head = func
            .instrs
            .iter()
            .find(|p| !p.annots.is_empty())
            .unwrap()
            .line;
        let generated = "\t#: inv [m] r1: int(m) where 1 <= m decreases m\n";
        let patched = bind_saved_frame(func, BTreeMap::from([(head, generated.to_owned())]));
        assert_eq!(
            patched[&head],
            "\t#: inv [m] r1: int(m), sp: int(entry_sp - 8), [sp + 0, 4]: int(entry_r4), \
             [sp + 4, 4]: int(entry_lr) where 1 <= m decreases m\n"
        );
    }

    #[test]
    fn loop_head_after_push_binds_sp_and_saved_slots() {
        // An accumulating byte loop after `push {r4, lr}` (clang -O2 for Cortex-M4): `lr` is
        // reused as a scratch register, so the invariant must say where the entry `lr` is.
        let asm = "\
.syntax unified
.thumb
.text
.globl diff8
.thumb_func
.type diff8,%function
diff8:
    cbz r2, .LBB1_4
    push {r4, lr}
    subs r1, #1
    subs r3, r0, #1
    movs r4, #0
.LBB1_2:
    #: inv [m, a, b] r0: int(a), r1: int(p1 + x2 - m - 1), r2: int(m), r3: int(p0 + x2 - m - 1), r4: int(b) where 1 <= m <= x2 decreases m
    ldrb.w r12, [r3, #1]
    ldrb.w lr, [r1, #1]
    subs r2, #1
    eor.w r0, lr, r12
    adds r3, #1
    adds r1, #1
    orrs r4, r0
    cmp r2, #0
    bne .LBB1_2
    uxtb r0, r4
    pop {r4, pc}
.LBB1_4:
    movs r0, #0
    bx lr
.size diff8, .-diff8
";
        let parsed = nocompiler_typed::thumb::parse::parse(asm).unwrap();
        let func = &parsed.funcs[0];
        let head = func
            .instrs
            .iter()
            .find(|p| !p.annots.is_empty())
            .unwrap()
            .line;
        let generated = "\t#: inv [m, a, b] r0: int(a), r1: int(p1 + x2 - m - 1), r2: int(m), \
                         r3: int(p0 + x2 - m - 1), r4: int(b) where 1 <= m <= x2 decreases m\n";
        let patched = bind_saved_frame(func, BTreeMap::from([(head, generated.to_owned())]));
        assert_eq!(
            patched[&head],
            "\t#: inv [m, a, b] r0: int(a), r1: int(p1 + x2 - m - 1), r2: int(m), \
             r3: int(p0 + x2 - m - 1), r4: int(b), sp: int(entry_sp - 8), \
             [sp + 0, 4]: int(entry_r4), [sp + 4, 4]: int(entry_lr) \
             where 1 <= m <= x2 decreases m\n"
        );
        // An invariant without facts, or without facts and measure, is bound the same way.
        for (generated, bound) in [
            (
                "\t#: inv [m] r2: int(m) decreases m\n",
                "\t#: inv [m] r2: int(m), sp: int(entry_sp - 8), [sp + 0, 4]: int(entry_r4), \
                 [sp + 4, 4]: int(entry_lr) decreases m\n",
            ),
            (
                "\t#: inv [m] r2: int(m)\n",
                "\t#: inv [m] r2: int(m), sp: int(entry_sp - 8), [sp + 0, 4]: int(entry_r4), \
                 [sp + 4, 4]: int(entry_lr)\n",
            ),
            (
                "\t#: inv [] \n",
                "\t#: inv [] sp: int(entry_sp - 8), [sp + 0, 4]: int(entry_r4), \
                 [sp + 4, 4]: int(entry_lr)\n",
            ),
        ] {
            let patched = bind_saved_frame(func, BTreeMap::from([(head, generated.to_owned())]));
            assert_eq!(patched[&head], bound);
        }

        // The checker accepts the patched invariant and rejects the generated one.
        let sig = "#: fn diff8 [p0, p1, x2] in r0: int(p0), r1: int(p1), r2: int(x2) \
                   borrow p0 |-> bytes[x2] ro, p1 |-> bytes[x2] ro \
                   where p0 + (x2) < 4294967296, p1 + (x2) < 4294967296, 0 <= x2 < 4294967296 \
                   out r0: int stack 8\n";
        let with = |inv: &str| {
            let body: String = asm
                .lines()
                .map(|line| {
                    if line.trim_start().starts_with("#: inv") {
                        inv.trim_end().to_owned() + "\n"
                    } else {
                        line.to_owned() + "\n"
                    }
                })
                .collect();
            let dir = tempfile::tempdir().unwrap();
            let file = dir.path().join("diff8.s");
            std::fs::write(
                &file,
                format!("{}{sig}{body}", Target::Thumb.header_directive()),
            )
            .unwrap();
            nocompiler_typed::cli::run(vec![
                "check".into(),
                "--target".into(),
                "thumb".into(),
                file.to_string_lossy().into_owned(),
            ]) == std::process::ExitCode::SUCCESS
        };
        assert!(with(&patched[&head]));
        assert!(!with(generated));
    }

    #[test]
    fn thumb_countdown_loop_and_contracts_pass_checker() {
        let raw_asm = "\
.syntax unified
.thumb
.text
.globl countdown
.thumb_func
.type countdown,%function
countdown:
.Lhead:
    cmp r0, #0
    beq .Lexit
    subs r0, #1
    b .Lhead
.Lexit:
    bx lr
.size countdown, .-countdown
.globl get2
.thumb_func
.type get2,%function
get2:
    ldr r0, [r0, #4]
    bx lr
.size get2, .-get2
.globl too_small
.thumb_func
.type too_small,%function
too_small:
    ldr r0, [r0, #4]
    bx lr
.size too_small, .-too_small
";
        let selected = BTreeSet::from([
            "countdown".to_owned(),
            "get2".to_owned(),
            "too_small".to_owned(),
        ]);
        let (body, found) = crate::select(raw_asm, &selected, Target::Thumb);
        assert_eq!(found, selected);
        let parsed = nocompiler_typed::thumb::parse::parse(&body).unwrap();
        let stacks = stack(&parsed.funcs, BTreeMap::new());
        let raw = BTreeMap::from([("get2".to_owned(), BTreeMap::from([(Reg(0), Var(0))]))]);
        let reqs = requirements(&parsed.funcs, &raw, &BTreeMap::new(), &BTreeMap::new());

        let cd_layout = Layout {
            output: crate::abi::Ret::Int(crate::abi::Int::U32),
            args: vec![Arg::Int(crate::abi::Int::U32)],
            is_unsafe: true,
        };
        let mut cd_c = crate::contracts::build(
            "countdown",
            &cd_layout,
            None,
            None,
            (None, None),
            &BTreeMap::new(),
            false,
            Target::Thumb,
        )
        .unwrap();
        let cd_func = parsed.funcs.iter().find(|f| f.name == "countdown").unwrap();
        let cd_invs = crate::loops::annotate_with(
            &MachineFunc::from_thumb(cd_func),
            &cd_c.state,
            &mut cd_c.names,
            &cd_c.slices,
            None,
        );
        assert_eq!(cd_invs.len(), 1);

        let get2_layout = Layout {
            output: crate::abi::Ret::Int(crate::abi::Int::U32),
            args: vec![Arg::Ptr],
            is_unsafe: true,
        };
        let get2_c = crate::contracts::build(
            "get2",
            &get2_layout,
            reqs.get("get2"),
            None,
            (None, None),
            &BTreeMap::new(),
            false,
            Target::Thumb,
        )
        .unwrap();

        let mut small_src = crate::contracts::SourceContract::default();
        small_src.add_llvm_regions(&BTreeMap::from([(
            0usize,
            crate::llvm_ir::PointerRegion {
                bytes: 4,
                alignment: 4,
                read_only: true,
            },
        )]));
        let small_c = crate::contracts::build(
            "too_small",
            &get2_layout,
            None,
            Some(&small_src),
            (None, None),
            &BTreeMap::new(),
            false,
            Target::Thumb,
        )
        .unwrap();

        let dir = tempfile::tempdir().unwrap();
        let ok_file = dir.path().join("ok.s");
        let mut ok_annotated = String::from(Target::Thumb.header_directive());
        ok_annotated.push_str(&format!("{} {}\n", cd_c.text, stacks["countdown"]));
        ok_annotated.push_str(&format!("{} {}\n", get2_c.text, stacks["get2"]));
        for (idx, line) in body.split_inclusive('\n').enumerate() {
            if let Some(inv) = cd_invs.get(&(idx + 1)) {
                ok_annotated.push_str(inv);
            }
            ok_annotated.push_str(line);
        }
        std::fs::write(&ok_file, &ok_annotated).unwrap();
        let ok_code = nocompiler_typed::cli::run(vec![
            "check".into(),
            "--target".into(),
            "thumb".into(),
            ok_file.to_string_lossy().into_owned(),
        ]);
        assert_eq!(
            ok_code,
            std::process::ExitCode::SUCCESS,
            "Thumb checker rejected:\n{ok_annotated}"
        );

        let bad_file = dir.path().join("bad.s");
        let mut bad_annotated = String::from(Target::Thumb.header_directive());
        bad_annotated.push_str(&format!("{} {}\n", small_c.text, stacks["too_small"]));
        bad_annotated.push_str(&body);
        std::fs::write(&bad_file, &bad_annotated).unwrap();
        let bad_code = nocompiler_typed::cli::run(vec![
            "check".into(),
            "--target".into(),
            "thumb".into(),
            bad_file.to_string_lossy().into_owned(),
        ]);
        assert_ne!(
            bad_code,
            std::process::ExitCode::SUCCESS,
            "Thumb checker unexpectedly accepted:\n{bad_annotated}"
        );
    }

    #[test]
    fn thumb_struct_invariant_discovery_via_shared_contracts() {
        let asm = "\
.syntax unified
.thumb
.text
.globl push_one
.thumb_func
.type push_one,%function
push_one:
    ldr r1, [r0]
    cmp r1, #4
    bhs .Ldone
    adds r1, #1
    str r1, [r0]
.Ldone:
    bx lr
.size push_one, .-push_one
";
        let prog = nocompiler_typed::thumb::parse::parse(asm).unwrap();
        let layout = Layout {
            output: crate::abi::Ret::Void,
            is_unsafe: false,
            args: vec![Arg::Ref {
                size: 20,
                align: 4,
                permission: Permission::ReadWrite,
                aggregate: Some(crate::abi::Aggregate {
                    type_path: "Vec4".into(),
                    fields: vec![
                        crate::abi::Field {
                            path: "len".into(),
                            offset: 0,
                            kind: FieldKind::Word,
                        },
                        crate::abi::Field {
                            path: "data".into(),
                            offset: 4,
                            kind: FieldKind::Array(4),
                        },
                    ],
                }),
            }],
        };
        let mfs: Vec<_> = prog.funcs.iter().map(MachineFunc::from_thumb).collect();
        let disc = crate::contracts::discover(
            &mfs,
            &BTreeMap::from([("push_one".into(), layout)]),
            Target::Thumb,
        );
        assert_eq!(disc["Vec4"]["fields"], json!({"len": "data"}));
    }
}
