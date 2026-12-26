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
fn written_regs(instr: &Instr) -> Vec<u8> {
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
        Instr::Predicated { instr, .. } => written_regs(instr),
        Instr::Bl { .. } => vec![0, 1, 2, 3, 12, LR_NUM],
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
                for (offset, reg) in slots {
                    extra.push(format!(
                        "[sp + {}, 4]: int(entry_{})",
                        offset - depth,
                        reg_name(reg)
                    ));
                }
                let at = rest.find(" where ")?;
                let (before, after) = rest.split_at(at);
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
            break;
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
            Instr::Load { rt, mode, .. } => {
                self.apply_writeback(mode);
                self.set(*rt, None);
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
            Instr::Bl { .. } => self.after_call(),
            Instr::CmpImm { .. }
            | Instr::CmpReg { .. }
            | Instr::CmnImm { .. }
            | Instr::CmnReg { .. }
            | Instr::CmpShifted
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
            Instr::Predicated { instr, .. } => match **instr {
                Instr::MovImm { rd, .. } | Instr::MovReg { rd, .. } | Instr::Movw { rd, .. } => {
                    self.set(rd, None)
                }
                _ => {}
            },
        }
    }

    fn join(&self, other: &Self) -> Self {
        let regs = self
            .regs
            .iter()
            .filter(|&(&r, v)| other.regs.get(&r) == Some(v))
            .map(|(&r, v)| (r, v.clone()))
            .collect();
        Self { regs }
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

/// Infer fixed-offset raw-pointer regions from Thumb-2 loads/stores.
pub fn requirements(
    funcs: &[Func],
    pointers: &BTreeMap<String, BTreeMap<Reg, Var>>,
    pruned_edges: &BTreeMap<String, BTreeSet<(usize, usize)>>,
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
                }
            }
            all.insert(f.name.clone(), regions);
            pending.remove(&f.name);
        }
    }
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
        let reqs = requirements(&prog.funcs, &raw, &BTreeMap::new());
        assert_eq!(reqs["get2"][&Reg(0)].bytes, 8);
        assert_eq!(reqs["get2"][&Reg(0)].alignment, 4);
        assert!(!reqs["get2"][&Reg(0)].writable);
        assert_eq!(reqs["call_get2"][&Reg(0)].bytes, 8);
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
        let reqs = requirements(&parsed.funcs, &raw, &BTreeMap::new());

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
