use crate::{
    flow::{State, affine_join_for, analyze, merge},
    machine::{CondOp, IsaSpec, MachineFunc, MachineOp},
    target::Target,
};
use nocompiler_logic::integer::checked::lin::{Lin, Names, Var};
use nocompiler_typed::language::Reg;
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
};

#[derive(Clone)]
pub struct Slice {
    pub base: Var,
    pub length: Var,
    pub stride: i128,
}

type Registers = BTreeMap<Reg, Lin>;
type Candidate = (Registers, Vec<String>);

fn difference(value: &Lin, reg: Reg) -> Option<Lin> {
    value.sub(&Lin::var(Var(u32::from(reg.0))))
}

// Project an affine predicate expressed over the synthetic header registers
// through an entry or latch state. The same transfer handles copies,
// multiple progressing operands and a predicate formed in a temporary.
fn substitute_registers(expr: &Lin, state: &State, isa: IsaSpec) -> Option<Lin> {
    let mut result = Lin::konst(expr.konst);
    for (&var, &coefficient) in &expr.terms {
        let reg = u8::try_from(var.0).ok().filter(|&id| id < isa.reg_count)?;
        result = result.add(&state.reg_for(Reg(reg), isa)?.scale(coefficient)?)?;
    }
    Some(result)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Guard {
    Nonzero,
    Ordered { strict: bool },
}

/// Normalize the predicate on the edge that continues iteration.
fn continuing_guard(op: &MachineOp, node: usize, successor: usize) -> Option<(Guard, Reg, Reg)> {
    let MachineOp::Branch {
        op,
        rs1,
        rs2,
        target,
    } = *op
    else {
        return None;
    };
    if target == node + 1 {
        return None;
    }
    let taken = target == successor;
    match (op, taken) {
        (CondOp::Ne, true) | (CondOp::Eq, false) => Some((Guard::Nonzero, rs1, rs2)),
        (CondOp::Ltu, true) | (CondOp::Geu, false) => {
            Some((Guard::Ordered { strict: true }, rs1, rs2))
        }
        (CondOp::Geu, true) | (CondOp::Ltu, false) => {
            Some((Guard::Ordered { strict: false }, rs2, rs1))
        }
        _ => None,
    }
}

/// Locate branches whose selected edge is necessary to reach this latch
/// without crossing the loop header again. A latch need not be conditional.
fn guards_for_latch(
    func: &MachineFunc,
    body: &BTreeSet<usize>,
    header: usize,
    latch: usize,
) -> Vec<(usize, (Guard, Reg, Reg))> {
    let mut guards = Vec::new();
    if let Some(guard) = continuing_guard(&func.points[latch].op, latch, header) {
        guards.push((latch, guard));
    }
    let reaches = |start, omit| {
        let mut seen = BTreeSet::new();
        let mut pending = vec![start];
        while let Some(node) = pending.pop() {
            if Some(node) == omit || !body.contains(&node) || !seen.insert(node) {
                continue;
            }
            if node == latch {
                return true;
            }
            pending.extend(
                func.successors[node]
                    .iter()
                    .copied()
                    .filter(|&next| next != header),
            );
        }
        false
    };
    for &node in body {
        if node == latch {
            continue;
        }
        let [left, right] = func.successors[node].as_slice() else {
            continue;
        };
        if reaches(header, Some(node)) {
            continue;
        }
        let selected = match (reaches(*left, Some(header)), reaches(*right, Some(header))) {
            (true, false) => *left,
            (false, true) => *right,
            _ => continue,
        };
        if let Some(guard) = continuing_guard(&func.points[node].op, node, selected) {
            guards.push((node, guard));
        }
    }
    guards
}

struct Iteration<'a> {
    predicate: &'a State,
    latch: &'a State,
    predicate_at_latch: bool,
    shared_ordered_measure: bool,
}

fn candidate(
    func: &MachineFunc,
    body: &BTreeSet<usize>,
    (guard, left, right): (Guard, Reg, Reg),
    entry: &State,
    iteration: Iteration<'_>,
    remaining: Var,
    context: &Context<'_>,
) -> Option<Candidate> {
    let isa = func.isa;
    if iteration.shared_ordered_measure
        && (!iteration.predicate_at_latch || !matches!(guard, Guard::Ordered { .. }))
    {
        return None;
    }
    let predicate = iteration.predicate;
    let post = iteration.latch;
    let fixed = || {
        let observed = predicate
            .reg_for(left, isa)?
            .sub(&predicate.reg_for(right, isa)?)?;
        let initial = substitute_registers(&observed, entry, isa)?;
        let next = substitute_registers(&observed, post, isa)?;
        let delta = next.sub(&observed)?.as_const()?;
        let mut distance = initial.add_const(delta.checked_neg()?)?;
        let mut scale = delta.checked_neg()?;
        if scale == 0 {
            return None;
        }
        let mut lower = 1;
        let mut unit = 1;
        if let Guard::Ordered { strict } = guard {
            let progress = delta;
            if progress <= 0 {
                return None;
            }
            unit = progress;
            if iteration.shared_ordered_measure {
                // The header measure is the distance to the comparison
                // endpoint, independent of this latch's step size.
                distance = distance.add_const(-i128::from(!strict))?;
            } else {
                lower = progress.checked_add(i128::from(strict))?;
                distance = distance.add_const(scale)?;
            }
            scale = -1;
        }
        if distance.konst % scale != 0 || distance.terms.values().any(|v| v % scale != 0) {
            return None;
        }
        let trip = Lin {
            konst: distance.konst / scale,
            terms: distance
                .terms
                .into_iter()
                .map(|(v, c)| (v, c / scale))
                .collect(),
        };
        let length = context
            .slices
            .iter()
            .map(|s| s.length)
            .find(|&n| {
                trip.coef(n) == 1
                    && trip.konst <= 0
                    && trip.terms.iter().all(|(&v, &k)| {
                        v == n
                            || context.opaque.contains(&v)
                            || (context.prefixes.get(&v) == Some(&n) && k == -1)
                    })
            })
            .or_else(|| trip.as_var().and_then(|v| context.tails.get(&v).copied()));
        let upper = if let Some(length) = length {
            context.names.name(length).to_owned()
        } else if let Some(count) = trip.as_const().filter(|&count| count >= lower) {
            count.to_string()
        } else {
            if trip.vars().any(|v| context.hidden(v)) {
                return None;
            }
            trip.display(context.names).to_string()
        };
        let mut bounds = vec![format!(
            "{lower} <= {} <= {}",
            context.names.name(remaining),
            upper
        )];
        let shift = trip.sub(&Lin::var(remaining))?;
        let mut regs = Registers::new();
        for (&reg, start) in &entry.regs {
            if !isa.is_arch_reg(reg) || reg == isa.sp_reg {
                continue;
            }
            let Some(step) = post
                .regs
                .get(&reg)
                .and_then(|v| difference(v, reg))
                .and_then(|x| x.as_const())
            else {
                continue;
            };
            if step == 0 || step % unit != 0 {
                continue;
            }
            let value = start.add(&shift.scale(step / unit)?)?;
            if value.vars().any(|v| context.hidden(v)) {
                continue;
            }
            if matches!(guard, Guard::Ordered { .. }) || isa.target == Target::Thumb {
                let aligned: BTreeSet<_> = body
                    .iter()
                    .filter_map(|&node| {
                        let (base, offset, width, _) = func.points[node].op.access()?;
                        (base == reg && width > 1 && step % i128::from(width) == 0)
                            .then_some((width, offset))
                    })
                    .collect();
                for (width, offset) in aligned {
                    bounds.push(format!(
                        "{width} | ({})",
                        value.add_const(offset.into())?.display(context.names)
                    ));
                }
            }
            regs.insert(reg, value);
        }
        (!regs.is_empty()).then_some((regs, bounds))
    };
    fixed().or_else(|| {
        if guard != Guard::Nonzero || !iteration.predicate_at_latch {
            return None;
        }
        let observed = predicate
            .reg_for(left, isa)?
            .sub(&predicate.reg_for(right, isa)?)?;
        let reversed = observed.scale(-1)?;
        // A symbolic step can still preserve an affine relation when all
        // carried registers move by a constant multiple of the same change.
        let (ranking, upper) = entry.regs.iter().find_map(|(&reg, upper)| {
            let updated = post.reg_for(reg, isa)?;
            (isa.is_arch_reg(reg)
                && reg != isa.sp_reg
                && !upper.vars().any(|v| context.hidden(v))
                && (updated == observed || updated == reversed))
                .then_some((reg, upper))
        })?;
        let delta = difference(&post.reg_for(ranking, isa)?, ranking)?;
        let (&term, &scale) = delta.terms.first_key_value()?;
        let shift = Lin::var(remaining).sub(upper)?;
        let mut regs = Registers::new();
        for (&reg, start) in &entry.regs {
            if !isa.is_arch_reg(reg) || reg == isa.sp_reg || start.vars().any(|v| context.hidden(v))
            {
                continue;
            }
            let Some(step) = post.regs.get(&reg).and_then(|v| difference(v, reg)) else {
                continue;
            };
            let coeff = step.coef(term);
            if coeff == 0 || coeff % scale != 0 {
                continue;
            }
            let multiple = coeff / scale;
            if delta.scale(multiple).as_ref() == Some(&step) {
                regs.insert(reg, start.add(&shift.scale(multiple)?)?);
            }
        }
        regs.contains_key(&ranking).then(|| {
            (
                regs,
                vec![format!(
                    "1 <= {} <= {}",
                    context.names.name(remaining),
                    upper.display(context.names)
                )],
            )
        })
    })
}

/// Recover the next measure from the actual latch transition under the
/// candidate's register equations. Unconstrained registers stay symbolic.
fn decreases_on_latch(regs: &Registers, latch: &State, remaining: Var, isa: IsaSpec) -> bool {
    let evaluate = || {
        let inputs: BTreeMap<_, _> = isa
            .arch_regs()
            .map(|reg| {
                let id = u32::from(reg.0);
                let value = regs
                    .get(&reg)
                    .cloned()
                    .unwrap_or_else(|| Lin::var(Var(u32::MAX / 2 + id)));
                (Var(id), value)
            })
            .collect();
        let transitioned = |reg| latch.reg_for(reg, isa)?.subst_all(&inputs);
        let (&anchor, expression) = regs.iter().find(|(_, expr)| expr.coef(remaining) != 0)?;
        let coefficient = expression.coef(remaining);
        let residual = transitioned(anchor)?.sub(&expression.subst(remaining, &Lin::default())?)?;
        let divide = |value: i128| {
            (value.checked_rem(coefficient)? == 0).then_some(value.checked_div(coefficient)?)
        };
        let next = Lin {
            konst: divide(residual.konst)?,
            terms: residual
                .terms
                .iter()
                .map(|(&var, &value)| Some((var, divide(value)?)))
                .collect::<Option<_>>()?,
        };
        let progress = Lin::var(remaining).sub(&next)?.as_const()?;
        Some(
            progress > 0
                && regs.iter().all(|(&reg, expr)| {
                    transitioned(reg)
                        .zip(expr.subst(remaining, &next))
                        .is_some_and(|(actual, expected)| actual == expected)
                }),
        )
    };
    evaluate().unwrap_or(false)
}

struct Context<'a> {
    names: &'a mut Names,
    slices: &'a [Slice],
    opaque: BTreeSet<Var>,
    prefixes: BTreeMap<Var, Var>,
    tails: BTreeMap<Var, Var>,
}
impl Context<'_> {
    fn hidden(&self, v: Var) -> bool {
        v == crate::flow::ENTRY_SP
            || self.opaque.contains(&v)
            || self.prefixes.contains_key(&v)
            || self.tails.contains_key(&v)
    }
}

/// A template invariant for a loop that walks a buffer with one register: the register
/// moves by a constant `d` on every back edge and every access in the body lies in
/// `[R + lo, R + hi)`. With `R = base + rem` (descending) or `R = base + len − rem`
/// (ascending), the head constraint keeps the accesses inside the slice and `rem` is
/// the measure. Used when the recurrence analysis proposes nothing; the checker
/// validates the template on entry, along the body and on each back edge.
#[allow(clippy::too_many_arguments)]
fn window(
    func: &MachineFunc,
    body: &BTreeSet<usize>,
    head: usize,
    latches: &BTreeSet<usize>,
    iteration: &BTreeMap<usize, State>,
    preds: &[BTreeSet<usize>],
    entry: &State,
    remaining: Var,
    context: &Context,
) -> Option<(Registers, Vec<String>)> {
    let isa = func.isa;
    let symbol = |r: Reg| Lin::var(Var(u32::from(r.0)));
    let before = |i: usize| {
        if i == head {
            Some(State {
                regs: isa
                    .arch_regs()
                    .filter(|r| !isa.is_zero(*r))
                    .map(|r| (r, symbol(r)))
                    .collect(),
                words: BTreeMap::new(),
            })
        } else {
            let states: Vec<_> = preds[i]
                .iter()
                .filter(|p| body.contains(p))
                .filter_map(|p| iteration.get(p))
                .collect();
            (!states.is_empty()).then(|| merge(states.into_iter()))
        }
    };
    let name = |v: Var| context.names.name(v).to_owned();
    isa.arch_regs()
        .filter(|&r| !isa.is_zero(r) && r != isa.sp_reg)
        .find_map(|reg| {
            // The same nonzero step on every back edge.
            let steps: BTreeSet<_> = latches
                .iter()
                .map(|latch| {
                    let next = iteration.get(latch)?.reg_for(reg, isa)?;
                    let delta = next.sub(&symbol(reg))?;
                    delta.terms.is_empty().then_some(delta.konst)
                })
                .collect::<Option<_>>()?;
            let [step] = steps.into_iter().collect::<Vec<_>>()[..] else {
                return None;
            };
            if step == 0 {
                return None;
            }
            // Accesses relative to the register's value at the head.
            let mut window: Option<(i128, i128)> = None;
            let mut alignment = 1i128;
            let mut offsets = vec![];
            for &i in body {
                let Some((base, offset, width, _)) = func.points[i].op.access() else {
                    continue;
                };
                let state = before(i)?;
                let delta = state.reg_for(base, isa)?.sub(&symbol(reg))?;
                if !delta.terms.is_empty() {
                    continue;
                }
                let lo = delta.konst.checked_add(i128::from(offset))?;
                let hi = lo.checked_add(i128::from(width))?;
                alignment = alignment.max(i128::from(width));
                offsets.push(lo);
                window = Some(window.map_or((lo, hi), |(a, b)| (a.min(lo), b.max(hi))));
            }
            let (lo, hi) = window?;
            // The slice the register starts in, or the only one when its start is not known.
            let slice = match entry.reg_for(reg, isa) {
                Some(start) => context
                    .slices
                    .iter()
                    .find(|slice| start.terms.get(&slice.base) == Some(&1)),
                None => None,
            }
            .or(match context.slices {
                [only] => Some(only),
                _ => None,
            })?;
            let (base, length) = (name(slice.base), name(slice.length));
            let bytes = format!("{}*{length}", slice.stride);
            let rem = name(remaining);
            let offset = |c: i128| match c.cmp(&0) {
                std::cmp::Ordering::Less => format!(" - {}", -c),
                std::cmp::Ordering::Equal => String::new(),
                std::cmp::Ordering::Greater => format!(" + {c}"),
            };
            let (value, bounds) = if step < 0 {
                // R = base + rem: base <= R + lo and R + hi <= base + bytes.
                (
                    Lin::var(slice.base).add(&Lin::var(remaining))?,
                    vec![
                        format!("{} <= {rem}", -lo),
                        format!("{rem} <= {bytes}{}", offset(-hi)),
                    ],
                )
            } else {
                // R = base + bytes - rem: R + hi <= base + bytes and base <= R + lo.
                (
                    Lin::var(slice.base)
                        .add(&Lin::var(slice.length).scale(slice.stride)?)?
                        .sub(&Lin::var(remaining))?,
                    vec![
                        format!("{hi} <= {rem}"),
                        format!("{rem} <= {bytes}{}", offset(lo)),
                    ],
                )
            };
            let _ = base;
            let mut bounds = bounds;
            // An aligned walk keeps its alignment: every access offset and the step are
            // multiples of the widest access.
            if alignment > 1
                && step % alignment == 0
                && offsets.iter().all(|offset| offset % alignment == 0)
            {
                bounds.push(format!("{alignment} | {}", value.display(context.names)));
            }
            // Registers moving with the same step keep their entry difference to `reg`.
            let mut regs = BTreeMap::from([(reg, value.clone())]);
            if let Some(start) = entry.reg_for(reg, isa) {
                for other in isa
                    .arch_regs()
                    .filter(|&r| !isa.is_zero(r) && r != isa.sp_reg && r != reg)
                {
                    let moves_together = latches.iter().all(|latch| {
                        iteration
                            .get(latch)
                            .and_then(|state| state.reg_for(other, isa))
                            .and_then(|next| next.sub(&symbol(other)))
                            .is_some_and(|delta| delta.terms.is_empty() && delta.konst == step)
                    });
                    if moves_together
                        && let Some(difference) =
                            entry.reg_for(other, isa).and_then(|e| e.sub(&start))
                        && difference.terms.keys().all(|v| !context.opaque.contains(v))
                        && let Some(companion) = value.add(&difference)
                    {
                        regs.insert(other, companion);
                    }
                }
            }
            Some((regs, bounds))
        })
}

/// The registers `(lo, hi)` of a loop that continues while `lo < hi` (unsigned), both
/// written in the body: a search that narrows `[lo, hi)`.
fn interval_guard(func: &MachineFunc, body: &BTreeSet<usize>) -> Option<(Reg, Reg)> {
    let isa = func.isa;
    let written: BTreeSet<_> = body
        .iter()
        .flat_map(|&i| func.points[i].op.written_regs())
        .collect();
    body.iter().find_map(|&i| {
        let MachineOp::Branch {
            op,
            rs1,
            rs2,
            target,
        } = func.points[i].op
        else {
            return None;
        };
        let stays = body.contains(&target);
        let (low, high) = match (op, stays) {
            (CondOp::Ltu, true) => (rs1, rs2),
            (CondOp::Geu, false) => (rs1, rs2),
            _ => return None,
        };
        (!isa.is_zero(low)
            && !isa.is_zero(high)
            && isa.is_arch_reg(low)
            && isa.is_arch_reg(high)
            && written.contains(&low)
            && written.contains(&high))
        .then_some((low, high))
    })
}

fn registers(regs: &Registers, names: &Names, isa: IsaSpec) -> String {
    regs.iter()
        .map(|(r, e)| format!("{}: int({})", isa.reg_name(*r), e.display(names)))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Track which incoming registers can flow into a memory address. Transfer
/// uses the same affine instruction semantics as the forward analysis.
fn address_dependencies(func: &MachineFunc) -> Vec<BTreeSet<Reg>> {
    let isa = func.isa;
    let inputs: Registers = isa
        .arch_regs()
        .filter(|&r| !isa.is_zero(r))
        .map(|r| (r, Lin::var(Var(u32::from(r.0)))))
        .collect();
    let transfers: Vec<_> = func
        .points
        .iter()
        .map(|point| {
            let mut state = State {
                regs: inputs.clone(),
                words: BTreeMap::new(),
            };
            state.step_point(point, isa, None);
            state
        })
        .collect();
    let mut dependencies = vec![BTreeSet::new(); func.points.len()];
    let mut pending: BTreeSet<_> = func.reverse_postorder.iter().copied().collect();
    while let Some(node) = pending.pop_last() {
        let mut used = BTreeSet::new();
        if let Some((base, ..)) = func.points[node].op.access() {
            used.insert(base);
        }
        for &next in &func.successors[node] {
            for &reg in &dependencies[next] {
                if let Some(expression) = transfers[node].reg_for(reg, isa) {
                    used.extend(expression.vars().map(|v| Reg(v.0 as u8)));
                }
            }
        }
        if used != dependencies[node] {
            dependencies[node] = used;
            pending.extend(func.predecessors[node].iter().copied());
        }
    }
    dependencies
}

fn join_relations(
    node: usize,
    op: &MachineOp,
    address_inputs: &BTreeSet<Reg>,
    incoming: &[&State],
    merged: &State,
    isa: IsaSpec,
    context: &mut Context<'_>,
) -> (Registers, Vec<String>, Vec<String>) {
    let mut regs = Registers::new();
    let mut vars = vec![];
    let mut bounds = vec![];
    let keys: Vec<_> = incoming[0]
        .regs
        .keys()
        .copied()
        .filter(|r| {
            isa.is_arch_reg(*r)
                && !merged.regs.contains_key(r)
                && incoming.iter().all(|p| p.regs.contains_key(r))
        })
        .collect();
    for slice in context.slices {
        for &cursor in &keys {
            if regs.contains_key(&cursor) {
                continue;
            }
            'bases: for base in [Lin::var(slice.base), Lin::default()] {
                let Some(distances) = incoming
                    .iter()
                    .map(|s| {
                        let d = s.reg_for(cursor, isa)?.sub(&base)?.as_const()?;
                        (d >= 0 && d % slice.stride == 0).then_some(d / slice.stride)
                    })
                    .collect::<Option<Vec<_>>>()
                else {
                    continue;
                };
                for &count in &keys {
                    if count == cursor || regs.contains_key(&count) {
                        continue;
                    }
                    for count_base in [Lin::var(slice.length), Lin::default()] {
                        if !incoming
                            .iter()
                            .zip(&distances)
                            .all(|(s, d)| s.reg_for(count, isa) == count_base.add_const(-d))
                        {
                            continue;
                        }
                        let name = format!("prefix{node}_{}", vars.len());
                        let var = context.names.fresh(&name);
                        let (mut p, mut n) = (base.clone(), count_base);
                        p.add_term(var, slice.stride).unwrap();
                        n.add_term(var, -1).unwrap();
                        regs.extend([(cursor, p), (count, n)]);
                        bounds.push(format!(
                            "{} <= {name} <= {}",
                            distances.iter().min().unwrap(),
                            distances.iter().max().unwrap()
                        ));
                        vars.push(name);
                        context.prefixes.insert(var, slice.length);
                        break 'bases;
                    }
                }
            }
        }
    }
    if regs.is_empty()
        && let MachineOp::Branch {
            op: CondOp::Geu | CondOp::Ltu,
            rs1: cursor,
            rs2: end,
            ..
        } = *op
        && isa.is_arch_reg(cursor)
        && !merged.regs.contains_key(&cursor)
    {
        for slice in context.slices {
            let mut endpoint = Lin::var(slice.base);
            endpoint.add_term(slice.length, slice.stride).unwrap();
            if merged.regs.get(&end) == Some(&endpoint)
                && incoming
                    .iter()
                    .all(|s| s.regs.get(&cursor).is_some_and(|e| e.coef(slice.base) == 1))
            {
                let name = format!("tail{node}");
                let var = context.names.fresh(&name);
                endpoint.add_term(var, -1).unwrap();
                regs.insert(cursor, endpoint);
                bounds.push(format!(
                    "0 <= {name} <= {}{}",
                    slice.stride,
                    context.names.name(slice.length)
                ));
                vars.push(name);
                if slice.stride == 1 {
                    context.tails.insert(var, slice.length);
                }
                break;
            }
        }
    }
    for &anchor in &keys {
        if !address_inputs.contains(&anchor) || regs.contains_key(&anchor) {
            continue;
        }
        let related_registers = keys
            .iter()
            .copied()
            .filter(|&reg| reg != anchor)
            .chain(std::iter::once(anchor));
        for related in related_registers {
            if regs.contains_key(&related) {
                continue;
            }
            let Some(join) = affine_join_for(incoming, anchor, related, isa) else {
                continue;
            };
            let [mut a, mut b] = join.bases;
            if a.vars().chain(b.vars()).any(|v| context.hidden(v)) {
                continue;
            }
            let name = format!("offset{node}_{}", vars.len());
            let var = context.names.fresh(&name);
            if a.add_term(var, join.steps[0]).is_none() || b.add_term(var, join.steps[1]).is_none()
            {
                continue;
            }
            regs.insert(anchor, a);
            if related != anchor {
                regs.insert(related, b);
            }
            bounds.push(format!("{} <= {name} <= {}", join.min, join.max));
            vars.push(name);
            break;
        }
    }
    (regs, vars, bounds)
}

/// The loop head's annotation, kept for joins inside the loop.
struct HeadInv {
    params: Vec<Var>,
    regs: Registers,
    bounds: Vec<String>,
    measure: Var,
}

type PathRegisters = BTreeMap<Reg, (Reg, i128)>;

struct Exit {
    left: Lin,
    right: Lin,
    continue_if_equal: bool,
}

fn path_to_head(
    func: &MachineFunc,
    body: &BTreeSet<usize>,
    head: usize,
    node: usize,
) -> Option<(PathRegisters, Vec<Option<Exit>>)> {
    let isa = func.isa;
    let symbol = |r: Reg| Lin::var(Var(u32::from(r.0)));
    let mut state = State {
        regs: isa
            .arch_regs()
            .filter(|r| !isa.is_zero(*r))
            .map(|r| (r, symbol(r)))
            .collect(),
        words: BTreeMap::new(),
    };
    let mut at = node;
    let mut exits = vec![];
    for _ in 0..64 {
        if at == head {
            let mut out = BTreeMap::new();
            for (&reg, value) in &state.regs {
                if !isa.is_arch_reg(reg) {
                    continue;
                }
                if let Some((&var, &1)) = value.terms.first_key_value()
                    && value.terms.len() == 1
                    && var.0 < u32::from(isa.reg_count)
                {
                    out.insert(reg, (Reg(var.0 as u8), value.konst));
                }
            }
            return Some((out, exits));
        }
        let point = &func.points[at];
        if point.op.is_call()
            || matches!(point.op, MachineOp::IndirectJump { .. } | MachineOp::Return)
        {
            return None;
        }
        let inside: Vec<_> = func.successors[at]
            .iter()
            .copied()
            .filter(|s| body.contains(s))
            .collect();
        let [next] = inside[..] else {
            return None;
        };
        if func.successors[at].len() > inside.len() {
            // The path continues only on one side of this branch.
            exits.push(match point.op {
                MachineOp::Branch {
                    op: op @ (CondOp::Eq | CondOp::Ne),
                    rs1,
                    rs2,
                    target,
                } => state
                    .reg_for(rs1, isa)
                    .zip(state.reg_for(rs2, isa))
                    .map(|(left, right)| Exit {
                        left,
                        right,
                        continue_if_equal: (op == CondOp::Eq) == (target == next),
                    }),
                _ => None,
            });
        }
        state.step_point(point, isa, None);
        at = next;
    }
    None
}

/// Replace whole identifiers in an annotation's text.
fn rename(text: &str, map: &BTreeMap<String, String>) -> String {
    let mut out = String::with_capacity(text.len());
    let mut word = String::new();
    let flush = |word: &mut String, out: &mut String| {
        out.push_str(map.get(word.as_str()).unwrap_or(word));
        word.clear();
    };
    for ch in text.chars() {
        if ch.is_alphanumeric() || ch == '_' || ch == '\'' {
            word.push(ch);
        } else {
            flush(&mut word, &mut out);
            out.push(ch);
        }
    }
    flush(&mut word, &mut out);
    out
}

#[cfg(test)]
pub fn annotate(
    func: &nocompiler_typed::rv64::asm::Func,
    initial: &State,
    names: &mut Names,
    slices: &[Slice],
) -> BTreeMap<usize, String> {
    annotate_with(&MachineFunc::from_rv64(func), initial, names, slices, None)
}

/// The register a straight path from `node` returns in the target's return register:
/// no branch with two successors, no call, ending at `ret`.
fn path_to_ret(func: &MachineFunc, node: usize) -> Option<Reg> {
    let isa = func.isa;
    let ret_reg = isa.target.ret_reg(0);
    let mut state = State {
        regs: isa
            .arch_regs()
            .filter(|r| !isa.is_zero(*r))
            .map(|r| (r, Lin::var(Var(u32::from(r.0)))))
            .collect(),
        words: BTreeMap::new(),
    };
    let mut at = node;
    for _ in 0..16 {
        let point = &func.points[at];
        if matches!(point.op, MachineOp::Return) {
            let value = state.reg_for(ret_reg, isa)?;
            let (&var, &k) = value.terms.first_key_value()?;
            return (k == 1
                && value.terms.len() == 1
                && value.konst == 0
                && var.0 < u32::from(isa.reg_count))
            .then_some(Reg(var.0 as u8));
        }
        if point.op.is_call() || matches!(point.op, MachineOp::IndirectJump { .. }) {
            return None;
        }
        let [next] = func.successors[at][..] else {
            return None;
        };
        state.step_point(point, isa, None);
        at = next;
    }
    None
}

/// Thumb's `seed_bindings` requires every bound variable to appear as a bare variable (`Lin::var`)
/// in at least one register binding. If `remaining` only appears with an offset or negative
/// coefficient (e.g. `r0: int(remaining - 1)` or `r0: int(x1 - remaining)`), reparameterize with
/// `i` equal to that register's expression so `r0: int(i)` seeds `i` directly.
fn thumb_reparameterize_positive(
    regs: &mut Registers,
    bounds: &mut [String],
    params: &mut [String],
    remaining: Var,
    names: &mut Names,
) -> Option<String> {
    if regs.values().any(|e| e.as_var() == Some(remaining)) {
        return None;
    }
    let anchor = regs
        .values()
        .find(|e| e.coef(remaining) == 1)
        .or_else(|| regs.values().find(|e| e.coef(remaining) == -1))?
        .clone();
    let coef = anchor.coef(remaining);
    let idx_var = names.fresh("i");
    let idx_name = names.name(idx_var).to_owned();
    let rem_name = names.name(remaining).to_owned();
    let replacement = if coef == 1 {
        // `anchor = base + remaining`, so `remaining = i - base` gives `anchor = i`.
        let base = anchor.sub(&Lin::var(remaining))?;
        if base.vars().any(|v| v == remaining) {
            return None;
        }
        Lin::var(idx_var).sub(&base)?
    } else {
        // `anchor = base - remaining`, so `remaining = base - i` gives `anchor = i`.
        let base = anchor.add(&Lin::var(remaining))?;
        if base.vars().any(|v| v == remaining) {
            return None;
        }
        base.sub(&Lin::var(idx_var))?
    };
    let mut new_regs = Registers::new();
    for (&r, expr) in regs.iter() {
        new_regs.insert(r, expr.subst(remaining, &replacement)?);
    }
    *regs = new_regs;
    let measure = replacement.display(names).to_string();
    let subst_expr = format!("({measure})");
    let map = BTreeMap::from([(rem_name.clone(), subst_expr)]);
    for bound in bounds.iter_mut() {
        *bound = rename(bound, &map);
    }
    for p in params.iter_mut() {
        if *p == rem_name {
            *p = idx_name.clone();
        }
    }
    Some(measure)
}

/// `annotate`, with the source exit condition over `result`: a join from which a straight
/// path returns a register gets the exit condition for that register (template; the checker
/// validates it on every incoming edge).
pub fn annotate_with(
    func: &MachineFunc,
    initial: &State,
    names: &mut Names,
    slices: &[Slice],
    ensures: Option<&str>,
) -> BTreeMap<usize, String> {
    let isa = func.isa;
    let loops = func.natural_loops();
    let has_join = func.labeled.iter().any(|&node| {
        func.predecessors
            .get(node)
            .is_some_and(|edges| edges.len() > 1)
    });
    if loops.is_empty() && !has_join {
        return BTreeMap::new();
    }
    let Some(schedule) = func.order(&loops) else {
        return BTreeMap::new();
    };
    let fixed = if loops.is_empty() {
        Vec::new()
    } else {
        analyze(func, initial.clone())
    };
    let address_inputs = address_dependencies(func);
    let writes: BTreeMap<_, BTreeSet<_>> = loops
        .iter()
        .map(|(&head, (_, body))| {
            let regs = body
                .iter()
                .flat_map(|&n| func.points[n].op.written_regs())
                .collect();
            (head, regs)
        })
        .collect();
    let mut context = Context {
        names,
        slices,
        opaque: BTreeSet::new(),
        prefixes: BTreeMap::new(),
        tails: BTreeMap::new(),
    };
    let mut states = vec![State::default(); func.points.len()];
    let mut facts = vec![BTreeSet::new(); func.points.len()];
    let mut loop_vars = BTreeMap::new();
    let mut head_invs = BTreeMap::<usize, HeadInv>::new();
    // Variables an invariant binds (`#: inv [v, ...]`): the checker's scope at another head has
    // only the signature's parameters, the entry registers and that invariant's own binders.
    let mut inv_binders = BTreeSet::<Var>::new();
    let mut annotations = BTreeMap::new();
    let supports_join = isa.target != Target::Thumb;
    for &node in &schedule.order {
        let point = &func.points[node];
        let label = func.labeled.contains(&node);
        let preds = &schedule.preds[node];
        let mut nonzero = BTreeSet::new();
        let mut state = if node == 0 {
            initial.clone()
        } else {
            let refined: Vec<_> = preds
                .iter()
                .map(|&p| {
                    let mut edge = Cow::Borrowed(&states[p]);
                    if let Some((reg, value)) =
                        edge.edge_constant_op(&func.points[p].op, p, node, isa)
                    {
                        edge.to_mut().regs.insert(reg, value);
                    }
                    edge
                })
                .collect();
            let incoming: Vec<_> = refined.iter().map(Cow::as_ref).collect();
            let mut merged = merge(incoming.iter().copied());
            merged.regs.retain(|_, e| {
                !e.vars().any(|v| {
                    loop_vars
                        .iter()
                        .any(|(h, w)| v == *w && !loops[h].1.contains(&node))
                })
            });
            for (count, &p) in preds.iter().enumerate() {
                let mut edge: BTreeSet<Var> = facts[p].clone();
                if let MachineOp::Branch {
                    op: op @ (CondOp::Eq | CondOp::Ne),
                    rs1,
                    rs2,
                    target: t,
                } = func.points[p].op
                    && isa.is_zero(rs2)
                    && t != p + 1
                    && (node == t) == (op == CondOp::Ne)
                    && let Some(v) = states[p].reg_for(rs1, isa).and_then(|e| e.as_var())
                    && slices.iter().any(|s| s.length == v)
                {
                    edge.insert(v);
                }
                if count == 0 {
                    nonzero = edge;
                } else {
                    nonzero.retain(|v| edge.contains(v));
                }
            }
            if supports_join && label && incoming.len() > 1 && !loops.contains_key(&node) {
                let (mut regs, mut vars, mut bounds) = join_relations(
                    node,
                    &point.op,
                    &address_inputs[node],
                    &incoming,
                    &merged,
                    isa,
                    &mut context,
                );
                let mut local = BTreeSet::new();
                for &reg in &address_inputs[node] {
                    if !isa.is_arch_reg(reg)
                        || regs.contains_key(&reg)
                        || merged.regs.contains_key(&reg)
                    {
                        continue;
                    }
                    let Some(slice) = context.slices.iter().find(|slice| {
                        incoming.iter().any(|state| {
                            state
                                .reg_for(reg, isa)
                                .is_some_and(|e| e.terms.get(&slice.base) == Some(&1))
                        })
                    }) else {
                        continue;
                    };
                    let (base, length, stride) = (slice.base, slice.length, slice.stride);
                    let offset = context.names.fresh("offset");
                    let name = context.names.name(offset).to_owned();
                    let Some(value) = Lin::var(base).add(&Lin::var(offset)) else {
                        continue;
                    };
                    bounds.push(format!(
                        "0 <= {name} <= {stride}*{}",
                        context.names.name(length)
                    ));
                    vars.push(name);
                    regs.insert(reg, value);
                    local.insert(reg);
                }
                let innermost = loops
                    .iter()
                    .filter(|(head, (_, body))| **head != node && body.contains(&node))
                    .min_by_key(|(_, (_, body))| body.len());
                if let Some((&head, (_, body))) = innermost
                    && let Some(inv) = head_invs.get(&head)
                    && let Some((path, exits)) = path_to_head(func, body, head, node)
                {
                    let mut renamed = BTreeMap::new();
                    let mut fresh = Vec::new();
                    for &param in &inv.params {
                        let old = context.names.name(param).to_owned();
                        let var = context.names.fresh(&format!("{old}_j"));
                        renamed.insert(old, context.names.name(var).to_owned());
                        fresh.push((param, var));
                    }
                    let pulled: Option<Registers> = inv
                        .regs
                        .iter()
                        .map(|(reg, value)| {
                            let (source, offset) = *path.get(reg)?;
                            let value = fresh
                                .iter()
                                .try_fold(value.clone(), |v, (p, f)| v.subst(*p, &Lin::var(*f)))?;
                            Some((source, value.add_const(-offset)?))
                        })
                        .collect();
                    let measure = fresh.iter().find(|(p, _)| *p == inv.measure);
                    if let (Some(pulled), Some(&(_, smaller))) = (pulled, measure)
                        && pulled.len() == inv.regs.len()
                    {
                        let join_value = |e: &Lin| {
                            e.terms
                                .iter()
                                .try_fold(Lin::konst(e.konst), |sum, (v, &c)| {
                                    let reg = Reg(u8::try_from(v.0).ok()?);
                                    sum.add(&pulled.get(&reg)?.scale(c)?)
                                })
                        };
                        let guards: Vec<String> = exits
                            .iter()
                            .flatten()
                            .filter_map(|exit| {
                                let (left, right) =
                                    (join_value(&exit.left)?, join_value(&exit.right)?);
                                let relation = if exit.continue_if_equal { "=" } else { "!=" };
                                Some(format!(
                                    "{} {relation} {}",
                                    left.display(context.names),
                                    right.display(context.names)
                                ))
                            })
                            .collect();
                        let guard = |bound: String| {
                            if guards.is_empty() {
                                bound
                            } else {
                                format!("({}) => ({bound})", guards.join(" && "))
                            }
                        };
                        let mut pulled_bounds: Vec<_> =
                            inv.bounds.iter().map(|b| rename(b, &renamed)).collect();
                        pulled_bounds.push(format!(
                            "{} + 1 <= {}",
                            context.names.name(smaller),
                            context.names.name(inv.measure)
                        ));
                        regs.retain(|reg, _| !pulled.contains_key(reg));
                        local.retain(|reg| !pulled.contains_key(reg));
                        regs.extend(pulled);
                        vars.extend(fresh.iter().map(|(_, f)| context.names.name(*f).to_owned()));
                        bounds.extend(pulled_bounds.into_iter().map(guard));
                    }
                }
                if let Some(exit) = ensures
                    && loops.iter().all(|(_, (_, body))| !body.contains(&node))
                    && let Some(reg) = path_to_ret(func, node)
                {
                    let var = context.names.fresh(&format!("result_j{node}"));
                    let name = context.names.name(var).to_owned();
                    regs.insert(reg, Lin::var(var));
                    local.remove(&reg);
                    vars.push(name.clone());
                    bounds.push(rename(exit, &BTreeMap::from([("result".to_owned(), name)])));
                }
                for &v in &nonzero {
                    bounds.insert(0, format!("1 <= {}", context.names.name(v)));
                }
                if !bounds.is_empty() && (isa.target != Target::Aarch64 || !regs.is_empty()) {
                    let params = if vars.is_empty() {
                        String::new()
                    } else {
                        format!(" [{}]", vars.join(", "))
                    };
                    let types = registers(&regs, context.names, isa);
                    let types = if types.is_empty() {
                        types
                    } else {
                        format!(" {types}")
                    };
                    annotations.insert(
                        point.line,
                        format!("\t#: join{params}{types} where {}\n", bounds.join(", ")),
                    );
                    regs.retain(|reg, _| !local.contains(reg));
                    merged.regs.extend(regs);
                }
            }
            merged
        };
        if let Some((latches, body)) = loops.get(&node) {
            let entry_before_filter = state.clone();
            let name = if annotations.is_empty() {
                "remaining".into()
            } else {
                format!("remaining{}", annotations.len())
            };
            let remaining = context.names.fresh(&name);
            let name = context.names.name(remaining).to_owned();
            let mut iteration = BTreeMap::<usize, State>::new();
            for &i in schedule.order.iter().filter(|i| body.contains(i)) {
                let mut local = if i == node {
                    State {
                        regs: isa
                            .arch_regs()
                            .filter(|r| !isa.is_zero(*r))
                            .map(|r| (r, Lin::var(Var(u32::from(r.0)))))
                            .collect(),
                        words: BTreeMap::new(),
                    }
                } else {
                    merge(schedule.preds[i].iter().filter_map(|p| iteration.get(p)))
                };
                if i != node
                    && let Some(changed) = writes.get(&i)
                {
                    local.regs.retain(|r, _| !changed.contains(r));
                    local.words.clear();
                }
                // The remaining-count recurrence uses the pre-branch state.
                if !latches.contains(&i) {
                    local.step_point(&func.points[i], isa, Some(Var(u32::MAX - 1 - i as u32)));
                }
                iteration.insert(i, local);
            }
            let proposals: Vec<_> = latches
                .iter()
                .map(|&latch| {
                    guards_for_latch(func, body, node, latch)
                        .into_iter()
                        .flat_map(|(test, guard)| {
                            [false, true]
                                .into_iter()
                                .map(move |shared_ordered_measure| {
                                    (test, guard, shared_ordered_measure)
                                })
                        })
                        .filter_map(|(test, guard, shared_ordered_measure)| {
                            candidate(
                                func,
                                body,
                                guard,
                                &state,
                                Iteration {
                                    predicate: iteration.get(&test)?,
                                    latch: iteration.get(&latch)?,
                                    predicate_at_latch: test == latch,
                                    shared_ordered_measure,
                                },
                                remaining,
                                &context,
                            )
                        })
                        .collect::<Vec<_>>()
                })
                .collect();
            let result = proposals
                .into_iter()
                .flatten()
                .find(|(regs, _)| {
                    latches.len() == 1
                        || latches.iter().all(|latch| {
                            iteration.get(latch).is_some_and(|state| {
                                decreases_on_latch(regs, state, remaining, isa)
                            })
                        })
                })
                .or_else(|| {
                    window(
                        func,
                        body,
                        node,
                        latches,
                        &iteration,
                        &schedule.preds,
                        &state,
                        remaining,
                        &context,
                    )
                });
            state.regs.retain(|r, expr| {
                fixed[node]
                    .as_ref()
                    .is_some_and(|header| header.regs.get(r) == Some(expr))
            });
            state.words.clear();
            // Two indices that close in on each other: `lo < hi` keeps the loop going.
            let mut params = vec![name.clone()];
            let mut param_vars = vec![remaining];
            let result = result.or_else(|| {
                let (low, high) = interval_guard(func, body)?;
                let [slice] = context.slices else {
                    return None;
                };
                let (length, base) = (slice.length, slice.base);
                let _ = base;
                let start = context.names.fresh("low");
                let start_name = context.names.name(start).to_owned();
                params.push(start_name.clone());
                param_vars.push(start);
                let length = context.names.name(length).to_owned();
                Some((
                    BTreeMap::from([
                        (low, Lin::var(start)),
                        (high, Lin::var(start).add(&Lin::var(remaining))?),
                    ]),
                    vec![
                        format!("0 <= {start_name}"),
                        format!("0 <= {name}"),
                        format!("{start_name} + {name} <= {length}"),
                    ],
                ))
            });
            if label && let Some((mut regs, mut bounds)) = result {
                let mut measure_expr = name.clone();
                if isa.target == Target::Thumb {
                    if let Some(new_measure) = thumb_reparameterize_positive(
                        &mut regs,
                        &mut bounds,
                        &mut params,
                        remaining,
                        context.names,
                    ) {
                        measure_expr = new_measure;
                    }
                    // Thumb's checker drops registers not explicitly listed in `#: inv`.
                    // Retain loop-invariant registers and give written non-affine registers
                    // (such as accumulators) fresh loop variables.
                    let written = &writes[&node];
                    for (&r, expr) in &entry_before_filter.regs {
                        if !isa.is_arch_reg(r)
                            || r == isa.sp_reg
                            || regs.contains_key(&r)
                            || expr.vars().any(|v| context.hidden(v))
                        {
                            continue;
                        }
                        // a value named by another invariant's binder is out of scope here: the
                        // register gets a binder of its own (it holds, the loop leaves it alone)
                        if !written.contains(&r) && !expr.vars().any(|v| inv_binders.contains(&v)) {
                            regs.insert(r, expr.clone());
                        } else {
                            let v = context.names.fresh(&format!("v{}_{}", node, r.0));
                            let vname = context.names.name(v).to_owned();
                            params.push(vname);
                            param_vars.push(v);
                            regs.insert(r, Lin::var(v));
                        }
                    }
                }
                inv_binders.extend(param_vars.iter().copied());
                annotations.insert(
                    point.line,
                    format!(
                        "\t#: inv [{}] {} where {} decreases {measure_expr}\n",
                        params.join(", "),
                        registers(&regs, context.names, isa),
                        bounds.join(", ")
                    ),
                );
                loop_vars.insert(node, remaining);
                head_invs.insert(
                    node,
                    HeadInv {
                        params: param_vars,
                        regs: regs.clone(),
                        bounds,
                        measure: remaining,
                    },
                );
                state.regs.extend(regs);
            } else if label && isa.target == Target::Thumb {
                // No measure found: an invariant without `decreases`. The checker accepts it
                // only in a `partial` function (one that may run forever, such as a polling
                // loop or `while (1);`), which the compiler marks as such.
                let written = &writes[&node];
                let mut regs = Registers::new();
                let mut params = Vec::new();
                for (&r, expr) in &entry_before_filter.regs {
                    if !isa.is_arch_reg(r)
                        || r == isa.sp_reg
                        || expr.vars().any(|v| context.hidden(v))
                    {
                        continue;
                    }
                    if !written.contains(&r) && !expr.vars().any(|v| inv_binders.contains(&v)) {
                        regs.insert(r, expr.clone());
                    } else {
                        let v = context.names.fresh(&format!("v{}_{}", node, r.0));
                        params.push(context.names.name(v).to_owned());
                        inv_binders.insert(v);
                        regs.insert(r, Lin::var(v));
                    }
                }
                annotations.insert(
                    point.line,
                    format!(
                        "\t#: inv [{}] {}\n",
                        params.join(", "),
                        registers(&regs, context.names, isa)
                    ),
                );
                state.regs.extend(regs);
            }
        }
        let opaque = point
            .op
            .low_bit_mask()
            .then(|| context.names.fresh(&format!("opaque{node}")));
        state.step_point(point, isa, opaque);
        if let Some(opaque) = opaque {
            context.opaque.insert(opaque);
        }
        facts[node] = nonzero;
        states[node] = state;
    }
    annotations
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn guarded_unconditional_latch_generates_checked_ranking() {
        let source = r#"#: fn countdown [n] in a0: u64(n) out a0: int
.type countdown, @function
countdown:
    beq a0, zero, .Ldone
.Lloop:
    addi a0, a0, -1
    beq a0, zero, .Ldone
    j .Lloop
.Ldone:
    ret
.size countdown, .-countdown
"#;
        let parsed = nocompiler_typed::rv64::asm::parse(source).unwrap();
        let mut names = Names::default();
        let n = names.fresh("n");
        let mut initial = crate::flow::entry();
        initial.regs.insert(Reg(10), Lin::var(n));
        let annotations = annotate(&parsed.funcs[0], &initial, &mut names, &[]);
        assert!(
            annotations
                .values()
                .any(|line| line.contains("decreases remaining"))
        );
        let generated = source
            .lines()
            .enumerate()
            .map(|(line, text)| {
                let annotation = annotations
                    .get(&(line + 1))
                    .map(String::as_str)
                    .unwrap_or("");
                format!("{annotation}{text}\n")
            })
            .collect::<String>();
        let program = nocompiler_typed::rv64::asm::parse(&generated).unwrap();
        let (_, report) = nocompiler_typed::rv64::check::check_program(&program, false);
        assert!(report.ok(), "{report:?}");
    }

    #[test]
    fn shared_ranking_for_back_edges_with_different_steps() {
        let source = r#"#: fn scan [n] in a0: u64(n) where n <= 1000 out a0: int
.type scan, @function
scan:
    li a1, 0
    li a3, 0
    beq a0, zero, .Ldone
.Lloop:
    beq a2, zero, .Lslow
    addi a1, a1, 2
    addi a3, a3, 2
    bltu a1, a0, .Lloop
    j .Ldone
.Lslow:
    addi a1, a1, 1
    bltu a1, a0, .Lloop
.Ldone:
    ret
.size scan, .-scan
"#;
        let parsed = nocompiler_typed::rv64::asm::parse(source).unwrap();
        let mut names = Names::default();
        let n = names.fresh("n");
        let mut initial = crate::flow::entry();
        initial.regs.insert(Reg(10), Lin::var(n));
        let annotations = annotate(&parsed.funcs[0], &initial, &mut names, &[]);
        assert!(
            annotations
                .values()
                .any(|line| line.contains("decreases remaining") && !line.contains("a3:"))
        );
        let generated = source
            .lines()
            .enumerate()
            .map(|(line, text)| {
                let annotation = annotations
                    .get(&(line + 1))
                    .map(String::as_str)
                    .unwrap_or("");
                format!("{annotation}{text}\n")
            })
            .collect::<String>();
        let instrumented = nocompiler_typed::rv64::asm::parse(&generated).unwrap();
        let (_, report) = nocompiler_typed::rv64::check::check_program(&instrumented, false);
        assert!(report.ok(), "{report:?}");
    }

    #[test]
    fn acyclic_join_tracks_address_through_copy() {
        let source = r#"#: fn read [p] in a0: int(p) borrow p |-> bytes[16] ro where 8 | p out a0: int
.type read, @function
read:
    beq a1, zero, .Lsecond
    j .Ljoin
.Lsecond:
    addi a0, a0, 8
.Ljoin:
    mv a3, a0
    ld a0, 0(a3)
    ret
.size read, .-read
"#;
        let parsed = nocompiler_typed::rv64::asm::parse(source).unwrap();
        let mut names = Names::default();
        let p = names.fresh("p");
        let mut initial = crate::flow::entry();
        initial.regs.insert(Reg(10), Lin::var(p));
        let annotations = annotate(&parsed.funcs[0], &initial, &mut names, &[]);
        let copy_line = source
            .lines()
            .position(|line| line.contains("mv a3, a0"))
            .unwrap()
            + 1;
        assert!(annotations[&copy_line].contains("#: join"));
        let generated = source
            .lines()
            .enumerate()
            .map(|(line, text)| {
                let annotation = annotations
                    .get(&(line + 1))
                    .map(String::as_str)
                    .unwrap_or("");
                format!("{annotation}{text}\n")
            })
            .collect::<String>();
        let instrumented = nocompiler_typed::rv64::asm::parse(&generated).unwrap();
        let (_, report) = nocompiler_typed::rv64::check::check_program(&instrumented, false);
        assert!(report.ok(), "{report:?}");
    }

    #[test]
    fn a64_join_emits_ensures_on_return_path() {
        let source = r#"#! target aarch64
#: fn choose [x] in x0: u64(x) out x0: int(r) where 0 <= r <= 1 stack 0
.type choose, @function
choose:
    cbz x0, .Lzero
    mov x0, #1
    b .Ljoin
.Lzero:
    mov x0, #0
.Ljoin:
    ret
.size choose, .-choose
"#;
        let parsed = nocompiler_typed::a64::parse::parse(source).unwrap();
        let mut names = Names::default();
        let x = names.fresh("x");
        let mut initial = State::default();
        initial.regs.insert(Reg(0), Lin::var(x));
        let annotations = annotate_with(
            &MachineFunc::from_a64(&parsed.funcs[0]),
            &initial,
            &mut names,
            &[],
            Some("0 <= result <= 1"),
        );
        assert!(
            annotations
                .values()
                .any(|line| line.contains("#: join") && line.contains("0 <= res")),
            "{annotations:?}"
        );
        let generated = source
            .lines()
            .enumerate()
            .map(|(line, text)| {
                let annotation = annotations
                    .get(&(line + 1))
                    .map(String::as_str)
                    .unwrap_or("");
                format!("{annotation}{text}\n")
            })
            .collect::<String>();
        let instrumented = nocompiler_typed::a64::parse::parse(&generated).unwrap();
        let report = nocompiler_typed::a64::check::check_program_loops(&instrumented, None, true);
        assert!(
            report.ok(),
            "{:?}\n{generated}",
            report
                .funcs
                .iter()
                .filter_map(|f| f.error.as_ref())
                .collect::<Vec<_>>()
        );
    }
}
