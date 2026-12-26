//! Loops, affine recurrences, trip counts and unsigned value ranges over
//! structured LLVM IR.
//!
//! This replaces reading ScalarEvolution's text report. The analysis works on
//! the SSA values, blocks and branches read through the LLVM C API. Every
//! result is a candidate: the RV64 checker validates the annotations it yields.
use crate::{
    contract_ir::{Expr, Input},
    llvm_ir::{Function, Instruction, Operand, Predicate, Type},
};
use std::collections::{BTreeMap, BTreeSet};

type Id = usize;

/// The value `start + step * k` on iteration `k` of the loop at `header`.
/// A value with no header is the same on every iteration of every loop.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Recurrence {
    pub header: Option<Id>,
    pub start: Expr,
    pub step: i128,
}

impl Recurrence {
    fn invariant(start: Expr) -> Self {
        Self {
            header: None,
            start,
            step: 0,
        }
    }
    fn combine(&self, other: &Self, scale: i128) -> Option<Self> {
        let header = match (self.header, other.header) {
            (Some(a), Some(b)) if a != b => return None,
            (a, b) => a.or(b),
        };
        let step = self.step.checked_add(other.step.checked_mul(scale)?)?;
        Some(Self {
            header: header.filter(|_| step != 0),
            start: self.start.add(&other.start, scale)?,
            step,
        })
    }
    fn scale(&self, factor: i128) -> Option<Self> {
        let step = self.step.checked_mul(factor)?;
        Some(Self {
            header: self.header.filter(|_| step != 0),
            start: self.start.scale(factor)?,
            step,
        })
    }
    fn constant(&self) -> Option<i128> {
        (self.header.is_none() && self.start.terms.is_empty()).then_some(self.start.constant)
    }
}

pub struct Loop {
    pub header: Id,
    pub header_name: String,
    /// Back edges taken before the loop exits, in terms of the parameters.
    pub backedges: Option<Expr>,
    /// An upper bound on the back edges: the count of an exit test that every back edge
    /// passes. Other exits only leave earlier (a search that stops at a match).
    pub backedge_bound: Option<Expr>,
}

pub struct Analysis {
    pub loops: Vec<Loop>,
    pub values: BTreeMap<Id, Recurrence>,
}

struct Graph {
    index: BTreeMap<Id, usize>,
    successors: Vec<Vec<usize>>,
    predecessors: Vec<Vec<usize>>,
    order: Vec<usize>,
    dominators: Vec<BTreeSet<usize>>,
}

impl Graph {
    fn new(function: &Function) -> Option<Self> {
        let index: BTreeMap<_, _> = function
            .blocks
            .iter()
            .enumerate()
            .map(|(i, block)| (block.id, i))
            .collect();
        let size = function.blocks.len();
        let mut successors = vec![vec![]; size];
        let mut predecessors = vec![vec![]; size];
        for (from, block) in function.blocks.iter().enumerate() {
            for to in &block.successors {
                let to = *index.get(to)?;
                if !successors[from].contains(&to) {
                    successors[from].push(to);
                    predecessors[to].push(from);
                }
            }
        }
        // Reverse postorder from the entry block.
        let mut order = vec![];
        let mut seen = vec![false; size];
        let mut stack = vec![(0usize, 0usize)];
        if size > 0 {
            seen[0] = true;
        }
        while let Some((node, next)) = stack.pop() {
            if let Some(&to) = successors[node].get(next) {
                stack.push((node, next + 1));
                if !seen[to] {
                    seen[to] = true;
                    stack.push((to, 0));
                }
            } else {
                order.push(node);
            }
        }
        order.reverse();
        let all: BTreeSet<_> = order.iter().copied().collect();
        let mut dominators = vec![all.clone(); size];
        if size > 0 {
            dominators[0] = BTreeSet::from([0]);
        }
        let mut changed = true;
        while changed {
            changed = false;
            for &node in order.iter().skip(1) {
                let mut next = predecessors[node]
                    .iter()
                    .filter(|p| all.contains(p))
                    .map(|&p| dominators[p].clone())
                    .reduce(|a, b| a.intersection(&b).copied().collect())
                    .unwrap_or_default();
                next.insert(node);
                if next != dominators[node] {
                    dominators[node] = next;
                    changed = true;
                }
            }
        }
        Some(Self {
            index,
            successors,
            predecessors,
            order,
            dominators,
        })
    }

    fn dominates(&self, a: usize, b: usize) -> bool {
        self.dominators[b].contains(&a)
    }

    /// Natural loops, merged by header.
    fn loops(&self) -> BTreeMap<usize, (BTreeSet<usize>, BTreeSet<usize>)> {
        let mut loops = BTreeMap::<usize, (BTreeSet<usize>, BTreeSet<usize>)>::new();
        for &from in &self.order {
            for &head in &self.successors[from] {
                if !self.dominates(head, from) {
                    continue;
                }
                let (body, latches) = loops.entry(head).or_default();
                latches.insert(from);
                body.insert(head);
                let mut todo = vec![from];
                while let Some(node) = todo.pop() {
                    if body.insert(node) {
                        todo.extend(self.predecessors[node].iter().copied());
                    }
                }
            }
        }
        loops
    }
}

fn definitions(function: &Function) -> BTreeMap<Id, &Instruction> {
    let mut map = BTreeMap::new();
    for instruction in function.blocks.iter().flat_map(|b| &b.instructions) {
        let id = match *instruction {
            Instruction::Phi(id, ..)
            | Instruction::Add(id, ..)
            | Instruction::Sub(id, ..)
            | Instruction::Mul(id, ..)
            | Instruction::Shift(id, ..)
            | Instruction::LogicalShiftRight(id, ..)
            | Instruction::And(id, ..)
            | Instruction::UnsignedRemainder(id, ..)
            | Instruction::ZeroExtend(id, ..)
            | Instruction::Select(id, ..)
            | Instruction::Conjunction(id, ..)
            | Instruction::Compare(id, ..)
            | Instruction::Load(id, _)
            | Instruction::Alloca(id) => id,
            Instruction::Address { id, .. } => id,
            Instruction::Return(_) | Instruction::Store(..) | Instruction::Clobber => continue,
        };
        map.insert(id, instruction);
    }
    map
}

/// The constant `c` with `value = phi + c`, following additions of constants.
fn offset_from(
    defs: &BTreeMap<Id, &Instruction>,
    value: Operand,
    phi: Id,
    depth: u8,
) -> Option<i128> {
    let Operand::Value(id) = value else {
        return None;
    };
    if id == phi {
        return Some(0);
    }
    if depth == 0 {
        return None;
    }
    match **defs.get(&id)? {
        Instruction::Add(_, a, Operand::Constant(c))
        | Instruction::Add(_, Operand::Constant(c), a) => {
            offset_from(defs, a, phi, depth - 1)?.checked_add(c)
        }
        Instruction::Sub(_, a, Operand::Constant(c)) => {
            offset_from(defs, a, phi, depth - 1)?.checked_sub(c)
        }
        Instruction::Address {
            base,
            constant,
            ref indices,
            ..
        } if indices.is_empty() => offset_from(defs, base, phi, depth - 1)?.checked_add(constant),
        _ => None,
    }
}

pub fn analyze(function: &Function) -> Option<Analysis> {
    let graph = Graph::new(function)?;
    let defs = definitions(function);
    let natural = graph.loops();
    let mut values: BTreeMap<Id, Recurrence> = function
        .parameters
        .iter()
        .enumerate()
        .filter(|(_, p)| matches!(p.ty, Type::Word | Type::Pointer))
        .map(|(i, p)| (p.id, Recurrence::invariant(Expr::input(Input::Value(i)))))
        .collect();
    for &node in &graph.order {
        let block = &function.blocks[node];
        for instruction in &block.instructions {
            let resolve = |values: &BTreeMap<Id, Recurrence>, operand| match operand {
                Operand::Constant(c) => Some(Recurrence::invariant(Expr::constant(c))),
                Operand::Value(id) => values.get(&id).cloned(),
            };
            let result = match *instruction {
                Instruction::Phi(id, _, ref incoming) => {
                    let value = if let Some((body, latches)) = natural.get(&node) {
                        // A loop header: entry values must agree, and every
                        // latch must advance the phi by the same constant.
                        let mut start = None;
                        let mut step = None;
                        let mut valid = true;
                        for &(operand, from) in incoming {
                            let Some(&from) = graph.index.get(&from) else {
                                valid = false;
                                break;
                            };
                            if body.contains(&from) {
                                let advance = latches
                                    .contains(&from)
                                    .then(|| offset_from(&defs, operand, id, 8))
                                    .flatten();
                                valid &= advance.is_some()
                                    && step.replace(advance).is_none_or(|prior| prior == advance);
                            } else {
                                let entry =
                                    resolve(&values, operand).filter(|r| r.header.is_none());
                                valid &= entry.is_some()
                                    && start
                                        .replace(entry.clone())
                                        .is_none_or(|prior| prior == entry);
                            }
                        }
                        match (valid, start.flatten(), step.flatten()) {
                            (true, Some(start), Some(step)) => Some(Recurrence {
                                header: (step != 0).then_some(block.id),
                                start: start.start,
                                step,
                            }),
                            _ => None,
                        }
                    } else {
                        let mut incoming = incoming.iter().map(|&(op, _)| resolve(&values, op));
                        incoming
                            .next()
                            .flatten()
                            .filter(|first| incoming.all(|value| value.as_ref() == Some(first)))
                    };
                    Some((id, value))
                }
                Instruction::Add(id, a, b) => Some((
                    id,
                    resolve(&values, a)
                        .zip(resolve(&values, b))
                        .and_then(|(a, b)| a.combine(&b, 1)),
                )),
                Instruction::Sub(id, a, b) => Some((
                    id,
                    resolve(&values, a)
                        .zip(resolve(&values, b))
                        .and_then(|(a, b)| a.combine(&b, -1)),
                )),
                Instruction::Mul(id, a, b) => Some((
                    id,
                    resolve(&values, a)
                        .zip(resolve(&values, b))
                        .and_then(|(a, b)| match (a.constant(), b.constant()) {
                            (Some(c), _) => b.scale(c),
                            (_, Some(c)) => a.scale(c),
                            _ => None,
                        }),
                )),
                Instruction::Shift(id, a, Operand::Constant(c)) if (0..63).contains(&c) => {
                    Some((id, resolve(&values, a).and_then(|a| a.scale(1 << c))))
                }
                Instruction::Address {
                    id,
                    base,
                    constant,
                    ref indices,
                } => Some((
                    id,
                    indices.iter().try_fold(
                        resolve(&values, base)?
                            .combine(&Recurrence::invariant(Expr::constant(constant)), 1)?,
                        |sum, &(index, scale)| sum.combine(&resolve(&values, index)?, scale),
                    ),
                )),
                _ => None,
            };
            if let Some((id, Some(value))) = result {
                values.insert(id, value);
            }
        }
    }
    let loops = natural
        .iter()
        .map(|(&head, (body, latches))| Loop {
            header: function.blocks[head].id,
            header_name: function.blocks[head].name.clone(),
            backedges: backedge_count(function, &graph, &defs, &values, head, body, latches),
            backedge_bound: backedge_bound(function, &graph, &defs, &values, head, body, latches),
        })
        .collect();
    Some(Analysis { loops, values })
}

/// The number of back edges taken, from the single exit test of the loop.
fn backedge_count(
    function: &Function,
    graph: &Graph,
    defs: &BTreeMap<Id, &Instruction>,
    values: &BTreeMap<Id, Recurrence>,
    head: usize,
    body: &BTreeSet<usize>,
    latches: &BTreeSet<usize>,
) -> Option<Expr> {
    let mut exits = body
        .iter()
        .filter(|&&b| graph.successors[b].iter().any(|s| !body.contains(s)));
    let exit = *exits.next()?;
    if exits.next().is_some() {
        return None;
    }
    exit_count(
        function, graph, defs, values, head, body, latches, exit, false,
    )
}

/// The least count over the exit tests that every back edge passes.
fn backedge_bound(
    function: &Function,
    graph: &Graph,
    defs: &BTreeMap<Id, &Instruction>,
    values: &BTreeMap<Id, Recurrence>,
    head: usize,
    body: &BTreeSet<usize>,
    latches: &BTreeSet<usize>,
) -> Option<Expr> {
    body.iter()
        .filter(|&&b| graph.successors[b].iter().any(|s| !body.contains(s)))
        .find_map(|&exit| {
            exit_count(
                function, graph, defs, values, head, body, latches, exit, true,
            )
        })
}

/// The back edges taken until the test at `exit` fails, when it dominates every latch.
#[allow(clippy::too_many_arguments)]
fn exit_count(
    function: &Function,
    graph: &Graph,
    defs: &BTreeMap<Id, &Instruction>,
    values: &BTreeMap<Id, Recurrence>,
    head: usize,
    body: &BTreeSet<usize>,
    latches: &BTreeSet<usize>,
    exit: usize,
    bound_only: bool,
) -> Option<Expr> {
    if !latches.iter().all(|&l| graph.dominates(exit, l)) {
        return None;
    }
    let branch = function.blocks[exit].branch.as_ref()?;
    let inside = |id| graph.index.get(&id).is_some_and(|b| body.contains(b));
    // The predicate under which the loop continues. When it continues only while two
    // conditions both hold, either one's count bounds the back edges.
    let (predicate, a, b, stays_on_true) = match **defs.get(&branch.condition)? {
        Instruction::Compare(_, predicate, a, b) => (predicate, a, b, inside(branch.if_true)),
        Instruction::Conjunction(_, left, right)
            if bound_only && inside(branch.if_true) && !inside(branch.if_false) =>
        {
            return [left, right].into_iter().find_map(|operand| {
                let Operand::Value(id) = operand else {
                    return None;
                };
                let Instruction::Compare(_, predicate, a, b) = **defs.get(&id)? else {
                    return None;
                };
                counter_count(function, values, head, predicate, a, b)
            });
        }
        _ => return None,
    };
    let stay = match (
        stays_on_true,
        inside(branch.if_true) != inside(branch.if_false),
    ) {
        (true, true) => predicate,
        (false, true) => predicate.negate(),
        _ => return None,
    };
    counter_count(function, values, head, stay, a, b)
}

/// The back edges taken while `a stay b` holds, for a counter against an invariant bound.
fn counter_count(
    function: &Function,
    values: &BTreeMap<Id, Recurrence>,
    head: usize,
    stay: Predicate,
    a: Operand,
    b: Operand,
) -> Option<Expr> {
    let resolve = |operand| match operand {
        Operand::Constant(c) => Some(Recurrence::invariant(Expr::constant(c))),
        Operand::Value(id) => values.get(&id).cloned(),
    };
    let header = function.blocks[head].id;
    let (a, b) = (resolve(a)?, resolve(b)?);
    let (counter, bound, stay) = if a.header == Some(header) && b.header.is_none() {
        (a, b, stay)
    } else if b.header == Some(header) && a.header.is_none() {
        (b, a, stay.swap())
    } else {
        return None;
    };
    // The loop leaves on the first iteration k where `start + step*k` fails `stay`.
    let (distance, step, inclusive) = match stay {
        Predicate::Ne | Predicate::Ult | Predicate::Slt if counter.step > 0 => {
            (bound.start.add(&counter.start, -1)?, counter.step, false)
        }
        Predicate::Ule | Predicate::Sle if counter.step == 1 => {
            (bound.start.add(&counter.start, -1)?, 1, true)
        }
        Predicate::Ne | Predicate::Ugt | Predicate::Sgt if counter.step < 0 => {
            (counter.start.add(&bound.start, -1)?, -counter.step, false)
        }
        Predicate::Uge | Predicate::Sge if counter.step == -1 => {
            (counter.start.add(&bound.start, -1)?, 1, true)
        }
        _ => return None,
    };
    if distance.constant % step != 0 || distance.terms.values().any(|c| c % step != 0) {
        return None;
    }
    let mut count = distance.scale(1)?;
    count.constant /= step;
    for coefficient in count.terms.values_mut() {
        *coefficient /= step;
    }
    if inclusive {
        count.constant = count.constant.checked_add(1)?;
    }
    (count.constant >= 0 || !count.terms.is_empty()).then_some(count)
}

/// Unsigned bounds `[lower, upper)` on every value the function returns.
#[cfg(test)]
pub fn return_range(function: &Function) -> Option<(u64, u64)> {
    return_range_for(function, 64)
}

/// Unsigned bounds `[lower, upper)` on every value the function returns, for a `word_bits`-bit word.
pub fn return_range_for(function: &Function, word_bits: u8) -> Option<(u64, u64)> {
    if function.result != Type::Word {
        return None;
    }
    let word_bits_u32 = u32::from(word_bits);
    let full: (u128, u128) = (0, 1u128 << word_bits_u32);
    let defs = definitions(function);
    let mut ranges = BTreeMap::<Id, (u128, u128)>::new();
    let mask = full.1 - 1;
    let unsigned = |c: i128| (c as u128) & mask;
    let hull = |a: (u128, u128), b: (u128, u128)| (a.0.min(b.0), a.1.max(b.1));
    // Phis can depend on later blocks; a few passes reach the values used here.
    for _ in 0..4 {
        let mut changed = false;
        for (&id, instruction) in &defs {
            let range = |ranges: &BTreeMap<Id, (u128, u128)>, operand| match operand {
                Operand::Constant(c) => Some((unsigned(c), unsigned(c) + 1)),
                Operand::Value(id) => ranges.get(&id).copied(),
            };
            let value = match **instruction {
                Instruction::ZeroExtend(_, bits) if bits < word_bits_u32 => {
                    Some((0, 1u128 << bits))
                }
                Instruction::And(_, a, b) => {
                    let (a, b) = (range(&ranges, a), range(&ranges, b));
                    a.or(b).map(|_| {
                        let upper = a.unwrap_or(full).1.min(b.unwrap_or(full).1);
                        (0, upper)
                    })
                }
                Instruction::UnsignedRemainder(_, a, Operand::Constant(c)) if c > 0 => {
                    let upper = range(&ranges, a).unwrap_or(full).1.min(unsigned(c));
                    Some((0, upper))
                }
                Instruction::LogicalShiftRight(_, a, Operand::Constant(c))
                    if (1..i128::from(word_bits)).contains(&c) =>
                {
                    let upper = range(&ranges, a).unwrap_or(full).1;
                    Some((0, upper.div_ceil(1 << c)))
                }
                Instruction::Add(_, a, b) => range(&ranges, a)
                    .zip(range(&ranges, b))
                    .map(|(a, b)| (a.0 + b.0, a.1 + b.1 - 1))
                    .filter(|r| r.1 <= full.1),
                Instruction::Select(_, a, b) => range(&ranges, a)
                    .zip(range(&ranges, b))
                    .map(|(a, b)| hull(a, b)),
                Instruction::Phi(_, Type::Word, ref incoming) => incoming
                    .iter()
                    .map(|&(op, _)| range(&ranges, op))
                    .reduce(|a, b| a.zip(b).map(|(a, b)| hull(a, b)))
                    .flatten(),
                _ => None,
            };
            if let Some(value) = value
                && ranges.insert(id, value) != Some(value)
            {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let (lower, upper) = function
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter_map(|i| match *i {
            Instruction::Return(value) => Some(match value {
                Operand::Constant(c) => Some((unsigned(c), unsigned(c) + 1)),
                Operand::Value(id) => ranges.get(&id).copied(),
            }),
            _ => None,
        })
        .reduce(|a, b| a.zip(b).map(|(a, b)| hull(a, b)))??;
    (lower < upper && upper < full.1)
        .then(|| Some((u64::try_from(lower).ok()?, u64::try_from(upper).ok()?)))
        .flatten()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::llvm_ir::{Block, Branch, Parameter};

    fn parameter(id: Id, ty: Type) -> Parameter {
        Parameter {
            id,
            name: String::new(),
            ty,
            extended: None,
            read_only: false,
            region: None,
        }
    }

    /// `for (i = 0; i != n; ++i) p[i]` with the exit test in the latch.
    fn counted_loop(predicate: Predicate, step: i128) -> Function {
        let (p, n, i, next, address, test) = (1, 2, 10, 11, 12, 13);
        let (entry, body, exit) = (100, 101, 102);
        Function {
            parameters: vec![parameter(p, Type::Pointer), parameter(n, Type::Word)],
            result: Type::Void,
            direct_register_abi: true,
            hidden_result: false,
            blocks: vec![
                Block {
                    id: entry,
                    name: "entry".into(),
                    successors: vec![body],
                    branch: None,
                    instructions: vec![],
                },
                Block {
                    id: body,
                    name: "body".into(),
                    successors: vec![exit, body],
                    branch: Some(Branch {
                        condition: test,
                        if_true: exit,
                        if_false: body,
                    }),
                    instructions: vec![
                        Instruction::Phi(
                            i,
                            Type::Word,
                            vec![(Operand::Constant(0), entry), (Operand::Value(next), body)],
                        ),
                        Instruction::Address {
                            id: address,
                            base: Operand::Value(p),
                            constant: 0,
                            indices: vec![(Operand::Value(i), 8)],
                        },
                        Instruction::Add(next, Operand::Value(i), Operand::Constant(step)),
                        Instruction::Compare(
                            test,
                            predicate,
                            Operand::Value(next),
                            Operand::Value(n),
                        ),
                    ],
                },
                Block {
                    id: exit,
                    name: "exit".into(),
                    successors: vec![],
                    branch: None,
                    instructions: vec![Instruction::Return(Operand::Constant(0))],
                },
            ],
            memory_accesses: vec![],
            value_names: BTreeMap::new(),
        }
    }

    #[test]
    fn counted_loop_has_recurrences_and_trip_count() {
        let analysis = analyze(&counted_loop(Predicate::Eq, 1)).unwrap();
        assert_eq!(analysis.loops.len(), 1);
        let expected = Expr::input(Input::Value(1))
            .add(&Expr::constant(-1), 1)
            .unwrap();
        assert_eq!(analysis.loops[0].backedges, Some(expected));
        assert_eq!(analysis.loops[0].header_name, "body");
        let address = &analysis.values[&12];
        assert_eq!(address.header, Some(101));
        assert_eq!(address.start, Expr::input(Input::Value(0)));
        assert_eq!(address.step, 8);
    }

    #[test]
    fn unsupported_exit_tests_have_no_trip_count() {
        // Leaving while `i + 1 < n` continues `i + 1 >= n`, which a counter does not end;
        // a zero step does not count.
        for (predicate, step) in [(Predicate::Ult, 1), (Predicate::Eq, 0)] {
            let analysis = analyze(&counted_loop(predicate, step)).unwrap();
            assert_eq!(analysis.loops[0].backedges, None, "{predicate:?} {step}");
        }
    }

    #[test]
    fn returned_masks_and_extensions_are_bounded() {
        let mut function = counted_loop(Predicate::Eq, 1);
        function.result = Type::Word;
        function.blocks[2].instructions = vec![
            Instruction::And(20, Operand::Value(2), Operand::Constant(7)),
            Instruction::Return(Operand::Value(20)),
        ];
        assert_eq!(return_range(&function), Some((0, 8)));
        function.blocks[2].instructions = vec![
            Instruction::ZeroExtend(21, 32),
            Instruction::Return(Operand::Value(21)),
        ];
        assert_eq!(return_range(&function), Some((0, 1 << 32)));
        function.blocks[2].instructions = vec![Instruction::Return(Operand::Value(2))];
        assert_eq!(return_range(&function), None);
    }
}
