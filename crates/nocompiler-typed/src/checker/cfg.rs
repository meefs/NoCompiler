//! Static control flow shared by the checkers and annotation inference, over instruction
//! indices: each ISA gives the successors (`rv64::cfg` for RV64 `asm::Func`; AArch64 and Thumb
//! pass theirs as closures).
use std::collections::{BTreeMap, BTreeSet};

/// Reachable control flow and dominator back edges, in reverse postorder.
pub struct ControlFlow {
    pub successors: Vec<Vec<usize>>,
    pub predecessors: Vec<Vec<usize>>,
    pub reverse_postorder: Vec<usize>,
    pub back_edges: Vec<(usize, usize)>,
}

impl ControlFlow {
    /// Analyse an already range-checked instruction-index graph.
    pub(crate) fn from_successors(succ: Vec<Vec<usize>>) -> Self {
        let n = succ.len();
        if n == 0 {
            return Self {
                successors: succ,
                predecessors: vec![],
                reverse_postorder: vec![],
                back_edges: vec![],
            };
        }
        // reverse postorder from the entry
        let mut post = Vec::new();
        let mut seen = vec![false; n];
        let mut stack = vec![(0, 0)];
        seen[0] = true;
        while let Some((u, k)) = stack.pop() {
            if k < succ[u].len() {
                stack.push((u, k + 1));
                let v = succ[u][k];
                if !seen[v] {
                    seen[v] = true;
                    stack.push((v, 0));
                }
            } else {
                post.push(u);
            }
        }
        let rpo: Vec<usize> = post.iter().rev().copied().collect();
        let mut num = vec![usize::MAX; n];
        for (i, u) in rpo.iter().enumerate() {
            num[*u] = i;
        }
        let mut preds: Vec<Vec<usize>> = vec![vec![]; n];
        for u in 0..n {
            if seen[u] {
                for &v in &succ[u] {
                    preds[v].push(u);
                }
            }
        }
        // dominators (Cooper, Harvey, Kennedy)
        let mut idom = vec![usize::MAX; n];
        idom[0] = 0;
        let intersect = |idom: &Vec<usize>, mut a: usize, mut b: usize| {
            while a != b {
                while num[a] > num[b] {
                    a = idom[a];
                }
                while num[b] > num[a] {
                    b = idom[b];
                }
            }
            a
        };
        let mut changed = true;
        while changed {
            changed = false;
            for &u in rpo.iter().skip(1) {
                let mut new = usize::MAX;
                for &p in &preds[u] {
                    if idom[p] != usize::MAX {
                        new = if new == usize::MAX {
                            p
                        } else {
                            intersect(&idom, p, new)
                        };
                    }
                }
                if new != idom[u] {
                    idom[u] = new;
                    changed = true;
                }
            }
        }
        let dominates = |h: usize, mut u: usize| loop {
            if u == h {
                return true;
            }
            if u == 0 || idom[u] == usize::MAX {
                return false;
            }
            u = idom[u];
        };

        let back_edges = rpo
            .iter()
            .flat_map(|&u| succ[u].iter().copied().map(move |t| (u, t)))
            .filter(|&(u, t)| dominates(t, u))
            .collect();
        Self {
            successors: succ,
            predecessors: preds,
            reverse_postorder: rpo,
            back_edges,
        }
    }
}

/// Natural loop bodies, grouped by dominating header.
pub fn loop_bodies<'a>(
    predecessors: &[Vec<usize>],
    back_edges: impl IntoIterator<Item = &'a (usize, usize)>,
) -> BTreeMap<usize, BTreeSet<usize>> {
    let mut bodies = BTreeMap::new();
    for &(u, h) in back_edges {
        let body = bodies.entry(h).or_insert_with(|| BTreeSet::from([h]));
        let mut work = vec![u];
        while let Some(node) = work.pop() {
            if body.insert(node) {
                work.extend(predecessors[node].iter().copied());
            }
        }
    }
    bodies
}

/// Order one region with each nested natural loop contiguous. Collapse inner loops,
/// order the remaining nodes by lowest-address topological order, then expand the loops.
pub(crate) fn tau_region(
    region: &BTreeSet<usize>,
    head: Option<usize>,
    succ: &[Vec<usize>],
    bodies: &BTreeMap<usize, BTreeSet<usize>>,
    back: &BTreeSet<(usize, usize)>,
) -> Vec<usize> {
    let inner: Vec<(usize, &BTreeSet<usize>)> = bodies
        .iter()
        .filter(|(h, b)| Some(**h) != head && b.is_subset(region) && region.contains(h))
        .filter(|(h, b)| {
            !bodies.iter().any(|(h2, b2)| {
                *h2 != **h
                    && Some(*h2) != head
                    && b2.is_subset(region)
                    && b.is_subset(b2)
                    && b2.len() > b.len()
            })
        })
        .map(|(h, b)| (*h, b))
        .collect();
    let rep = |x: usize| -> usize {
        inner
            .iter()
            .find(|(_, b)| b.contains(&x))
            .map(|(h, _)| *h)
            .unwrap_or(x)
    };
    let nodes: BTreeSet<usize> = region.iter().map(|x| rep(*x)).collect();
    let mut indeg: BTreeMap<usize, usize> = nodes.iter().map(|x| (*x, 0)).collect();
    let mut edges: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    for &u in region {
        for &t in &succ[u] {
            if !region.contains(&t) || back.contains(&(u, t)) {
                continue;
            }
            let (a, b) = (rep(u), rep(t));
            if a != b && edges.entry(a).or_default().insert(b) {
                *indeg.get_mut(&b).unwrap() += 1;
            }
        }
    }
    let mut ready: BTreeSet<usize> = indeg
        .iter()
        .filter(|(_, d)| **d == 0)
        .map(|(x, _)| *x)
        .collect();
    let mut out = Vec::new();
    while let Some(&x) = ready.iter().next() {
        ready.remove(&x);
        match inner.iter().find(|(h, _)| *h == x) {
            Some((h, b)) => out.extend(tau_region(b, Some(*h), succ, bodies, back)),
            None => out.push(x),
        }
        for y in edges.get(&x).cloned().unwrap_or_default() {
            let d = indeg.get_mut(&y).unwrap();
            *d -= 1;
            if *d == 0 {
                ready.insert(y);
            }
        }
    }
    out
}

pub(crate) enum Step<Edge, State> {
    Edges(Vec<(usize, Edge)>),
    Return(State),
    ConditionalReturn(State, usize, Edge),
}

type PointInput<'a, C, E, State, Error> =
    dyn FnMut(&mut C, usize, Vec<E>) -> Result<Option<State>, Error> + 'a;
type PointTransfer<'a, C, E, State, Error> =
    dyn FnMut(&mut C, usize, State) -> Result<Step<E, State>, Error> + 'a;

type PointBackEdge<'a, C, E, Error> = dyn FnMut(&mut C, usize, usize, E) -> Result<(), Error> + 'a;

/// Operations supplied by an ISA's checker at each point and edge.
pub(crate) struct PointPolicy<'a, C, E, State, Error> {
    pub(crate) point: &'a mut PointInput<'a, C, E, State, Error>,
    pub(crate) transfer: &'a mut PointTransfer<'a, C, E, State, Error>,
    pub(crate) check_return: &'a mut dyn FnMut(&mut C, usize, State) -> Result<(), Error>,
    pub(crate) falls_off: &'a mut dyn FnMut(&mut C, usize) -> Error,
    pub(crate) backward: &'a mut dyn FnMut(&C, usize, usize) -> bool,
    pub(crate) back_edge: &'a mut PointBackEdge<'a, C, E, Error>,
}

/// Visit typed points in the chosen order, collecting their incoming edges.
/// The worklist checks exits and routes back edges without adding them to
/// the forward worklist. The point policy joins inputs and interprets the
/// instruction's lowered effects.
pub(crate) fn check_points<C, E, State, Error>(
    context: &mut C,
    order: impl IntoIterator<Item = usize>,
    count: usize,
    entry: E,
    policy: PointPolicy<'_, C, E, State, Error>,
) -> Result<(), Error> {
    let PointPolicy {
        point,
        transfer,
        check_return,
        falls_off,
        backward,
        back_edge,
    } = policy;
    let mut incoming: Vec<Vec<E>> = (0..count).map(|_| Vec::new()).collect();
    incoming[0].push(entry);
    for source in order {
        let edges = std::mem::take(&mut incoming[source]);
        let Some(state) = point(context, source, edges)? else {
            continue;
        };
        let edges = match transfer(context, source, state)? {
            Step::Edges(edges) => edges,
            Step::ConditionalReturn(state, next, edge) => {
                check_return(context, source, state)?;
                vec![(next, edge)]
            }
            Step::Return(state) => {
                check_return(context, source, state)?;
                continue;
            }
        };
        for (target, next) in edges {
            if target >= count {
                return Err(falls_off(context, source));
            }
            if backward(context, source, target) {
                back_edge(context, source, target, next)?;
            } else {
                incoming[target].push(next);
            }
        }
    }
    Ok(())
}

pub(crate) enum CalleeOrder {
    FirstReady,
    Passes,
}

/// Callee-first order with an admission check for dependencies outside the
/// program. Functions blocked by a missing dependency or cycle stay in source order.
pub(crate) fn callee_order<'a, Callee: AsRef<str>>(
    functions: &[&'a str],
    dependencies: impl Fn(&str) -> Vec<Callee>,
    external: impl Fn(&str) -> bool,
    policy: CalleeOrder,
) -> (Vec<&'a str>, Vec<&'a str>) {
    let mut order = Vec::new();
    loop {
        let before = order.len();
        for &name in functions {
            if order.contains(&name) {
                continue;
            }
            let ready = dependencies(name).iter().all(|callee| {
                let callee = callee.as_ref();
                if functions.contains(&callee) {
                    order.contains(&callee)
                } else {
                    external(callee)
                }
            });
            if ready {
                order.push(name);
                if matches!(policy, CalleeOrder::FirstReady) {
                    break;
                }
            }
        }
        if order.len() == before {
            break;
        }
    }
    let remaining = functions
        .iter()
        .copied()
        .filter(|name| !order.contains(name))
        .collect();
    (order, remaining)
}

pub(crate) struct LoopLayout {
    pub(crate) order: Vec<usize>,
    pub(crate) back: Vec<(usize, usize)>,
    pub(crate) bodies: BTreeMap<usize, BTreeSet<usize>>,
    pub(crate) successors: Vec<Vec<usize>>,
    pub(crate) reachable: BTreeSet<usize>,
}

pub(crate) fn interval_layout<E>(
    successors: Vec<Vec<usize>>,
    mut require_header: impl FnMut(usize, usize) -> Result<(), E>,
) -> Result<LoopLayout, E> {
    let mut back = Vec::new();
    let mut ends = BTreeMap::new();
    for (from, next) in successors.iter().enumerate() {
        for &to in next {
            if to <= from {
                require_header(from, to)?;
                back.push((from, to));
                ends.insert(to, from);
            }
        }
    }
    Ok(LoopLayout {
        order: (0..successors.len()).collect(),
        back,
        bodies: ends
            .into_iter()
            .map(|(h, last)| (h, (h..=last).collect()))
            .collect(),
        reachable: (0..successors.len()).collect(),
        successors,
    })
}

pub(crate) fn natural_layout<E>(
    successors: Vec<Vec<usize>>,
    outer_head: Option<usize>,
    source_order: bool,
    mut require_header: impl FnMut(usize, usize) -> Result<(), E>,
) -> Result<Option<LoopLayout>, E> {
    let graph = ControlFlow::from_successors(successors);
    let mut back = graph.back_edges;
    if source_order {
        back.sort_by_key(|&(source, _)| source);
    }
    for &(from, to) in &back {
        require_header(from, to)?;
    }
    let back_set = back.iter().copied().collect::<BTreeSet<_>>();
    let reached = graph
        .reverse_postorder
        .iter()
        .copied()
        .collect::<BTreeSet<_>>();
    let mut indegree = vec![0; graph.successors.len()];
    for &u in &reached {
        for &v in &graph.successors[u] {
            if !back_set.contains(&(u, v)) {
                indegree[v] += 1;
            }
        }
    }
    let mut ready = reached
        .iter()
        .copied()
        .filter(|&u| indegree[u] == 0)
        .collect::<Vec<_>>();
    let mut visited = 0;
    while let Some(u) = ready.pop() {
        visited += 1;
        for &v in &graph.successors[u] {
            if !back_set.contains(&(u, v)) {
                indegree[v] -= 1;
                if indegree[v] == 0 {
                    ready.push(v);
                }
            }
        }
    }
    if visited != reached.len() {
        return Ok(None);
    }
    let bodies = loop_bodies(&graph.predecessors, &back);
    let order = tau_region(&reached, outer_head, &graph.successors, &bodies, &back_set);
    Ok(Some(LoopLayout {
        order,
        back,
        bodies,
        successors: graph.successors,
        reachable: reached,
    }))
}

#[derive(Clone, Copy)]
pub(crate) struct LoopSpan {
    pub(crate) head: usize,
    start: usize,
    end: usize,
    size: usize,
}

impl LoopSpan {
    pub(crate) fn crosses(self, other: Self) -> bool {
        self.start < other.start && other.start <= self.end && self.end < other.end
    }

    pub(crate) fn is_contiguous(self) -> bool {
        self.end - self.start + 1 == self.size
    }

    pub(crate) fn enters_middle(self, from: usize, to: usize) -> bool {
        self.start < to && to <= self.end && (from < self.start || self.end < from)
    }
}

pub(crate) fn loop_spans(
    bodies: &BTreeMap<usize, BTreeSet<usize>>,
    position: impl Fn(usize) -> usize,
) -> Vec<LoopSpan> {
    bodies
        .iter()
        .map(|(&head, body)| LoopSpan {
            head,
            start: position(head),
            end: body.iter().map(|&point| position(point)).max().unwrap(),
            size: body.len(),
        })
        .collect()
}

pub(crate) fn order_positions(order: &[usize], count: usize) -> Vec<usize> {
    let mut positions = vec![usize::MAX; count];
    for (index, &point) in order.iter().enumerate() {
        positions[point] = index;
    }
    positions
}

pub(crate) fn crossing_loop(spans: &[LoopSpan]) -> Option<usize> {
    for (i, span) in spans.iter().enumerate() {
        if let Some(other) = spans[i + 1..].iter().find(|other| span.crosses(**other)) {
            return Some(other.head);
        }
    }
    None
}

/// Propagate requirements backwards. A typed point may cut off the propagation
/// from its successors; the caller supplies point requirements and transfer.
pub(crate) fn backward_requirements<T: Copy + Default + Eq>(
    count: usize,
    mut successors: impl FnMut(usize) -> Vec<usize>,
    at_point: impl Fn(usize, &[T]) -> T,
    union: impl Fn(T, T) -> T,
    mut transfer: impl FnMut(usize, T) -> T,
) -> Vec<T> {
    let mut requirements = vec![T::default(); count];
    loop {
        let mut changed = false;
        for point in (0..count).rev() {
            let after = successors(point)
                .into_iter()
                .fold(T::default(), |out, target| {
                    union(out, at_point(target, &requirements))
                });
            let before = union(requirements[point], transfer(point, after));
            if requirements[point] != before {
                requirements[point] = before;
                changed = true;
            }
        }
        if !changed {
            return requirements;
        }
    }
}

/// Find the last instruction of a loop in the chosen certificate order.
pub(crate) fn last_in_order<'a>(
    body: impl IntoIterator<Item = &'a usize>,
    position: impl Fn(usize) -> usize,
) -> Option<usize> {
    body.into_iter()
        .copied()
        .max_by_key(|&index| position(index))
}
