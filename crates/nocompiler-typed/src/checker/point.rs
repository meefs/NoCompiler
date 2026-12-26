//! Stored program-point types and joins shared by the ISA checkers.

use crate::language::sig::{CapKind, SigCap};
use nocompiler_logic::integer::checked::formula::Formula;
use nocompiler_logic::integer::checked::lin::{Lin, Var};
use std::collections::BTreeMap;
use std::ops::Add;

/// A held capability has a stable identity and a guarded payload. Entry-clause
/// provenance is available to profiles that carry it in the point type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeldCapability<Id, Origin> {
    pub id: Id,
    pub guard: Formula,
    pub kind: CapKind,
    pub origin: Origin,
}

impl<Id, Origin> HeldCapability<Id, Origin> {
    pub(crate) fn from_clause(id: Id, origin: Origin, cap: SigCap) -> Self {
        Self {
            id,
            origin,
            guard: cap.guard,
            kind: cap.kind,
        }
    }

    pub(crate) fn clause(&self) -> SigCap {
        SigCap {
            guard: self.guard.clone(),
            kind: self.kind.clone(),
            out_fields: None,
        }
    }
}

/// Intersect held capabilities in first-edge order. Profiles select either
/// exact equality or identity followed by conservative payload weakening.
pub(crate) fn join_capabilities<'a, C: Clone + 'a>(
    first: &[C],
    incoming: impl Iterator<Item = &'a [C]> + Clone,
    same: impl Fn(&C, &C) -> bool,
    merge: impl Fn(&C, Vec<&C>) -> C,
) -> Vec<C> {
    first
        .iter()
        .filter_map(|c| {
            let peers = incoming
                .clone()
                .map(|caps| caps.iter().find(|d| same(c, d)))
                .collect::<Option<Vec<_>>>()?;
            Some(merge(c, peers))
        })
        .collect()
}

pub(crate) fn equal_capabilities<'a, C: Clone + PartialEq + 'a>(
    first: &[C],
    incoming: impl Iterator<Item = &'a [C]> + Clone,
) -> Vec<C> {
    join_capabilities(first, incoming, PartialEq::eq, |cap, _| cap.clone())
}

/// Weaken a tracked capability to the fields and guards available at a join.
pub(crate) fn merge_capability<Id: Clone, Origin: Clone>(
    first: &HeldCapability<Id, Origin>,
    peers: Vec<&HeldCapability<Id, Origin>>,
) -> HeldCapability<Id, Origin> {
    let mut cap = first.clone();
    let mut guards = vec![first.guard.clone()];
    for peer in peers {
        if peer.guard != first.guard {
            guards.push(peer.guard.clone());
        }
        if let (
            CapKind::Bytes {
                fields, u8s, i32s, ..
            },
            CapKind::Bytes {
                fields: known,
                u8s: known_bytes,
                i32s: known_words,
                ..
            },
        ) = (&mut cap.kind, &peer.kind)
        {
            // A field fact survives a join only when every edge has it (Lean `sub`: each edge's
            // `fld` covers the point's).
            fields.retain(|offset, value| known.get(offset) == Some(value));
            u8s.retain(|offset, value| known_bytes.get(offset) == Some(value));
            i32s.retain(|offset, value| known_words.get(offset) == Some(value));
        }
    }
    if guards.len() > 1 {
        cap.guard = Formula::and(guards);
    }
    cap
}

/// Stack slots keyed by an offset in the target's stack coordinate system.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct StackSlots<Key, Narrow = BTreeMap<Key, Lin>> {
    pub wide: BTreeMap<Key, Lin>,
    pub narrow: Narrow,
}

/// Register bindings, ordered facts, stack slots, held capabilities and ISA state.
///
/// Existing ISA policies determine the register container, whether facts carry
/// identities, the slot coordinates and the capability payload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Point<Registers, Fact, Slots, Capability, Extension> {
    pub regs: Registers,
    pub facts: Vec<Fact>,
    pub slots: Slots,
    pub caps: Vec<Capability>,
    pub extra: Extension,
}

impl<Registers: Default, Fact, Slots: Default, Capability, Extension: Default> Default
    for Point<Registers, Fact, Slots, Capability, Extension>
{
    fn default() -> Self {
        Self {
            regs: Registers::default(),
            facts: Vec::new(),
            slots: Slots::default(),
            caps: Vec::new(),
            extra: Extension::default(),
        }
    }
}

impl<R, F: Clone, K: Ord + Copy, N, C, E> Point<R, F, StackSlots<K, N>, C, E> {
    /// Join the constraints and word slots common to all incoming states.
    pub(crate) fn join_facts_and_slots<Q: PartialEq + ?Sized>(
        &self,
        peers: &[Self],
        fact_key: impl Fn(&F) -> &Q,
    ) -> (Vec<F>, BTreeMap<K, Lin>) {
        let facts = intersect_facts(
            &self.facts,
            peers.iter().map(|p| p.facts.as_slice()),
            fact_key,
        );
        let slots = intersect_slots(&self.slots.wide, peers.iter().map(|p| &p.slots.wide));
        (facts, slots)
    }
}

/// A typed loop head or forward join, with the variables instantiated by edges.
#[derive(Clone)]
pub(crate) struct Annotation<State, Extension> {
    pub(crate) state: State,
    pub(crate) bound: Vec<Var>,
    pub(crate) measure: Option<Lin>,
    pub(crate) line: usize,
    pub(crate) extra: Extension,
}

impl<State, Extension> Annotation<State, Extension> {
    /// Instantiate the invariant from the incoming state, then validate that edge.
    pub(crate) fn check_edge<C, E>(
        &self,
        context: &mut C,
        incoming: &State,
        instantiate: impl FnOnce(&mut C, &Self, &State) -> Result<BTreeMap<Var, Lin>, E>,
        validate: impl FnOnce(&mut C, &Self, &State, &BTreeMap<Var, Lin>) -> Result<(), E>,
    ) -> Result<BTreeMap<Var, Lin>, E> {
        let substitution = instantiate(context, self, incoming)?;
        validate(context, self, incoming, &substitution)?;
        Ok(substitution)
    }
}

/// Keep the first edge's fact order, intersecting by fact or by stable fact identity.
pub(crate) fn intersect_facts<'a, T: Clone + 'a, K: PartialEq + ?Sized>(
    first: &[T],
    incoming: impl Iterator<Item = &'a [T]> + Clone,
    key: impl Fn(&T) -> &K,
) -> Vec<T> {
    first
        .iter()
        .filter(|f| {
            incoming
                .clone()
                .all(|fs| fs.iter().any(|g| key(f) == key(g)))
        })
        .cloned()
        .collect()
}

/// Keep saved values on which every incoming edge agrees.
pub(crate) fn intersect_slots<'a, K: Ord + Copy + 'a>(
    first: &BTreeMap<K, Lin>,
    incoming: impl Iterator<Item = &'a BTreeMap<K, Lin>> + Clone,
) -> BTreeMap<K, Lin> {
    stable_slots(first, incoming, |_| true)
}

pub(crate) fn stable_slots<'a, K: Ord + Copy + 'a>(
    first: &BTreeMap<K, Lin>,
    incoming: impl Iterator<Item = &'a BTreeMap<K, Lin>> + Clone,
    eligible: impl Fn(K) -> bool,
) -> BTreeMap<K, Lin> {
    first
        .iter()
        .filter(|(offset, value)| {
            eligible(**offset) && incoming.clone().all(|s| s.get(offset) == Some(value))
        })
        .map(|(offset, value)| (*offset, value.clone()))
        .collect()
}

/// Invalidate overlapping slots, retaining the new value when it has the slot's width.
pub(crate) fn slots_after_write<K: Copy + Ord + Add<Output = K>>(
    slots: &BTreeMap<K, Lin>,
    offset: Option<K>,
    write_width: K,
    slot_width: K,
    value: Option<Lin>,
) -> BTreeMap<K, Lin> {
    let Some(offset) = offset else {
        return BTreeMap::new();
    };
    let mut kept = slots
        .iter()
        .filter(|(p, _)| **p + slot_width <= offset || offset + write_width <= **p)
        .map(|(p, e)| (*p, e.clone()))
        .collect::<BTreeMap<_, _>>();
    if let Some(value) = value
        && write_width == slot_width
    {
        kept.insert(offset, value);
    }
    kept
}

/// First unsuccessful binding during a typed edge check.
pub(crate) enum BindingMismatch<'a, K> {
    Overflow,
    Value {
        key: K,
        actual: Option<&'a Lin>,
        expected: Lin,
    },
}

/// Reuse the source point's binding after instantiating the successor's
/// variables. The ISA supplies the width-dependent equality query.
pub(crate) fn check_bindings<'a, K: Ord + Copy>(
    source: &'a BTreeMap<K, Lin>,
    target: &'a BTreeMap<K, Lin>,
    subst: &BTreeMap<Var, Lin>,
    mut equal: impl FnMut(&Lin, &Lin) -> bool,
) -> Result<(), BindingMismatch<'a, K>> {
    check_values(
        target
            .iter()
            .map(|(key, expected)| (*key, source.get(key), expected)),
        subst,
        |_, actual, expected| equal(actual, expected),
    )
}

pub(crate) fn check_values<'a, K: Copy>(
    bindings: impl Iterator<Item = (K, Option<&'a Lin>, &'a Lin)>,
    subst: &BTreeMap<Var, Lin>,
    mut equal: impl FnMut(K, &Lin, &Lin) -> bool,
) -> Result<(), BindingMismatch<'a, K>> {
    for (key, actual, need) in bindings {
        let expected = need.subst_all(subst).ok_or(BindingMismatch::Overflow)?;
        if !actual.is_some_and(|actual| equal(key, actual, &expected)) {
            return Err(BindingMismatch::Value {
                key,
                actual,
                expected,
            });
        }
    }
    Ok(())
}

/// Check instantiated facts in certificate order. Failure retains the exact
/// query for the ISA's diagnostic; None denotes substitution overflow.
#[allow(clippy::result_large_err)] // the failed goal, for the diagnostic
pub(crate) fn check_facts<'a>(
    facts: impl IntoIterator<Item = &'a Formula>,
    subst: &BTreeMap<Var, Lin>,
    entails: impl FnMut(&Formula) -> bool,
) -> Result<(), Option<Formula>> {
    check_goals(
        facts
            .into_iter()
            .map(|fact| fact.map_lin(&mut |e| e.subst_all(subst))),
        entails,
    )
}

#[allow(clippy::result_large_err)] // the failed goal, for the diagnostic
pub(crate) fn check_goals(
    goals: impl IntoIterator<Item = Option<Formula>>,
    mut entails: impl FnMut(&Formula) -> bool,
) -> Result<(), Option<Formula>> {
    for goal in goals {
        let query = goal.ok_or(None)?;
        if !entails(&query) {
            return Err(Some(query));
        }
    }
    Ok(())
}

/// Instantiate one affine variable from a register or slot equality.
fn solve_binding(
    pattern: &Lin,
    value: &Lin,
    variable: Var,
    subst: &BTreeMap<Var, Lin>,
) -> Option<Lin> {
    let divisor = pattern.coef(variable);
    let mut remainder = pattern.clone();
    remainder.terms.remove(&variable);
    let mut result = value.sub(&remainder.subst_all(subst)?)?;
    if result.konst.checked_rem(divisor)? != 0
        || result
            .terms
            .values()
            .any(|k| k.checked_rem(divisor) != Some(0))
    {
        return None;
    }
    result.konst = result.konst.checked_div(divisor)?;
    for k in result.terms.values_mut() {
        *k = k.checked_div(divisor)?;
    }
    Some(result)
}

/// Keep a component only when every incoming edge agrees.
pub(crate) fn agreed<'a, T: 'a + Clone + PartialEq>(
    first: &T,
    incoming: impl IntoIterator<Item = &'a T>,
) -> Option<T> {
    incoming
        .into_iter()
        .all(|value| value == first)
        .then(|| first.clone())
}

pub(crate) fn join_sparse_registers<'a, R: Copy + Ord + 'a>(
    first: &BTreeMap<R, Lin>,
    incoming: impl Iterator<Item = &'a BTreeMap<R, Lin>> + Clone,
    mut fresh: impl FnMut(R) -> Var,
) -> BTreeMap<R, Lin> {
    first
        .iter()
        .filter_map(|(&reg, value)| {
            join_register(value, incoming.clone().map(|regs| regs.get(&reg)), || {
                fresh(reg)
            })
            .map(|joined| (reg, joined))
        })
        .collect()
}

/// Join one register. A sparse input can lose the binding entirely, while
/// different known values require a fresh variable in the join.
pub(crate) fn join_register<'a>(
    first: &'a Lin,
    incoming: impl IntoIterator<Item = Option<&'a Lin>>,
    fresh: impl FnOnce() -> Var,
) -> Option<Lin> {
    let mut agrees = true;
    for value in incoming {
        agrees &= value? == first;
    }
    Some(if agrees {
        first.clone()
    } else {
        Lin::var(fresh())
    })
}

/// Seed a substitution from equations whose pattern is a single variable.
pub(crate) fn seed_bindings<'a>(
    subst: &mut BTreeMap<Var, Lin>,
    variables: &[Var],
    equations: impl IntoIterator<Item = (&'a Lin, &'a Lin)>,
) {
    for (pattern, value) in equations {
        if let Some(variable) = pattern.as_var().filter(|v| variables.contains(v)) {
            subst.entry(variable).or_insert_with(|| value.clone());
        }
    }
}

/// Solve equations in the supplied order, retaining the first binding found.
/// A target may require a unit coefficient and prescribe the order of variables.
pub(crate) fn solve_affine_bindings<'a>(
    subst: &mut BTreeMap<Var, Lin>,
    vars: &[Var],
    equations: impl Iterator<Item = (&'a Lin, &'a Lin, Option<Var>)> + Clone,
    rounds: usize,
    unit_only: bool,
) {
    for _ in 0..rounds {
        let start = subst.len();
        for (pattern, value, preferred) in equations.clone() {
            if preferred.is_some_and(|v| {
                subst.contains_key(&v) || (unit_only && !matches!(pattern.coef(v), -1 | 1))
            }) {
                continue;
            }
            let mut unknown = pattern
                .vars()
                .filter(|v| vars.contains(v) && !subst.contains_key(v));
            let Some(variable) = unknown.next() else {
                continue;
            };
            if unknown.next().is_some()
                || preferred.is_some_and(|v| v != variable)
                || (unit_only && !matches!(pattern.coef(variable), -1 | 1))
            {
                continue;
            }
            if let Some(value) = solve_binding(pattern, value, variable, subst) {
                subst.insert(variable, value);
            }
        }
        if subst.len() == start {
            break;
        }
    }
}
