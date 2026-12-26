//! Signatures with their variables resolved (the note's 署名), and the conversion from
//! the syntax tree.

use crate::language::Reg;
use crate::language::syntax::{
    FnKind, Mode, RangeKind, SCap, SCapKind, SField, SFormula, SLin, SRegTy, SSig,
};
use nocompiler_logic::integer::checked::formula::Formula;
use nocompiler_logic::integer::checked::lin::{Lin, Names, TWO64, Var};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CapKind {
    Bytes {
        base: Lin,
        len: Lin,
        mode: Mode,
        heap: bool,
        fields: BTreeMap<i128, Lin>,
        /// Byte fields: the byte at the offset is the value, in `[0, 2^8)`. Only on
        /// read-only capabilities.
        u8s: BTreeMap<i128, Lin>,
        /// 4-byte fields (`i32(e)`): the aligned 4-byte word at the offset is the signed
        /// 32-bit value. Only on read-only capabilities.
        i32s: BTreeMap<i128, Lin>,
    },
    Token(String),
}

/// The variables a capability mentions (the Lean `capVars`).
pub(crate) fn cap_vars(guard: &Formula, kind: &CapKind) -> BTreeSet<Var> {
    let mut s = BTreeSet::new();
    guard.vars(&mut s);
    if let CapKind::Bytes {
        base,
        len,
        fields,
        u8s,
        i32s,
        ..
    } = kind
    {
        s.extend(base.vars().chain(len.vars()));
        for e in fields.values().chain(u8s.values()).chain(i32s.values()) {
            s.extend(e.vars());
        }
    }
    s
}

impl CapKind {
    pub(crate) fn subst(&self, th: &BTreeMap<Var, Lin>) -> Option<Self> {
        Some(match self {
            CapKind::Token(t) => CapKind::Token(t.clone()),
            CapKind::Bytes {
                base,
                len,
                mode,
                heap,
                fields,
                u8s,
                i32s,
            } => CapKind::Bytes {
                base: base.subst_all(th)?,
                len: len.subst_all(th)?,
                mode: *mode,
                heap: *heap,
                fields: fields
                    .iter()
                    .map(|(k, e)| Some((*k, e.subst_all(th)?)))
                    .collect::<Option<_>>()?,
                u8s: u8s
                    .iter()
                    .map(|(k, e)| Some((*k, e.subst_all(th)?)))
                    .collect::<Option<_>>()?,
                i32s: i32s
                    .iter()
                    .map(|(k, e)| Some((*k, e.subst_all(th)?)))
                    .collect::<Option<_>>()?,
            },
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SigCap {
    pub guard: Formula,
    pub kind: CapKind,
    /// For a borrow: the fields on exit. `None`: the entry fields.
    pub out_fields: Option<BTreeMap<i128, Lin>>,
}

impl SigCap {
    /// Instantiate a capability transferred to the caller.
    pub(crate) fn instantiate_output(&self, subst: &BTreeMap<Var, Lin>) -> Option<Self> {
        Some(Self {
            guard: self.guard.map_lin(&mut |e| e.subst_all(subst))?,
            kind: self.kind.subst(subst)?,
            out_fields: None,
        })
    }

    pub fn exit_fields(&self) -> BTreeMap<i128, Lin> {
        match (&self.out_fields, &self.kind) {
            (Some(f), _) => f.clone(),
            (None, CapKind::Bytes { fields, .. }) => fields.clone(),
            _ => BTreeMap::new(),
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Frame {
    pub size: i128,
    pub slots: Vec<i128>,
    /// (offset, length) from the lowered `sp`.
    pub addr: Vec<(i128, i128)>,
    /// A split prologue (`split P`): `addi sp, sp, -P`, then `addi sp, sp, -(size - P)`; 0: one
    /// step.
    pub pre: i128,
}

impl Frame {
    /// `k` (from the current `sp`, at depth `d`) is a save slot (the Lean `Frame.slotOk`): at
    /// the full depth, or at the split's first depth, where the slots sit `size - pre` higher.
    pub fn slot_ok(&self, d: i128, k: i128) -> bool {
        (d == self.size || (self.pre != 0 && d == self.pre))
            && self.slots.contains(&(k + (self.size - d)))
    }
}

#[derive(Clone, Debug)]
pub struct Sig {
    pub name: String,
    pub kind: FnKind,
    pub partial: bool,
    /// `exits`: a run may end the process (the Lean `exits := .mayExit`); without it every
    /// run that stops has returned, so the function makes no exit system call and calls no
    /// function that may exit.
    pub exits: bool,
    pub params: Vec<Var>,
    pub ins: Vec<(Reg, Lin)>,
    pub borrow: Vec<SigCap>,
    pub take: Vec<SigCap>,
    pub pre: Vec<Formula>,
    pub out_vars: Vec<Var>,
    pub outs: Vec<(Reg, Lin)>,
    pub give: Vec<SigCap>,
    pub post: Vec<Formula>,
    pub stack: i128,
    pub frame: Option<Frame>,
    /// A system call: every register but `a0` is preserved.
    pub syscall: bool,
    pub line: usize,
    /// The source name of each of the signature's variables.
    pub src_names: BTreeMap<Var, String>,
}

impl Sig {
    pub(crate) fn entry_caps(&self) -> impl Iterator<Item = &SigCap> {
        self.borrow.iter().chain(&self.take)
    }
    /// The exit condition is `false`: no return meets it, so the callee never returns.
    /// This is the exported `post`'s being `.ff`, the Lean rule's test.
    pub fn no_return(&self) -> bool {
        Formula::and(self.post.clone()) == Formula::False
    }
}

pub type Scope = BTreeMap<String, Var>;

pub fn lin(e: &SLin, scope: &Scope) -> Result<Lin, String> {
    let mut r = Lin::konst(e.konst);
    for (n, c) in &e.terms {
        let v = scope
            .get(n)
            .ok_or_else(|| format!("unknown variable '{n}'"))?;
        r.add_term(*v, *c).ok_or("overflow")?;
    }
    Ok(r)
}

pub fn formula(f: &SFormula, scope: &Scope) -> Result<Formula, String> {
    let ovf = || "overflow".to_string();
    Ok(match f {
        SFormula::True => Formula::True,
        SFormula::False => Formula::False,
        SFormula::Le(a, b) => Formula::le(&lin(a, scope)?, &lin(b, scope)?).ok_or_else(ovf)?,
        SFormula::Lt(a, b) => Formula::lt(&lin(a, scope)?, &lin(b, scope)?).ok_or_else(ovf)?,
        SFormula::Eq(a, b) => Formula::eq(&lin(a, scope)?, &lin(b, scope)?).ok_or_else(ovf)?,
        SFormula::Ne(a, b) => {
            Formula::negate(Formula::eq(&lin(a, scope)?, &lin(b, scope)?).ok_or_else(ovf)?)
        }
        SFormula::Dvd(c, e) => Formula::Dvd(*c, lin(e, scope)?),
        SFormula::And(v) => Formula::and(
            v.iter()
                .map(|g| formula(g, scope))
                .collect::<Result<_, _>>()?,
        ),
        SFormula::Or(v) => Formula::or(
            v.iter()
                .map(|g| formula(g, scope))
                .collect::<Result<_, _>>()?,
        ),
        SFormula::Not(g) => Formula::negate(formula(g, scope)?),
        SFormula::Implies(a, b) => Formula::or(vec![
            Formula::negate(formula(a, scope)?),
            formula(b, scope)?,
        ]),
        SFormula::Mul(z, x, y) => Formula::Mul(lin(z, scope)?, lin(x, scope)?, lin(y, scope)?),
    })
}

pub(crate) fn bind_point_variables(
    variables: &[String],
    scope: &mut Scope,
    names: &mut Names,
) -> Vec<Var> {
    variables
        .iter()
        .map(|name| {
            let variable = names.fresh(name);
            scope.insert(name.clone(), variable);
            variable
        })
        .collect()
}

/// Resolve a point annotation in its program scope.
pub(crate) fn point_constraints(
    annotation: &crate::language::syntax::SInv,
    scope: &Scope,
) -> Result<(Vec<Formula>, Option<Lin>), String> {
    let facts = annotation
        .wher
        .iter()
        .map(|f| formula(f, scope))
        .collect::<Result<_, _>>()?;
    let measure = annotation
        .decreases
        .as_ref()
        .map(|e| lin(e, scope))
        .transpose()?;
    Ok((facts, measure))
}

pub fn range_fact(k: RangeKind, e: &Lin) -> Formula {
    let (lo, hi) = match k {
        RangeKind::U64 => (0, TWO64),
        RangeKind::I64 => (-(TWO64 / 2), TWO64 / 2),
    };
    Formula::and(Formula::bounds(e, lo, hi).unwrap().into())
}

fn fields(fs: &[SField], scope: &Scope) -> Result<BTreeMap<i128, Lin>, String> {
    if fs.iter().any(|f| f.byte || f.w4) {
        return Err(
            "a 'u8' or 'i32' field is only allowed on an entry capability (not on exit fields)"
                .into(),
        );
    }
    Ok(field_maps(fs, scope)?.0)
}

/// The word fields, the byte fields and the 4-byte fields of a clause.
type FieldMaps = (
    BTreeMap<i128, Lin>,
    BTreeMap<i128, Lin>,
    BTreeMap<i128, Lin>,
);

fn field_maps(fs: &[SField], scope: &Scope) -> Result<FieldMaps, String> {
    let mut m = BTreeMap::new();
    let mut be = BTreeMap::new();
    let mut w4 = BTreeMap::new();
    let mut spans = Vec::new();
    for f in fs {
        if f.off < 0 {
            return Err(format!("field {} has a negative offset", f.off));
        }
        if f.w4 && f.off % 4 != 0 {
            return Err(format!("i32 field {} is not 4-byte aligned", f.off));
        }
        let map = if f.byte {
            &mut be
        } else if f.w4 {
            &mut w4
        } else {
            &mut m
        };
        if map.insert(f.off, lin(&f.ty, scope)?).is_some() {
            return Err(format!("field {} given twice", f.off));
        }
        spans.push((
            f.off,
            if f.byte {
                1
            } else if f.w4 {
                4
            } else {
                8
            },
        ));
    }
    spans.sort();
    for w in spans.windows(2) {
        if w[0].0 + w[0].1 > w[1].0 {
            return Err(format!("fields {} and {} overlap", w[0].0, w[1].0));
        }
    }
    Ok((m, be, w4))
}

pub fn cap(c: &SCap, scope: &Scope) -> Result<SigCap, String> {
    resolve_cap(c, scope, true, false)
}

/// `writable_words`: an `i32` field may also sit on a writable borrow (Thumb: a store or a
/// writable loan over the word drops its fact, as the Lean `fieldsAfterStore`/`fldKept`).
fn resolve_cap(
    c: &SCap,
    scope: &Scope,
    resolve_exit_fields: bool,
    writable_words: bool,
) -> Result<SigCap, String> {
    let guard = match &c.guard {
        Some(g) => formula(g, scope)?,
        None => Formula::True,
    };
    Ok(match &c.kind {
        SCapKind::Token(t) => SigCap {
            guard,
            kind: CapKind::Token(t.clone()),
            out_fields: None,
        },
        SCapKind::Bytes {
            base,
            len,
            mode,
            heap,
            fields: fs,
            out_fields,
        } => SigCap {
            guard,
            kind: {
                let (fields, u8s, i32s) = field_maps(fs, scope)?;
                if !u8s.is_empty() && (*mode != Mode::Ro || *heap) {
                    return Err("a 'u8' field is only allowed on a read-only capability".into());
                }
                if !i32s.is_empty() && ((*mode != Mode::Ro && !writable_words) || *heap) {
                    return Err("an 'i32' field is only allowed on a read-only capability".into());
                }
                CapKind::Bytes {
                    base: lin(base, scope)?,
                    len: lin(len, scope)?,
                    mode: *mode,
                    heap: *heap,
                    fields,
                    u8s,
                    i32s,
                }
            },
            out_fields: match out_fields {
                Some(o) if resolve_exit_fields => Some(fields(o, scope)?),
                _ => None,
            },
        },
    })
}

fn cap_names(c: &SCap, out: &mut Vec<String>) {
    if let Some(g) = &c.guard {
        g.names(out);
    }
    if let SCapKind::Bytes {
        base,
        len,
        fields,
        out_fields,
        ..
    } = &c.kind
    {
        out.extend(base.names().cloned());
        out.extend(len.names().cloned());
        for f in fields.iter().chain(out_fields.iter().flatten()) {
            out.extend(f.ty.names().cloned());
        }
    }
}

fn regty_names(r: &SRegTy, out: &mut Vec<String>) {
    if let Some(e) = &r.expr {
        out.extend(e.names().cloned());
    }
}

/// Resolves a signature: its universal variables become fresh variables in `names`; names
/// first used on the exit side become its existential results.
const TWO32: i128 = 1 << 32;

/// A Thumb register pair `rL:rH: τ(e)` (AAPCS: a 64-bit value, the low word in `rL`). An entry
/// pair is `r0:r1` or `r2:r3` (even-numbered, consecutive, in the argument registers): the
/// words are fresh variables `lo`, `hi` assumed in `[0, 2^32)`, and `e = lo + 2^32·hi`
/// (`int`, `u64`), or for `i64` that minus `2^64` when `hi`'s top bit is set. An exit pair is
/// `r0:r1: int`, two words the caller knows nothing about: the checkers know a register's exit
/// value only modulo `2^32` (the Lean `retOk` instantiates exit variables with it), so they
/// cannot state the 64-bit value. So the signature the Lean checker gets is the two word
/// registers and these facts. Returns the two register bindings, the facts, and the fresh
/// variables.
type PairParts = ([(Reg, Lin); 2], Vec<Formula>, Vec<Var>);

fn register_pair(
    target: crate::target::Target,
    r: &SRegTy,
    hi: Reg,
    e: Option<Lin>,
    entry: bool,
    names: &mut Names,
    src_names: &mut BTreeMap<Var, String>,
) -> Result<PairParts, String> {
    let lo = r.reg;
    let pair = format!("{}:{}", target.reg_name(lo), target.reg_name(hi));
    if target != crate::target::Target::Thumb {
        return Err(format!("register pair '{pair}' is only allowed on Thumb"));
    }
    let aligned = lo.0 % 2 == 0 && hi.0 == lo.0 + 1;
    let (fits, allowed) = if entry {
        (hi.0 <= 3, "r0:r1 or r2:r3")
    } else {
        (lo.0 == 0, "r0:r1")
    };
    if !aligned || !fits {
        return Err(format!(
            "register pair '{pair}' is not an AAPCS 64-bit pair (allowed here: {allowed})"
        ));
    }
    let mut fresh = |reg: Reg, names: &mut Names| {
        let v = names.fresh(target.reg_name(reg));
        src_names.insert(v, target.reg_name(reg).to_string());
        v
    };
    let vl = fresh(lo, names);
    let vh = fresh(hi, names);
    let (l, h) = (Lin::var(vl), Lin::var(vh));
    if !entry {
        if e.is_some() {
            return Err(format!(
                "an exit pair '{pair}' takes no value ('out {pair}: int'): the exit words are \
                 known only modulo 2^32"
            ));
        }
        return Ok(([(lo, l), (hi, h)], vec![], vec![vl, vh]));
    }
    let mut facts: Vec<Formula> = Formula::bounds(&l, 0, TWO32).unwrap().into();
    facts.extend(Formula::bounds(&h, 0, TWO32).unwrap());
    let vars = vec![vl, vh];
    if let Some(e) = e {
        let value = l.add(&h.scale(TWO32).unwrap()).unwrap();
        if r.range == Some(RangeKind::I64) {
            // two's complement: the high word's top bit is the sign
            let [h0, h1] = Formula::bounds(&h, 0, TWO32 / 2).unwrap();
            let [h2, h3] = Formula::bounds(&h, TWO32 / 2, TWO32).unwrap();
            let negative = value.add_const(-TWO64).unwrap();
            facts.push(Formula::or(vec![
                Formula::and(vec![h0, h1, Formula::eq(&e, &value).unwrap()]),
                Formula::and(vec![h2, h3, Formula::eq(&e, &negative).unwrap()]),
            ]));
        } else {
            facts.push(Formula::eq(&e, &value).unwrap());
        }
        if let Some(k) = r.range {
            facts.push(range_fact(k, &e));
        }
    }
    Ok(([(lo, l), (hi, h)], facts, vars))
}

pub fn resolve(s: &SSig, line: usize, names: &mut Names) -> Result<Sig, String> {
    resolve_with(s, line, names, &Scope::new())
}

/// `syms`: the data symbols' address variables, named `@sym`.
pub fn resolve_with(s: &SSig, line: usize, names: &mut Names, syms: &Scope) -> Result<Sig, String> {
    resolve_for(s, line, names, syms, crate::target::Target::Riscv64)
}

/// `resolve_with` for the calling convention and register names of `target`.
pub fn resolve_for(
    s: &SSig,
    line: usize,
    names: &mut Names,
    syms: &Scope,
    target: crate::target::Target,
) -> Result<Sig, String> {
    let mut scope = syms.clone();
    let mut src_names: BTreeMap<Var, String> = BTreeMap::new();
    let mut params = Vec::new();
    for p in &s.params {
        if scope.contains_key(p) {
            return Err(format!("variable '{p}' declared twice"));
        }
        let v = names.fresh(p);
        src_names.insert(v, p.clone());
        scope.insert(p.clone(), v);
        params.push(v);
    }
    let mut pre = Vec::new();
    let mut ins = Vec::new();
    for r in &s.ins {
        for reg in std::iter::once(r.reg).chain(r.hi) {
            // the calling convention fixes these at a call: `jal` writes ra, sp is the
            // caller's, x0 is 0 (review finding)
            // `in sp: int(e)` (RV64): the entry `sp` names the caller's argument area, so a
            // `borrow` can give the stack arguments (read only; the function's own frame is
            // below `sp`). Its meaning is the usual `in` clause's; a call of such a function is
            // not supported (check.rs). Thumb: the same for `in sp` (r13); a call of such a
            // function is refused for its `i32` fields (thumb/check.rs).
            let entry_sp = ((target == crate::target::Target::Riscv64 && reg == Reg(2))
                || (target == crate::target::Target::Thumb && reg == Reg(13)))
                && r.hi.is_none()
                && r.range.is_none();
            if target.fixed_at_call(reg) && !entry_sp {
                return Err(format!(
                    "'in' may not type {} (fixed by the calling convention)",
                    target.reg_name(reg)
                ));
            }
            if ins.iter().any(|(q, _)| *q == reg) || (r.hi == Some(reg) && reg == r.reg) {
                return Err(format!(
                    "register {} typed twice in 'in'",
                    target.reg_name(reg)
                ));
            }
        }
        if let Some(hi) = r.hi {
            let e = r
                .expr
                .as_ref()
                .map(|e| lin(e, &scope))
                .transpose()
                .map_err(|m| format!("in 'in': {m} (entry-side variables must be in [...])"))?;
            let (binds, facts, vars) =
                register_pair(target, r, hi, e, true, names, &mut src_names)?;
            params.extend(vars);
            pre.extend(facts);
            ins.extend(binds);
            continue;
        }
        let e = match &r.expr {
            Some(e) => lin(e, &scope)
                .map_err(|m| format!("in 'in': {m} (entry-side variables must be in [...])"))?,
            None => {
                let v = names.fresh(target.reg_name(r.reg));
                src_names.insert(v, target.reg_name(r.reg).to_string());
                params.push(v);
                Lin::var(v)
            }
        };
        if let Some(k) = r.range {
            pre.push(range_fact(k, &e));
        }
        ins.push((r.reg, e));
    }
    let borrow = s
        .borrow
        .iter()
        .map(|c| resolve_cap(c, &scope, false, target == crate::target::Target::Thumb))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|m| format!("in 'borrow': {m}"))?;
    let take = s
        .take
        .iter()
        .map(|c| cap(c, &scope))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|m| format!("in 'take': {m}"))?;
    for t in &take {
        if t.out_fields.is_some() {
            return Err("'take' has no exit fields".into());
        }
    }
    for f in &s.pre {
        pre.push(formula(f, &scope).map_err(|m| format!("in the entry 'where': {m}"))?);
    }
    // Exit side: new names are existential.
    let mut exit_names = Vec::new();
    for r in &s.outs {
        regty_names(r, &mut exit_names);
    }
    for c in &s.give {
        cap_names(c, &mut exit_names);
    }
    for c in s.borrow.iter() {
        if let SCapKind::Bytes {
            out_fields: Some(o),
            ..
        } = &c.kind
        {
            for f in o {
                exit_names.extend(f.ty.names().cloned());
            }
        }
    }
    for f in &s.post {
        f.names(&mut exit_names);
    }
    let mut out_vars = Vec::new();
    let mut xscope = scope.clone();
    for n in exit_names {
        if let std::collections::btree_map::Entry::Vacant(slot) = xscope.entry(n.clone()) {
            let v = names.fresh(&n);
            src_names.insert(v, n);
            slot.insert(v);
            out_vars.push(v);
        }
    }
    // Borrow exit fields may use exit names.
    let borrow = borrow
        .into_iter()
        .zip(&s.borrow)
        .map(|(mut b, sc)| {
            if let SCapKind::Bytes {
                out_fields: Some(o),
                ..
            } = &sc.kind
            {
                b.out_fields = Some(fields(o, &xscope)?);
            }
            Ok(b)
        })
        .collect::<Result<Vec<_>, String>>()?;
    let mut post = Vec::new();
    let mut outs = Vec::new();
    for r in &s.outs {
        for reg in std::iter::once(r.reg).chain(r.hi) {
            if target.fixed_at_call(reg) {
                return Err(format!(
                    "'out' may not type {} (fixed by the calling convention)",
                    target.reg_name(reg)
                ));
            }
            if outs.iter().any(|(q, _): &(Reg, Lin)| *q == reg)
                || (r.hi == Some(reg) && reg == r.reg)
            {
                return Err(format!(
                    "register {} typed twice in 'out'",
                    target.reg_name(reg)
                ));
            }
        }
        if let Some(hi) = r.hi {
            let e = r.expr.as_ref().map(|e| lin(e, &xscope)).transpose()?;
            let (binds, facts, vars) =
                register_pair(target, r, hi, e, false, names, &mut src_names)?;
            out_vars.extend(vars);
            post.extend(facts);
            outs.extend(binds);
            continue;
        }
        let e = match &r.expr {
            Some(e) => lin(e, &xscope)?,
            None => {
                let v = names.fresh(target.reg_name(r.reg));
                src_names.insert(v, target.reg_name(r.reg).to_string());
                out_vars.push(v);
                Lin::var(v)
            }
        };
        if let Some(k) = r.range {
            post.push(range_fact(k, &e));
        }
        outs.push((r.reg, e));
    }
    let give = s
        .give
        .iter()
        .map(|c| cap(c, &xscope))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|m| format!("in 'give': {m}"))?;
    for g in &give {
        if let CapKind::Bytes { mode: Mode::Ro, .. } = g.kind {
            return Err("only 'rw' byte capabilities and tokens can be given (note, 戻り)".into());
        }
    }
    for f in &s.post {
        post.push(formula(f, &xscope)?);
    }
    let stack = s.stack.unwrap_or(0);
    if stack < 0 {
        return Err("negative stack".into());
    }
    let frame = match &s.frame {
        None => None,
        Some(fr) => {
            let f = Frame {
                size: fr.size,
                slots: fr.slots.clone(),
                addr: fr.addr.clone(),
                pre: fr.pre,
            };
            check_frame(&f, stack)?;
            Some(f)
        }
    };
    Ok(Sig {
        name: s.name.clone(),
        kind: s.kind,
        partial: s.partial,
        exits: s.exits,
        params,
        ins,
        borrow,
        take,
        pre,
        out_vars,
        outs,
        give,
        post,
        stack,
        frame,
        syscall: false,
        line,
        src_names,
    })
}

/// S4 and the frame part of S3.
fn check_frame(f: &Frame, stack: i128) -> Result<(), String> {
    if f.size <= 0 || f.size % 16 != 0 {
        return Err(format!(
            "frame size {} must be a positive multiple of 16",
            f.size
        ));
    }
    if f.size > stack {
        return Err(format!("frame size {} exceeds 'stack {}'", f.size, stack));
    }
    if f.pre != 0 && (f.pre < 0 || f.pre >= f.size || f.pre % 16 != 0) {
        return Err(format!(
            "frame split {} must be a positive multiple of 16 below the size {}",
            f.pre, f.size
        ));
    }
    let mut ranges: Vec<(i128, i128)> = Vec::new();
    for k in &f.slots {
        if k % 8 != 0 || *k < 0 || k + 8 > f.size {
            return Err(format!("slot {k} must be a multiple of 8 inside the frame"));
        }
        ranges.push((*k, 8));
    }
    for (o, l) in &f.addr {
        if *o < 0 || *l <= 0 || o + l > f.size {
            return Err(format!(
                "address-taken range [{o}, {}) must be non-empty and inside the frame",
                o + l
            ));
        }
        ranges.push((*o, *l));
    }
    ranges.sort();
    for w in ranges.windows(2) {
        if w[0].0 + w[0].1 > w[1].0 {
            return Err(format!("frame ranges at {} and {} overlap", w[0].0, w[1].0));
        }
    }
    Ok(())
}

/// The syscall signatures (note, システムコール).
pub fn syscall_sig(num: i128, names: &mut Names) -> Option<Sig> {
    let text = match num {
        // Env.lean's relation: an error −e with 1 ≤ e ≤ 4095, or a count
        // r ≤ min(n, MAX_RW_COUNT); a write of n ≥ 1 bytes accepts at least one.
        63 => {
            "fn sys_read [b, n] in a1: int(b), a2: int(n) borrow b ↦ bytes[n] rw where 0 ≤ n < 2^64 out a0: int(r) where −4095 ≤ r ≤ −1 ∨ (0 ≤ r ≤ n ∧ r ≤ 0x7ffff000)"
        }
        64 => {
            "fn sys_write [b, n] in a1: int(b), a2: int(n) borrow b ↦ bytes[n] ro where 0 ≤ n < 2^64 out a0: int(r) where −4095 ≤ r ≤ −1 ∨ (0 ≤ r ≤ n ∧ r ≤ 0x7ffff000 ∧ (n ≥ 1 ⇒ r ≥ 1))"
        }
        _ => return None,
    };
    let crate::language::syntax::Annot::Sig(s) = crate::language::syntax::parse_annot(text).ok()?
    else {
        return None;
    };
    let mut sig = resolve(&s, 0, names).ok()?;
    sig.syscall = true;
    Some(sig)
}

#[cfg(test)]
mod pair_tests {
    use super::*;
    use crate::language::syntax::{Annot, parse_annot_for};
    use crate::target::Target;

    fn resolve_text(text: &str, target: Target) -> Result<Sig, String> {
        let Annot::Sig(s) = parse_annot_for(text, target)? else {
            panic!("not a signature")
        };
        resolve_for(&s, 1, &mut Names::default(), &Scope::new(), target)
    }

    #[test]
    fn pair_binds_both_words() {
        let s = resolve_text(
            "fn f [a, x] in r0: int(a), r2:r3: u64(x) out r0:r1: int stack 0",
            Target::Thumb,
        )
        .unwrap();
        let regs: Vec<u8> = s.ins.iter().map(|(r, _)| r.0).collect();
        assert_eq!(regs, vec![0, 2, 3]);
        let outs: Vec<u8> = s.outs.iter().map(|(r, _)| r.0).collect();
        assert_eq!(outs, vec![0, 1]);
        // lo, hi bounds, the value relation, the u64 range
        assert_eq!(s.pre.len(), 6);
    }

    #[test]
    fn pair_rejects_non_aapcs_pairs() {
        for (text, what) in [
            ("fn f [x] in r1:r2: u64(x) stack 0", "odd low register"),
            ("fn f [x] in r0:r2: u64(x) stack 0", "not consecutive"),
            ("fn f [x] in r1:r0: u64(x) stack 0", "reversed"),
            (
                "fn f [x] in r3:r4: u64(x) stack 0",
                "past the argument registers",
            ),
            (
                "fn f [x] in r4:r5: u64(x) stack 0",
                "past the argument registers",
            ),
            ("fn f [x] in r0:r0: u64(x) stack 0", "same register"),
            (
                "fn f [x] in r0:r1: u64(x) out r2:r3: u64(x) stack 0",
                "result not in r0:r1",
            ),
            (
                "fn f [x, y] in r0:r1: u64(x), r1: int(y) stack 0",
                "register typed twice",
            ),
        ] {
            assert!(
                resolve_text(text, Target::Thumb).is_err(),
                "accepted ({what}): {text}"
            );
        }
    }

    #[test]
    fn pair_is_thumb_only() {
        assert!(parse_annot_for("fn f [x] in x0:x1: u64(x) stack 0", Target::Aarch64).is_err());
        assert!(parse_annot_for("fn f [x] in a0:a1: u64(x) stack 0", Target::Riscv64).is_err());
    }
}
