//! Rewrite lemmas: facts about machine words that the checker may use while it builds the term
//! graph, for rewrites its own normal forms do not cover (a product of pre-shifted operands, a
//! column sum split at a bit, …).
//!
//! A lemma is an equation between two word expressions over variables, under bounds on the
//! variables:
//!
//! ```text
//! (lemma mulhu_pre13
//!   (vars x y)
//!   (when (< x 2^58) (< y 2^57))
//!   (lhs (mulhu (* 64 x) (* 128 y)))
//!   (rhs (+ (* 8192 (mulhu x y)) (srl (mul x y) 51))))
//! ```
//!
//! Expressions: a variable, a number (`2^k` allowed), `(+ e …)`, `(- e e)`, `(* K e)` (a
//! constant factor), `(shl e K)`, `(srl e K)`, `(sra e K)`, and the two-operand operations
//! `mul mulhu mulh and or xor`. When an operation the left side's head names is about to be
//! built and its operands match (a `(* K v)` operand matches a value that `K` divides exactly),
//! and the bounds analysis shows every `(< v N)`, the right side is built instead.
//!
//! Who vouches for a lemma: the SMT solver (checked at load time), or a Lean proof the file names
//! with `(proof lean FILE THEOREM)` and `--lean-check` has Lean check at the lemma's statement
//! (`lean_check`), or nobody yet: the verdict is then conditional on it, and the tool prints the
//! Lean statement to prove.

use crate::checker::straight_line::{Graph, V};
use std::collections::HashMap;

#[derive(Clone, Debug)]
pub enum E {
    Var(usize),
    Num(u64),
    Add(Vec<E>),
    Sub(Box<E>, Box<E>),
    Scale(u64, Box<E>),
    Op(&'static str, Vec<E>),
    OpK(&'static str, Box<E>, u64),
}

#[derive(Clone, Debug)]
pub struct Lemma {
    pub name: String,
    pub vars: Vec<String>,
    /// `(variable, N)`: the variable is below `N`.
    pub hyps: Vec<(usize, u128)>,
    pub lhs: E,
    pub rhs: E,
    /// Proved by the SMT solver (`Some(true)`), not proved (`Some(false)`), or not yet asked.
    pub smt: Option<bool>,
    /// `(proof lean FILE THEOREM)`: a Lean proof is claimed (the file, resolved against the
    /// lemma file's directory, and the theorem's name).
    pub proof: Option<(String, String)>,
    /// The claimed Lean proof was checked (Lean accepted the theorem at the lemma's statement).
    pub lean_ok: bool,
}

// ------------------------------------------------------------------------------- parsing

#[derive(Debug, Clone)]
enum Sx {
    A(String),
    L(Vec<Sx>),
}

fn sexps(src: &str) -> Result<Vec<Sx>, String> {
    let mut toks: Vec<String> = Vec::new();
    for line in src.lines() {
        let line = line.split(';').next().unwrap_or("");
        let mut cur = String::new();
        for ch in line.chars() {
            if ch == '(' || ch == ')' || ch.is_whitespace() {
                if !cur.is_empty() {
                    toks.push(std::mem::take(&mut cur));
                }
                if !ch.is_whitespace() {
                    toks.push(ch.to_string());
                }
            } else {
                cur.push(ch);
            }
        }
        if !cur.is_empty() {
            toks.push(cur);
        }
    }
    let mut out = Vec::new();
    let mut stack: Vec<Vec<Sx>> = Vec::new();
    for t in toks {
        match t.as_str() {
            "(" => stack.push(Vec::new()),
            ")" => {
                let l = stack.pop().ok_or("unbalanced )")?;
                match stack.last_mut() {
                    Some(top) => top.push(Sx::L(l)),
                    None => out.push(Sx::L(l)),
                }
            }
            _ => match stack.last_mut() {
                Some(top) => top.push(Sx::A(t)),
                None => return Err(format!("stray atom {t}")),
            },
        }
    }
    if !stack.is_empty() {
        return Err("unbalanced (".into());
    }
    Ok(out)
}

fn num(s: &str) -> Option<u128> {
    if let Some((b, e)) = s.split_once('^') {
        let (b, e): (u128, u32) = (b.parse().ok()?, e.parse().ok()?);
        return b.checked_pow(e);
    }
    if let Some(h) = s.strip_prefix("0x") {
        return u128::from_str_radix(&h.replace('_', ""), 16).ok();
    }
    s.replace('_', "").parse().ok()
}

fn opname(s: &str) -> Option<&'static str> {
    Some(match s {
        "mul" => "mul",
        "mulhu" => "mulhu",
        "mulh" => "mulh",
        "and" => "and",
        "or" => "or",
        "xor" => "xor",
        "srl" => "srl",
        "sra" => "sra",
        _ => return None,
    })
}

fn expr(s: &Sx, vars: &[String]) -> Result<E, String> {
    match s {
        Sx::A(a) => {
            if let Some(i) = vars.iter().position(|v| v == a) {
                Ok(E::Var(i))
            } else {
                let n = num(a).ok_or(format!("unknown name {a}"))?;
                Ok(E::Num(n as u64))
            }
        }
        Sx::L(l) => {
            let head = match l.first() {
                Some(Sx::A(h)) => h.as_str(),
                _ => return Err("expression without an operator".into()),
            };
            let args: Vec<&Sx> = l[1..].iter().collect();
            let k = |i: usize| -> Result<u64, String> {
                match args.get(i) {
                    Some(Sx::A(a)) => num(a)
                        .map(|n| n as u64)
                        .ok_or(format!("not a constant: {a}")),
                    _ => Err(format!("{head}: a constant expected")),
                }
            };
            Ok(match head {
                "+" => E::Add(
                    args.iter()
                        .map(|a| expr(a, vars))
                        .collect::<Result<_, _>>()?,
                ),
                "-" if args.len() == 2 => E::Sub(
                    Box::new(expr(args[0], vars)?),
                    Box::new(expr(args[1], vars)?),
                ),
                "*" if args.len() == 2 => E::Scale(k(0)?, Box::new(expr(args[1], vars)?)),
                "shl" if args.len() == 2 => E::Scale(1u64 << k(1)?, Box::new(expr(args[0], vars)?)),
                "srl" | "sra" if args.len() == 2 => {
                    E::OpK(opname(head).unwrap(), Box::new(expr(args[0], vars)?), k(1)?)
                }
                h if args.len() == 2 && opname(h).is_some() => E::Op(
                    opname(h).unwrap(),
                    vec![expr(args[0], vars)?, expr(args[1], vars)?],
                ),
                _ => return Err(format!("unknown form ({head} …)")),
            })
        }
    }
}

/// Parse a lemma file; `dir` is the directory `(proof lean FILE …)` paths are relative to.
pub fn parse(src: &str, dir: &std::path::Path) -> Result<Vec<Lemma>, String> {
    let mut out = Vec::new();
    for s in sexps(src)? {
        let Sx::L(items) = s else {
            return Err("a lemma is a list".into());
        };
        let (Some(Sx::A(kw)), Some(Sx::A(name))) = (items.first(), items.get(1)) else {
            return Err("(lemma NAME …) expected".into());
        };
        if kw == "goal" {
            // goals proved by hand: for the path checker (`parse_goals`)
            continue;
        }
        if kw != "lemma" {
            return Err(format!("(lemma …) or (goal …) expected, got ({kw} …)"));
        }
        let mut vars: Vec<String> = Vec::new();
        let (mut hyps, mut lhs, mut rhs, mut proof) = (Vec::new(), None, None, None);
        for it in &items[2..] {
            let Sx::L(f) = it else {
                return Err(format!("{name}: a clause is a list"));
            };
            let Some(Sx::A(h)) = f.first() else {
                return Err(format!("{name}: empty clause"));
            };
            match h.as_str() {
                "vars" => {
                    for v in &f[1..] {
                        if let Sx::A(v) = v {
                            vars.push(v.clone());
                        }
                    }
                }
                "when" => {
                    for c in &f[1..] {
                        match c {
                            Sx::L(c) if c.len() == 3 => match (&c[0], &c[1], &c[2]) {
                                (Sx::A(lt), Sx::A(v), Sx::A(n)) if lt == "<" => {
                                    let i = vars
                                        .iter()
                                        .position(|x| x == v)
                                        .ok_or(format!("{name}: unknown {v}"))?;
                                    hyps.push((i, num(n).ok_or(format!("{name}: bad bound {n}"))?));
                                }
                                _ => return Err(format!("{name}: only (< VAR N) conditions")),
                            },
                            _ => return Err(format!("{name}: only (< VAR N) conditions")),
                        }
                    }
                }
                "lhs" => lhs = Some(expr(&f[1], &vars)?),
                "rhs" => rhs = Some(expr(&f[1], &vars)?),
                "proof" => match &f[1..] {
                    [Sx::A(how), Sx::A(file), Sx::A(thm)] if how == "lean" => {
                        proof = Some((dir.join(file).to_string_lossy().into_owned(), thm.clone()));
                    }
                    _ => return Err(format!("{name}: (proof lean FILE THEOREM) expected")),
                },
                o => return Err(format!("{name}: unknown clause {o}")),
            }
        }
        let (Some(lhs), Some(rhs)) = (lhs, rhs) else {
            return Err(format!("{name}: lhs and rhs needed"));
        };
        if !matches!(lhs, E::Op(..) | E::OpK(..)) {
            return Err(format!("{name}: the left side must be an operation"));
        }
        out.push(Lemma {
            name: name.clone(),
            vars,
            hyps,
            lhs,
            rhs,
            smt: None,
            proof,
            lean_ok: false,
        });
    }
    Ok(out)
}

/// A goal of the path checker proved by hand (docs/implementation/relational-checker.md, "Hand-supplied lemmas and
/// goals"): literals no environment satisfies, as a Lean term of type `List (Tm × Bool)`.
///
/// ```text
/// (goal rq_sat
///   (lits [(.br .beq (.var 10) (.lit 0x0#64), false), …])
///   (proof lean requant.lean rq_sat))
/// ```
#[derive(Clone, Debug)]
pub struct Goal {
    pub name: String,
    pub lits: String,
    /// `(proof lean FILE THEOREM)`, the file resolved against the lemma file's directory.
    pub proof: Option<(String, String)>,
}

fn sx_text(x: &Sx) -> String {
    match x {
        Sx::A(a) => a.clone(),
        Sx::L(l) => format!("({})", l.iter().map(sx_text).collect::<Vec<_>>().join(" ")),
    }
}

/// The `(goal …)` items of a lemma file (its `(lemma …)` items are `parse`'s).
pub fn parse_goals(src: &str, dir: &std::path::Path) -> Result<Vec<Goal>, String> {
    let mut out = Vec::new();
    for s in sexps(src)? {
        let Sx::L(items) = s else {
            return Err("a lemma is a list".into());
        };
        let (Some(Sx::A(kw)), Some(Sx::A(name))) = (items.first(), items.get(1)) else {
            return Err("(goal NAME …) expected".into());
        };
        if kw != "goal" {
            continue;
        }
        let (mut lits, mut proof) = (None, None);
        for it in &items[2..] {
            let Sx::L(f) = it else {
                return Err(format!("{name}: a clause is a list"));
            };
            match f.first() {
                Some(Sx::A(h)) if h == "lits" => {
                    lits = Some(f[1..].iter().map(sx_text).collect::<Vec<_>>().join(" "));
                }
                Some(Sx::A(h)) if h == "proof" => match &f[1..] {
                    [Sx::A(how), Sx::A(file), Sx::A(thm)] if how == "lean" => {
                        proof = Some((dir.join(file).to_string_lossy().into_owned(), thm.clone()));
                    }
                    _ => return Err(format!("{name}: (proof lean FILE THEOREM) expected")),
                },
                _ => {
                    return Err(format!(
                        "{name}: (lits …) or (proof lean FILE THEOREM) expected"
                    ));
                }
            }
        }
        let lits = lits.ok_or(format!("{name}: (lits …) needed"))?;
        // This fragment also goes into the independently compiled expected
        // statement. Accept only generated constructor terms and literals.
        let ident =
            |id: &str| !id.is_empty() && id.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_');
        let token = |x: &str| {
            matches!(x, "true" | "false")
                || x.strip_prefix('.').is_some_and(ident)
                || x.strip_prefix("NoCompiler.")
                    .is_some_and(|q| q.split('.').all(ident))
                || (x.starts_with(|c: char| c.is_ascii_digit())
                    && x.bytes()
                        .all(|c| c.is_ascii_hexdigit() || matches!(c, b'x' | b'#')))
        };
        if !ident(name)
            || proof
                .as_ref()
                .is_some_and(|(_, t)| !t.split('.').all(ident))
            || !lits
                .split([' ', '(', ')', '[', ']', ','])
                .filter(|x| !x.is_empty())
                .all(token)
        {
            return Err(format!("{name}: invalid hand goal syntax"));
        }
        out.push(Goal {
            name: name.clone(),
            lits,
            proof,
        });
    }
    Ok(out)
}

// ------------------------------------------------------------------------------- matching

/// `v = k·x` for some value `x` that the division gives exactly (every coefficient and the
/// constant of `v` divisible by `k`'s power of two; its odd part inverted modulo 2^64).
fn divide(g: &mut Graph, v: V, k: u64) -> Option<V> {
    if k == 0 {
        return None;
    }
    let s = k.trailing_zeros();
    let odd = k >> s;
    // the inverse of an odd number modulo 2^64 (Newton's iteration)
    let mut inv: u64 = odd;
    for _ in 0..6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(odd.wrapping_mul(inv)));
    }
    let l = g.get(v).clone();
    let low = (1u64 << s).wrapping_sub(1);
    if s > 0 && (l.c & low != 0 || l.t.iter().any(|(_, c)| c & low != 0)) {
        return None;
    }
    let div = |c: u64| (c >> s).wrapping_mul(inv);
    let t: Vec<_> = l.t.iter().map(|&(a, c)| (a, div(c))).collect();
    Some(g.lin(crate::checker::straight_line::Lin { c: div(l.c), t }))
}

fn bind(env: &mut [Option<V>], i: usize, v: V) -> bool {
    match env[i] {
        Some(w) => w == v,
        None => {
            env[i] = Some(v);
            true
        }
    }
}

/// Match a pattern against a value (as built so far).
fn pmatch(g: &mut Graph, p: &E, v: V, env: &mut [Option<V>]) -> bool {
    match p {
        E::Var(i) => bind(env, *i, v),
        E::Num(k) => g.as_const(v) == Some(*k),
        E::Scale(k, q) => match divide(g, v, *k) {
            Some(x) => pmatch(g, q, x, env),
            None => false,
        },
        E::Op(name, ps) => match g.single_atom(v) {
            Some(crate::checker::straight_line::Atom::Op(n, xs))
                if n == *name && xs.len() == ps.len() =>
            {
                args_match(g, name, ps, &xs, env)
            }
            _ => false,
        },
        E::OpK(name, q, k) => match g.single_atom(v) {
            Some(crate::checker::straight_line::Atom::OpK(n, x, kk)) if n == *name && kk == *k => {
                pmatch(g, q, x, env)
            }
            _ => false,
        },
        E::Add(_) | E::Sub(..) => false,
    }
}

fn commutative(name: &str) -> bool {
    matches!(name, "mul" | "mulhu" | "mulh" | "and" | "or" | "xor")
}

fn args_match(g: &mut Graph, name: &str, ps: &[E], xs: &[V], env: &mut [Option<V>]) -> bool {
    let save = env.to_vec();
    if ps.iter().zip(xs).all(|(p, &x)| pmatch(g, p, x, env)) {
        return true;
    }
    env.copy_from_slice(&save);
    if commutative(name) && ps.len() == 2 {
        if pmatch(g, &ps[0], xs[1], env) && pmatch(g, &ps[1], xs[0], env) {
            return true;
        }
        env.copy_from_slice(&save);
    }
    false
}

/// Build an expression's value.
pub fn build(g: &mut Graph, e: &E, env: &[V]) -> V {
    match e {
        E::Var(i) => env[*i],
        E::Num(k) => g.konst(*k),
        E::Add(es) => {
            let mut acc = g.konst(0);
            for x in es {
                let y = build(g, x, env);
                acc = g.add(acc, y);
            }
            acc
        }
        E::Sub(a, b) => {
            let (a, b) = (build(g, a, env), build(g, b, env));
            g.sub(a, b)
        }
        E::Scale(k, a) => {
            let a = build(g, a, env);
            g.scale(a, *k)
        }
        E::Op(n, xs) => {
            let (a, b) = (build(g, &xs[0], env), build(g, &xs[1], env));
            g.op2(n, a, b, commutative(n))
        }
        E::OpK(n, a, k) => {
            let a = build(g, a, env);
            g.opk(n, a, *k)
        }
    }
}

/// The first lemma that rewrites the operation `name args` (two operands, or one and a
/// constant `k`), as the value to use instead.
pub fn rewrite(g: &mut Graph, name: &str, args: &[V], k: Option<u64>) -> Option<V> {
    let lemmas = g.lemmas.clone();
    for (li, lm) in lemmas.iter().enumerate() {
        let mut env: Vec<Option<V>> = vec![None; lm.vars.len()];
        let ok = match (&lm.lhs, k) {
            (E::Op(n, ps), None) if *n == name && ps.len() == args.len() => {
                args_match(g, n, ps, args, &mut env)
            }
            (E::OpK(n, p, kk), Some(k)) if *n == name && *kk == k => {
                pmatch(g, p, args[0], &mut env)
            }
            _ => false,
        };
        if !ok || env.iter().any(|x| x.is_none()) {
            continue;
        }
        let env: Vec<V> = env.into_iter().map(|x| x.unwrap()).collect();
        if !lm.hyps.iter().all(|&(i, n)| g.bound_v(env[i]) < n) {
            continue;
        }
        *g.used.entry(lm.name.clone()).or_insert(0) += 1;
        let _ = li;
        return Some(build(g, &lm.rhs, &env));
    }
    None
}

// ------------------------------------------------------------------------------- checking

/// Check each lemma with the SMT solver: both sides built in a graph of their own over the
/// variables (with their bounds), then the usual query.
pub fn check_lemmas(lemmas: &mut [Lemma]) {
    for lm in lemmas.iter_mut() {
        let mut g = Graph::default();
        let mut env = Vec::new();
        let mut vb: HashMap<crate::checker::straight_line::A, u128> = HashMap::new();
        for i in 0..lm.vars.len() {
            let v = g.var(i as u8);
            let a = g.get(v).t[0].0;
            let b = lm
                .hyps
                .iter()
                .filter(|h| h.0 == i)
                .map(|h| h.1 - 1)
                .min()
                .unwrap_or(u64::MAX as u128);
            vb.insert(a, b);
            env.push(v);
        }
        g.var_bounds = vb.clone();
        let l = build(&mut g, &lm.lhs, &env);
        let r = build(&mut g, &lm.rhs, &env);
        let (_, mut ba) = crate::checker::straight_line::bounds(&g, None);
        for (a, b) in vb {
            ba.insert(a, b);
        }
        lm.smt = Some(l == r || crate::checker::straight_line::smt_equal(&g, l, r, &ba));
    }
}

/// The lemma's statement as a Lean proposition over the machine's words (`NoCompiler.Word`
/// = `BitVec 64`, `mulhu` = `NoCompiler.mulhUU`), with `open NoCompiler`: the variables, then one
/// hypothesis `x.toNat < N` per bound, in the order given.
pub fn lean_prop(lm: &Lemma) -> String {
    let (binders, hyps, body) = lean_parts(lm);
    let hyps: String = hyps.iter().map(|h| format!("{h} → ")).collect();
    format!("∀ ({binders} : BitVec 64), {hyps}{body}")
}

fn lean_parts(lm: &Lemma) -> (String, Vec<String>, String) {
    fn e(x: &E, vars: &[String]) -> String {
        match x {
            E::Var(i) => vars[*i].clone(),
            E::Num(k) => format!("({k} : BitVec 64)"),
            E::Add(es) => format!(
                "({})",
                es.iter()
                    .map(|y| e(y, vars))
                    .collect::<Vec<_>>()
                    .join(" + ")
            ),
            E::Sub(a, b) => format!("({} - {})", e(a, vars), e(b, vars)),
            E::Scale(k, a) => format!("(({k} : BitVec 64) * {})", e(a, vars)),
            E::OpK(n, a, k) => match *n {
                "srl" => format!("({} >>> {k})", e(a, vars)),
                _ => format!("({}.sshiftRight {k})", e(a, vars)),
            },
            E::Op(n, xs) => match *n {
                "mul" => format!("({} * {})", e(&xs[0], vars), e(&xs[1], vars)),
                "and" => format!("({} &&& {})", e(&xs[0], vars), e(&xs[1], vars)),
                "or" => format!("({} ||| {})", e(&xs[0], vars), e(&xs[1], vars)),
                "xor" => format!("({} ^^^ {})", e(&xs[0], vars), e(&xs[1], vars)),
                "mulhu" => format!("(mulhUU {} {})", e(&xs[0], vars), e(&xs[1], vars)),
                m => format!("({m} {} {})", e(&xs[0], vars), e(&xs[1], vars)),
            },
        }
    }
    let hyps = lm
        .hyps
        .iter()
        .map(|(i, n)| format!("{}.toNat < {n}", lm.vars[*i]))
        .collect();
    (
        lm.vars.join(" "),
        hyps,
        format!("{} = {}", e(&lm.lhs, &lm.vars), e(&lm.rhs, &lm.vars)),
    )
}

/// The lemma as a Lean theorem with a `sorry` slot (for a proof by `bv_decide`, `omega`, or by
/// hand); a proof of it can be named in the lemma file with `(proof lean FILE THEOREM)`.
pub fn lean_statement(lm: &Lemma) -> String {
    let (binders, hyps, body) = lean_parts(lm);
    let hyps: String = hyps
        .iter()
        .zip(&lm.hyps)
        .map(|(h, (i, _))| format!("\n    (h_{} : {h})", lm.vars[*i]))
        .collect();
    format!(
        "theorem {} ({binders} : BitVec 64){hyps} :\n    {body} := by\n  sorry",
        lm.name
    )
}

/// A Lean file that holds each claimed proof at its lemma's statement: the proof files' text,
/// each in a namespace of its own, then `example : STATEMENT := @NS.THEOREM` per lemma (so Lean
/// checks both that the theorem exists and that it states this lemma, up to definitional
/// unfolding). `None` when no lemma claims a proof.
pub fn lean_check_file(lemmas: &[Lemma]) -> Result<Option<String>, String> {
    let mut files: Vec<String> = Vec::new();
    for lm in lemmas {
        if let Some((f, _)) = &lm.proof {
            if !files.contains(f) {
                files.push(f.clone());
            }
        }
    }
    if files.is_empty() {
        return Ok(None);
    }
    let mut imports = vec!["import NoCompiler.ISA.RV64.Machine".to_string()];
    let mut bodies = String::new();
    for (i, f) in files.iter().enumerate() {
        let src = std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?;
        let mut body = String::new();
        for line in src.lines() {
            if line.trim_start().starts_with("import ") {
                if !imports.contains(&line.trim().to_string()) {
                    imports.push(line.trim().to_string());
                }
            } else {
                body.push_str(line);
                body.push('\n');
            }
        }
        bodies.push_str(&format!(
            "namespace RelProof{i}\nopen NoCompiler NoCompiler.ISA.RV64\n{body}\nend RelProof{i}\n\n"
        ));
    }
    let mut out = format!(
        "{}\n\n{bodies}open NoCompiler NoCompiler.ISA.RV64\n\n",
        imports.join("\n")
    );
    for lm in lemmas {
        if let Some((f, thm)) = &lm.proof {
            let i = files.iter().position(|x| x == f).unwrap();
            out.push_str(&format!(
                "-- lemma {n}\ntheorem RelLemma.{n} : {} := @RelProof{i}.{thm}\n#print axioms RelLemma.{n}\n\n",
                lean_prop(lm),
                n = lm.name
            ));
        }
    }
    Ok(Some(out))
}

thread_local! {
    /// The axioms the checked Lean proofs use (after `lean_check`).
    pub static LEAN_AXIOMS: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Compile named rewrites outside the checker and independently compare
/// their conjunction with the propositions derived from parsed patterns.
pub(crate) fn audit_rules(
    explicit_check: bool,
    lemmas: &[Lemma],
    lean_dir: &std::path::Path,
    tmp: &std::path::Path,
) -> Result<Vec<String>, String> {
    let Some(text) = lean_check_file(lemmas)? else {
        return Ok(vec![]);
    };
    let mut statement = "True".to_owned();
    let mut proof = "True.intro".to_owned();
    for lm in lemmas.iter().rev().filter(|l| l.proof.is_some()) {
        if std::iter::once(&lm.name)
            .chain(&lm.vars)
            .any(|id| id.is_empty() || !id.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
        {
            return Err("invalid rewrite identifier".into());
        }
        statement = format!("({}) ∧ {statement}", lean_prop(lm));
        proof = format!("And.intro (@RelLemma.{}) ({proof})", lm.name);
    }
    use crate::checker::general::{FactKind, audit_facts};
    audit_facts(
        tmp,
        lean_dir,
        nocompiler_proof::axioms::kernel_only(),
        if explicit_check {
            FactKind::CheckRewrite
        } else {
            FactKind::Rewrite
        },
        &text,
        statement,
        proof,
    )
}

pub fn lean_check(lemmas: &mut [Lemma], lean_dir: &std::path::Path) -> Result<(), String> {
    let tmp = tempfile::tempdir().map_err(|e| e.to_string())?;
    let axioms = audit_rules(true, lemmas, lean_dir, tmp.path())?;
    LEAN_AXIOMS.with(|a| *a.borrow_mut() = axioms);
    for lm in lemmas.iter_mut() {
        if lm.proof.is_some() {
            lm.lean_ok = true;
        }
    }
    Ok(())
}

/// The lemma as a Lean `ISA.RV64.Rel.DagN.Rule` term (for the Lean checker's certificate), or why not.
pub fn lean_rule(lm: &Lemma) -> Result<String, String> {
    fn pat(x: &E) -> Result<String, String> {
        Ok(match x {
            E::Var(i) => format!("(.var {i})"),
            E::Num(k) => format!("(.num {k:#x}#64)"),
            E::Add(es) => {
                let mut it = es.iter();
                let mut acc = pat(it.next().ok_or("empty sum")?)?;
                for e in it {
                    acc = format!("(.add {acc} {})", pat(e)?);
                }
                acc
            }
            E::Sub(a, b) => format!("(.sub {} {})", pat(a)?, pat(b)?),
            E::Scale(k, a) => format!("(.scale {k:#x}#64 {})", pat(a)?),
            E::OpK("srl", a, k) => format!("(.srl {} {k})", pat(a)?),
            E::OpK(n, ..) => return Err(format!("{n} is not supported by the Lean checker")),
            E::Op(n, xs) => format!("(.op .{n} {} {})", pat(&xs[0])?, pat(&xs[1])?),
        })
    }
    let hyps: Vec<String> = lm.hyps.iter().map(|(i, n)| format!("({i}, {n})")).collect();
    Ok(format!(
        "{{ name := \"{}\", nvars := {}, hyps := [{}], lhs := {}, rhs := {} }}",
        lm.name,
        lm.vars.len(),
        hyps.join(", "),
        pat(&lm.lhs)?,
        pat(&lm.rhs)?
    ))
}
