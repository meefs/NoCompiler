//! Entry requirements written in C or C++ source and carried through the compiler.
//!
//! Clang keeps `__attribute__((annotate("...")))` on a function in the IR's
//! `llvm.global.annotations`. NoCompiler reads strings of this form:
//!
//! ```text
//! nocompiler.borrow <param> <bytes> ro|rw   the caller lends <bytes> bytes at <param>
//! nocompiler.borrow <param>-><field> <n> ro|rw   (Thumb) and <n> bytes at the pointer stored in
//!                                          field <field> of the struct <param> points to
//! nocompiler.align <param> <n>              <param> is a multiple of <n>
//! nocompiler.inband <param> <h> be32@<k> <t> the caller lends a read-only <h>-byte header at
//!                                            <param> and a read-only body whose length <t> is
//!                                            the big-endian 32-bit header field at offset <k>
//! nocompiler.ensures <formula>               on return, <formula> holds; it may name the
//!                                            parameters, `result` and an `inband` length
//! nocompiler.requires <formula>              on entry, <formula> holds; it may name the
//!                                            integer and pointer parameters
//! nocompiler.disjoint <param> <other>        the bytes borrowed at <param> and at <other> (a
//!                                            parameter with a `borrow`, or a static object the
//!                                            function addresses) do not overlap
//! nocompiler.inv <k> <facts> [decreases <m>]  facts at the head of the function's <k>-th loop
//!                                            (in address order, from 1) over the parameters and
//!                                            the registers there (`r0`..`r12`, `lr`)
//! ```
//!
//! An `inv` is conjoined with the generated invariant of that loop, which the checker then
//! checks like any invariant: a wrong one is rejected, never assumed. It is keyed by loop order
//! and names registers because the optimized code's loops and variables need not be the
//! source's (a source index often becomes a pointer and a down-counter).
//!
//! A `requires` formula is part of the entry contract: the function is checked under it and
//! every checked caller must establish it at the call.
//!
//! The `inband` form is a contract over a value stored in the borrowed bytes. It is
//! only taken from an explicit annotation, never inferred.
//!
//! `<bytes>` is an affine expression over the integer parameters by source name, such as
//! `8*n` or `n + 4`. A requirement is a contract the caller must meet. The checker
//! verifies the function against it, as for any other entry contract.
use crate::contract_ir::{Expr, Input};
use std::collections::BTreeMap;

pub const PREFIX: &str = "nocompiler.";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Borrow {
    pub bytes: Expr,
    pub write: bool,
}

/// The other side of a `disjoint` annotation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Other {
    Param(usize),
    /// A static object of the image, by symbol name.
    Symbol(String),
}

/// Facts for the head of one loop (`nocompiler.inv`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopInv {
    /// The loop, from 1, in address order.
    pub index: usize,
    pub facts: String,
    pub measure: Option<String>,
}

/// A header whose big-endian 32-bit field gives the length of the body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Inband {
    pub header: u64,
    pub offset: u64,
    /// The name the length has in `ensures`.
    pub name: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Requirements {
    pub borrows: BTreeMap<usize, Borrow>,
    /// Thumb nested borrows `borrow p->f N ro|rw`: the bytes at the pointer stored in field `f`
    /// of the struct parameter `p` points to, by (parameter, field name): (bytes, writable).
    pub nested: BTreeMap<(usize, String), (u64, bool)>,
    pub alignment: BTreeMap<usize, u64>,
    pub inband: BTreeMap<usize, Inband>,
    /// The exit condition, in the typed formula syntax over source names.
    pub ensures: Option<String>,
    /// Entry conditions, in the typed formula syntax over source names.
    pub requires: Vec<String>,
    /// Pairs of borrowed regions that do not overlap.
    pub disjoint: Vec<(usize, Other)>,
    /// Loop invariant facts by loop order.
    pub invariants: Vec<LoopInv>,
    /// The source parameter names, for `ensures` and `requires`.
    pub params: Vec<String>,
    pub errors: Vec<String>,
}

fn affine(text: &str, params: &[String]) -> Result<Expr, String> {
    let text: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    if text.is_empty() {
        return Err("empty expression".into());
    }
    let mut expr = Expr::constant(0);
    let mut rest = text.as_str();
    while !rest.is_empty() {
        let sign = if let Some(r) = rest.strip_prefix('-') {
            rest = r;
            -1
        } else {
            rest = rest.strip_prefix('+').unwrap_or(rest);
            1
        };
        let end = rest.find(['+', '-']).unwrap_or(rest.len());
        let (term, tail) = rest.split_at(end);
        rest = tail;
        let mut coefficient: i128 = sign;
        let mut input = None;
        for factor in term.split('*') {
            if let Ok(value) = factor.parse::<i128>() {
                coefficient = coefficient
                    .checked_mul(value)
                    .ok_or("coefficient overflow")?;
            } else if let Some(index) = params.iter().position(|p| p == factor) {
                if input.replace(index).is_some() {
                    return Err(format!("nonlinear term {term}"));
                }
            } else {
                return Err(format!("unknown parameter {factor}"));
            }
        }
        let term = match input {
            Some(index) => Expr::input(Input::Value(index)).scale(coefficient),
            None => Some(Expr::constant(coefficient)),
        }
        .ok_or("coefficient overflow")?;
        expr = expr.add(&term, 1).ok_or("coefficient overflow")?;
    }
    Ok(expr)
}

/// `r0`..`r12` or `lr`: the register's number.
fn register(name: &str) -> Option<u8> {
    if name == "lr" {
        return Some(14);
    }
    let n: u8 = name.strip_prefix('r')?.parse().ok()?;
    (n <= 12 && name == format!("r{n}")).then_some(n)
}

/// Conjoin `inv`s with the generated loop invariants `points` (`#: inv` lines by line, in
/// address order). `names` maps source parameter names to the contract's. A register the
/// generated invariant binds (`rK: int(T)`) stands for `T`; another one is bound to a new name.
pub fn conjoin_invariants(
    points: &mut std::collections::BTreeMap<usize, String>,
    invariants: &[LoopInv],
    names: &BTreeMap<String, String>,
) -> Result<(), String> {
    let heads: Vec<usize> = points
        .iter()
        .filter(|(_, text)| text.trim_start().starts_with("#: inv "))
        .map(|(&line, _)| line)
        .collect();
    for inv in invariants {
        let line = *heads
            .get(inv.index - 1)
            .ok_or_else(|| format!("inv {}: the function has {} loops", inv.index, heads.len()))?;
        let text = points.get_mut(&line).expect("a head");
        *text = conjoin(text, inv, names)?;
    }
    Ok(())
}

fn conjoin(text: &str, inv: &LoopInv, names: &BTreeMap<String, String>) -> Result<String, String> {
    let body = text
        .trim_end_matches('\n')
        .trim_start()
        .strip_prefix("#: inv ")
        .ok_or("not an invariant")?;
    let indent = &text[..text.len() - text.trim_start().len()];
    let (vars, rest) = match body.strip_prefix('[') {
        Some(after) => {
            let (vars, rest) = after.split_once(']').ok_or("unclosed variable list")?;
            (
                vars.split(',')
                    .map(|v| v.trim().to_owned())
                    .filter(|v| !v.is_empty())
                    .collect::<Vec<_>>(),
                rest.trim_start(),
            )
        }
        None => (Vec::new(), body),
    };
    let (rest, measure) = match rest.split_once(" decreases ") {
        Some((rest, measure)) => (rest, Some(measure.to_owned())),
        None if rest.starts_with("decreases ") => {
            ("", rest.strip_prefix("decreases ").map(str::to_owned))
        }
        None => (rest, None),
    };
    let (bindings, facts) = match rest.split_once(" where ") {
        Some((bindings, facts)) => (bindings.to_owned(), Some(facts.to_owned())),
        None => (rest.to_owned(), None),
    };
    let mut bindings = split_top(&bindings);
    let mut vars = vars;
    let mut map = names.clone();
    let fresh = |reg: &str, bindings: &mut Vec<String>, vars: &mut Vec<String>| {
        let var = format!("inv{}_{reg}", inv.index);
        bindings.push(format!("{reg}: int({var})"));
        vars.push(var.clone());
        var
    };
    let mentioned = |formula: &str| -> Vec<String> {
        formula
            .split(|c: char| !(c.is_alphanumeric() || c == '_'))
            .filter(|w| register(w).is_some())
            .map(str::to_owned)
            .collect()
    };
    let used: Vec<String> = mentioned(&inv.facts)
        .into_iter()
        .chain(inv.measure.as_deref().map(mentioned).unwrap_or_default())
        .collect();
    for reg in used {
        if map.contains_key(&reg) {
            continue;
        }
        let prefix = format!("{reg}: int(");
        let bound = bindings.iter().find_map(|b| {
            b.strip_prefix(&prefix)?
                .strip_suffix(')')
                .map(str::to_owned)
        });
        let value = match bound {
            Some(term) => format!("({term})"),
            None => fresh(&reg, &mut bindings, &mut vars),
        };
        map.insert(reg, value);
    }
    let rename = |formula: &str| -> Result<String, String> {
        for word in formula.split(|c: char| !(c.is_alphanumeric() || c == '_')) {
            if !word.is_empty()
                && !map.contains_key(word)
                && !word.starts_with(|c: char| c.is_ascii_digit())
            {
                return Err(format!("inv {}: unknown name {word}", inv.index));
            }
        }
        crate::contracts::rename_words(formula, &map)
    };
    let added = rename(&inv.facts)?;
    let facts = match facts {
        Some(facts) => format!("{facts}, {added}"),
        None => added,
    };
    let measure = match &inv.measure {
        Some(m) => Some(rename(m)?),
        None => measure,
    };
    let mut out = format!(
        "{indent}#: inv [{}] {}",
        vars.join(", "),
        bindings.join(", ")
    );
    out.push_str(&format!(" where {facts}"));
    if let Some(measure) = measure {
        out.push_str(&format!(" decreases {measure}"));
    }
    out.push('\n');
    Ok(out)
}

/// Split `a, b, [sp + 0, 4]: int(c)` at the commas outside brackets and parentheses.
fn split_top(text: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut current = String::new();
    for ch in text.chars() {
        match ch {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            _ => {}
        }
        if ch == ',' && depth == 0 {
            parts.push(current.trim().to_owned());
            current.clear();
        } else {
            current.push(ch);
        }
    }
    if !current.trim().is_empty() {
        parts.push(current.trim().to_owned());
    }
    parts
}

/// The first identifier of `formula` that is not a parameter (numbers aside).
fn unknown_name(formula: &str, params: &[String]) -> Option<String> {
    formula
        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .filter(|word| !word.is_empty() && !word.starts_with(|c: char| c.is_ascii_digit()))
        .find(|word| !params.iter().any(|p| p == word))
        .map(str::to_owned)
}

/// Read the annotations of one function with parameter names `params`.
pub fn parse(texts: &[String], params: &[String]) -> Requirements {
    let mut result = Requirements {
        params: params.to_vec(),
        ..Requirements::default()
    };
    for text in texts {
        let Some(body) = text.strip_prefix(PREFIX) else {
            continue;
        };
        if let Some(formula) = body.strip_prefix("ensures ") {
            result.ensures = Some(formula.trim().to_owned());
            continue;
        }
        if let Some(formula) = body.strip_prefix("requires ") {
            let formula = formula.trim();
            if formula.is_empty() {
                result.errors.push(format!("{text}: empty formula"));
            } else if let Some(name) = unknown_name(formula, params) {
                result.errors.push(format!("{text}: unknown name {name}"));
            } else {
                result.requires.push(formula.to_owned());
            }
            continue;
        }
        if let Some(rest) = body.strip_prefix("inv ") {
            let rest = rest.trim();
            let (index, formula) = rest.split_once(char::is_whitespace).unwrap_or((rest, ""));
            let (facts, measure) = match formula.split_once(" decreases ") {
                Some((facts, measure)) => (facts.trim(), Some(measure.trim().to_owned())),
                None => (formula.trim(), None),
            };
            match index.parse::<usize>() {
                Ok(index) if index >= 1 && !facts.is_empty() => {
                    let words = |f: &str| -> Vec<String> {
                        f.split(|c: char| !(c.is_alphanumeric() || c == '_'))
                            .filter(|w| {
                                !w.is_empty() && !w.starts_with(|c: char| c.is_ascii_digit())
                            })
                            .map(str::to_owned)
                            .collect()
                    };
                    let bad = words(facts)
                        .into_iter()
                        .chain(measure.as_deref().map(words).unwrap_or_default())
                        .find(|w| register(w).is_none() && !params.iter().any(|p| p == w));
                    match bad {
                        Some(name) => result.errors.push(format!("{text}: unknown name {name}")),
                        None => result.invariants.push(LoopInv {
                            index,
                            facts: facts.to_owned(),
                            measure,
                        }),
                    }
                }
                _ => result.errors.push(format!(
                    "{text}: expected `inv <k> <facts> [decreases <m>]`, k >= 1"
                )),
            }
            continue;
        }
        let words: Vec<_> = body.split_whitespace().collect();
        let param = |name: &str| {
            params
                .iter()
                .position(|p| p == name)
                .ok_or_else(|| format!("unknown parameter {name}"))
        };
        let parsed = match words.as_slice() {
            ["borrow", path, bytes @ .., mode] if !bytes.is_empty() && path.contains("->") => {
                (|| {
                    let write = match *mode {
                        "ro" => false,
                        "rw" => true,
                        other => return Err(format!("unknown permission {other}")),
                    };
                    let (name, field) = path.split_once("->").expect("an arrow");
                    if field.is_empty() || !field.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                        return Err(format!("invalid field {field}"));
                    }
                    let argument = param(name)?;
                    let bytes: u64 = bytes
                        .join(" ")
                        .parse()
                        .ok()
                        .filter(|&n| n > 0 && n < 1 << 31)
                        .ok_or("a nested borrow takes a constant length")?;
                    result.nested.insert((argument, field.to_owned()), (bytes, write));
                    Ok(())
                })()
            }
            ["borrow", name, bytes @ .., mode] if !bytes.is_empty() => (|| {
                let write = match *mode {
                    "ro" => false,
                    "rw" => true,
                    other => return Err(format!("unknown permission {other}")),
                };
                let argument = param(name)?;
                let bytes = affine(&bytes.join(" "), params)?;
                result.borrows.insert(argument, Borrow { bytes, write });
                Ok(())
            })(),
            ["disjoint", name, other] => (|| {
                let argument = param(name)?;
                let other = match params.iter().position(|p| p == other) {
                    Some(index) if index == argument => {
                        return Err(format!("{name} is disjoint from itself"));
                    }
                    Some(index) => Other::Param(index),
                    None if other
                        .chars()
                        .all(|c| c.is_alphanumeric() || c == '_' || c == '.' || c == '$') =>
                    {
                        Other::Symbol((*other).to_owned())
                    }
                    None => return Err(format!("invalid name {other}")),
                };
                result.disjoint.push((argument, other));
                Ok(())
            })(),
            ["align", name, n] => (|| {
                let n: u64 = n.parse().map_err(|_| format!("invalid alignment {n}"))?;
                if !n.is_power_of_two() {
                    return Err(format!("alignment {n} is not a power of two"));
                }
                result.alignment.insert(param(name)?, n);
                Ok(())
            })(),
            ["inband", name, header, field, length] => (|| {
                let header: u64 = header
                    .parse()
                    .map_err(|_| format!("invalid header size {header}"))?;
                let offset: u64 = field
                    .strip_prefix("be32@")
                    .and_then(|k| k.parse().ok())
                    .ok_or_else(|| format!("expected be32@<offset>, found {field}"))?;
                if offset + 4 > header {
                    return Err(format!("the field at {offset} is not inside the {header}-byte header"));
                }
                if params.iter().any(|p| p == length) || *length == "result" {
                    return Err(format!("the length name {length} is already a name"));
                }
                result.inband.insert(
                    param(name)?,
                    Inband {
                        header,
                        offset,
                        name: (*length).to_owned(),
                    },
                );
                Ok(())
            })(),
            _ => Err(
                "expected `borrow <param> <bytes> ro|rw`, `align <param> <n>`, `inband <param> <h> be32@<k> <t>`, `disjoint <param> <other>`, `inv <k> <facts>`, `requires <formula>` or `ensures <formula>`"
                    .into(),
            ),
        };
        if let Err(error) = parsed {
            result.errors.push(format!("{text}: {error}"));
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn borrows_and_alignment_are_read() {
        let params = ["p".to_owned(), "n".to_owned()];
        let texts = [
            "nocompiler.borrow p 8*n + 8 rw".to_owned(),
            "nocompiler.align p 8".to_owned(),
            "other tool".to_owned(),
            "nocompiler.borrow q 4 ro".to_owned(),
            "nocompiler.borrow p n*n ro".to_owned(),
        ];
        let result = parse(&texts, &params);
        let expected = Expr::input(Input::Value(1))
            .scale(8)
            .unwrap()
            .add(&Expr::constant(8), 1)
            .unwrap();
        assert_eq!(
            result.borrows[&0],
            Borrow {
                bytes: expected,
                write: true
            }
        );
        assert_eq!(result.alignment[&0], 8);
        assert_eq!(result.errors.len(), 2, "{:?}", result.errors);
        assert_eq!(affine("16 - n", &params).unwrap().constant, 16);
    }

    #[test]
    fn nested_borrows_are_read() {
        let params = ["fa".to_owned(), "n".to_owned()];
        let texts = [
            "nocompiler.borrow fa->fa_dev 16 ro".to_owned(),
            "nocompiler.borrow fa->buf n rw".to_owned(),
            "nocompiler.borrow fb->fa_dev 16 ro".to_owned(),
        ];
        let result = parse(&texts, &params);
        assert_eq!(result.nested[&(0, "fa_dev".to_owned())], (16, false));
        // a length that is not a constant, and an unknown parameter
        assert_eq!(result.nested.len(), 1);
        assert_eq!(result.errors.len(), 2, "{:?}", result.errors);
    }

    #[test]
    fn inband_and_ensures_are_read() {
        let params = ["fdt".to_owned(), "len".to_owned()];
        let texts = [
            "nocompiler.inband fdt 40 be32@4 total".to_owned(),
            "nocompiler.ensures result = 0 || result + len <= fdt + total".to_owned(),
            "nocompiler.inband fdt 4 be32@4 t".to_owned(),
            "nocompiler.inband fdt 40 be32@4 len".to_owned(),
        ];
        let result = parse(&texts, &params);
        assert_eq!(
            result.inband[&0],
            Inband {
                header: 40,
                offset: 4,
                name: "total".into()
            }
        );
        assert_eq!(
            result.ensures.as_deref(),
            Some("result = 0 || result + len <= fdt + total")
        );
        // the field must lie inside the header; the length name must be new
        assert_eq!(result.errors.len(), 2, "{:?}", result.errors);
    }

    #[test]
    fn loop_invariants_are_read_and_conjoined() {
        let params = ["X".to_owned(), "limbs".to_owned()];
        let texts = [
            "nocompiler.inv 1 r4 >= 1, r2 + 4*r4 = X + 4*limbs - 4*r3 decreases r4".to_owned(),
            "nocompiler.inv 0 limbs >= 1".to_owned(),
            "nocompiler.inv 2 count >= 1".to_owned(),
            "nocompiler.inv 2 r13 >= 1".to_owned(),
        ];
        let result = parse(&texts, &params);
        assert_eq!(
            result.invariants,
            [LoopInv {
                index: 1,
                facts: "r4 >= 1, r2 + 4*r4 = X + 4*limbs - 4*r3".into(),
                measure: Some("r4".into()),
            }]
        );
        assert_eq!(result.errors.len(), 3, "{:?}", result.errors);
        let names = BTreeMap::from([
            ("X".to_owned(), "p0".to_owned()),
            ("limbs".to_owned(), "x1".to_owned()),
        ]);
        let mut points = std::collections::BTreeMap::from([
            (
                10,
                "\t#: inv [i] r0: int(p0), r2: int(i), [sp + 0, 4]: int(entry_r4) where 4 <= i decreases p0 - i\n"
                    .to_owned(),
            ),
            (20, "\t#: inv [] r3: int(p0 - 4)\n".to_owned()),
        ]);
        conjoin_invariants(&mut points, &result.invariants, &names).unwrap();
        assert_eq!(
            points[&10],
            "\t#: inv [i, inv1_r4, inv1_r3] r0: int(p0), r2: int(i), [sp + 0, 4]: int(entry_r4), \
             r4: int(inv1_r4), r3: int(inv1_r3) where 4 <= i, inv1_r4 >= 1, (i) + 4*inv1_r4 = p0 + \
             4*x1 - 4*inv1_r3 decreases inv1_r4\n"
        );
        // The second loop has only the generated invariant; a third does not exist.
        let third = [LoopInv {
            index: 3,
            facts: "r0 >= 0".into(),
            measure: None,
        }];
        assert!(conjoin_invariants(&mut points, &third, &names).is_err());
        let second = [LoopInv {
            index: 2,
            facts: "r3 + 4 = X".into(),
            measure: None,
        }];
        conjoin_invariants(&mut points, &second, &names).unwrap();
        assert_eq!(
            points[&20],
            "\t#: inv [] r3: int(p0 - 4) where (p0 - 4) + 4 = p0\n"
        );
    }

    #[test]
    fn requires_names_only_parameters() {
        let params = ["A".to_owned(), "A_limbs".to_owned()];
        let texts = [
            "nocompiler.requires A_limbs >= 1".to_owned(),
            "nocompiler.requires A_limbs <= 1024 && A + 4*A_limbs <= 4294967296".to_owned(),
            "nocompiler.requires B > 0".to_owned(),
            "nocompiler.requires result = 0".to_owned(),
            "nocompiler.requires ".to_owned(),
        ];
        let result = parse(&texts, &params);
        assert_eq!(
            result.requires,
            [
                "A_limbs >= 1",
                "A_limbs <= 1024 && A + 4*A_limbs <= 4294967296"
            ]
        );
        assert_eq!(result.errors.len(), 3, "{:?}", result.errors);
    }

    #[test]
    fn disjoint_names_a_parameter_and_another_region() {
        let params = ["hash_ref".to_owned(), "size".to_owned(), "out".to_owned()];
        let texts = [
            "nocompiler.disjoint hash_ref ImageValidHashRef".to_owned(),
            "nocompiler.disjoint hash_ref out".to_owned(),
            "nocompiler.disjoint hash_ref hash_ref".to_owned(),
            "nocompiler.disjoint other out".to_owned(),
        ];
        let result = parse(&texts, &params);
        assert_eq!(
            result.disjoint,
            [
                (0, Other::Symbol("ImageValidHashRef".into())),
                (0, Other::Param(2))
            ]
        );
        assert_eq!(result.errors.len(), 2, "{:?}", result.errors);
    }
}
