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
//! ```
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
    /// The source parameter names for `ensures` and `requires`.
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
                "expected `borrow <param> <bytes> ro|rw`, `align <param> <n>`, `inband <param> <h> be32@<k> <t>`, `disjoint <param> <other>`, `requires <formula>` or `ensures <formula>`"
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
