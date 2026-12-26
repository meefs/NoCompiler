//! C struct layouts from the DWARF of the linked image.
//!
//! A C pointer to a complete struct type names an object of that type: the caller
//! lends `sizeof(T)` bytes at the pointer. The loader drops qualifiers, so the borrow
//! is read-only when LLVM marks the parameter `readonly` (set by the caller). This is
//! the type-based entry condition (provenance `c-pointee-type`), and the struct's word
//! and array fields let the type invariants of `--infer-type-invariants` apply to C.
use crate::abi::{Aggregate, Arg, Field, FieldKind, Permission};
use crate::target::Target;
use nocompiler_types::ctype::{Composite, Type, TypeId, Types};
use std::{collections::BTreeMap, path::Path};

/// The natural alignment of a type for `target`.
fn alignment(types: &Types, id: TypeId, word_bytes: u64, depth: u8) -> Option<u64> {
    if depth == 0 {
        return None;
    }
    match types.get(types.resolve(id))? {
        Type::Int { size, .. } | Type::Float { size } => Some(u64::from(*size)),
        Type::Bool => Some(1),
        Type::Pointer(_) => Some(word_bytes),
        Type::Array(element, _) => alignment(types, *element, word_bytes, depth - 1),
        Type::Enum(_) => Some(4),
        Type::Composite(c) => c
            .fields
            .iter()
            .map(|f| alignment(types, f.ty, word_bytes, depth - 1))
            .try_fold(1, |a, b| Some(a.max(b?))),
        _ => None,
    }
}

/// Word and fixed-array fields, with dotted paths for nested structs.
fn fields(
    types: &Types,
    c: &Composite,
    prefix: &str,
    base: u64,
    word_bytes: u64,
    out: &mut Vec<Field>,
    depth: u8,
) {
    if depth == 0 || c.union {
        return;
    }
    for field in &c.fields {
        if field.name.is_empty()
            || !field
                .name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            continue;
        }
        let path = format!("{prefix}{}", field.name);
        let offset = base + field.offset;
        match types.get(types.resolve(field.ty)) {
            Some(Type::Int {
                size,
                signed: false,
            }) if u64::from(*size) == word_bytes && offset % word_bytes == 0 => out.push(Field {
                path,
                offset,
                kind: FieldKind::Word,
            }),
            Some(Type::Array(_, Some(count))) => out.push(Field {
                path,
                offset,
                kind: FieldKind::Array(*count),
            }),
            Some(Type::Composite(inner)) => {
                fields(
                    types,
                    inner,
                    &format!("{path}."),
                    offset,
                    word_bytes,
                    out,
                    depth - 1,
                );
            }
            _ => {}
        }
    }
}

/// The borrow a pointer-to-struct parameter names, if its pointee is a complete struct.
fn pointee(types: &Types, id: TypeId, word_bytes: u64) -> Option<Arg> {
    let Type::Pointer(target) = types.get(types.resolve(id))? else {
        return None;
    };
    let Type::Composite(c) = types.get(types.resolve(*target))? else {
        return None;
    };
    let size = c.size.filter(|&s| s > 0)?;
    if c.union {
        return None;
    }
    let align = alignment(types, types.resolve(*target), word_bytes, 8)?;
    let mut out = vec![];
    fields(types, c, "", 0, word_bytes, &mut out, 8);
    Some(Arg::Ref {
        size,
        align,
        permission: Permission::ReadWrite,
        aggregate: Some(Aggregate {
            type_path: c
                .name
                .clone()
                .map_or_else(|| "struct".into(), |n| format!("struct {n}")),
            fields: out,
        }),
    })
}

/// An unsigned machine-word parameter (`size_t`, `unsigned long`, or `unsigned int` on 32-bit).
fn word(types: &Types, id: TypeId, target: Target) -> Option<Arg> {
    match types.get(types.resolve(id))? {
        Type::Int {
            size,
            signed: false,
        } if u64::from(*size) == target.word_bytes() => {
            Some(Arg::Int(crate::abi::Int::unsigned_word(target)))
        }
        _ => None,
    }
}

/// For each function with debug information, the struct borrow or unsigned word type of
/// each parameter.
pub fn struct_parameters(image: &Path, target: Target) -> BTreeMap<String, Vec<Option<Arg>>> {
    let Ok(bytes) = std::fs::read(image) else {
        return BTreeMap::new();
    };
    let Ok(object) = nocompiler_format::load(&bytes, &nocompiler_format::LoadOptions::default())
    else {
        return BTreeMap::new();
    };
    let Some(debug) = object.debug else {
        return BTreeMap::new();
    };
    let word_bytes = target.word_bytes();
    debug
        .functions
        .values()
        .map(|function| {
            let name = function
                .linkage_name
                .clone()
                .unwrap_or_else(|| function.name.clone());
            let params = function
                .signature
                .parameters
                .iter()
                .map(|(_, ty)| {
                    pointee(&debug.types, *ty, word_bytes)
                        .or_else(|| word(&debug.types, *ty, target))
                })
                .collect();
            (name, params)
        })
        .collect()
}

/// A pointer field of a struct a parameter points to: its offset, and the size and alignment of
/// its pointee when that is a complete struct.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PointerField {
    pub offset: u64,
    pub pointee: Option<(u64, u64)>,
}

/// For each function with debug information, by parameter index, the pointer fields (by name,
/// at the top level) of the struct each pointer parameter points to.
pub fn pointer_fields(
    image: &Path,
    target: Target,
) -> BTreeMap<String, BTreeMap<usize, BTreeMap<String, PointerField>>> {
    let Ok(bytes) = std::fs::read(image) else {
        return BTreeMap::new();
    };
    let Ok(object) = nocompiler_format::load(&bytes, &nocompiler_format::LoadOptions::default())
    else {
        return BTreeMap::new();
    };
    let Some(debug) = object.debug else {
        return BTreeMap::new();
    };
    let types = &debug.types;
    let word_bytes = target.word_bytes();
    let struct_of = |id: TypeId| match types.get(types.resolve(id)) {
        Some(Type::Composite(c)) if !c.union => Some(c),
        _ => None,
    };
    let pointee_of = |id: TypeId| match types.get(types.resolve(id)) {
        Some(Type::Pointer(target)) => Some(*target),
        _ => None,
    };
    debug
        .functions
        .values()
        .map(|function| {
            let name = function
                .linkage_name
                .clone()
                .unwrap_or_else(|| function.name.clone());
            let params = function
                .signature
                .parameters
                .iter()
                .enumerate()
                .filter_map(|(index, (_, ty))| {
                    let c = struct_of(pointee_of(*ty)?)?;
                    let fields: BTreeMap<_, _> = c
                        .fields
                        .iter()
                        .filter(|f| !f.name.is_empty() && f.offset % word_bytes == 0)
                        .filter_map(|f| {
                            let target = pointee_of(f.ty)?;
                            let pointee = struct_of(target).and_then(|inner| {
                                let size = inner.size.filter(|&s| s > 0)?;
                                let align = alignment(types, types.resolve(target), word_bytes, 8)?;
                                Some((size, align))
                            });
                            Some((
                                f.name.clone(),
                                PointerField {
                                    offset: f.offset,
                                    pointee,
                                },
                            ))
                        })
                        .collect();
                    (!fields.is_empty()).then_some((index, fields))
                })
                .collect();
            (name, params)
        })
        .collect()
}
