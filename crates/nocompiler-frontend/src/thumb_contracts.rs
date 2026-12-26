//! Infer firmware contracts from source types, borrows and static data.
use super::*;

/// The C parameter types of `name` by LLVM parameter index: a hidden `sret` result pointer
/// comes first and has no C parameter.
pub(super) fn source_parameters(
    hints: &llvm::Hints,
    name: &str,
    params: &[Option<abi::Arg>],
) -> Vec<Option<abi::Arg>> {
    let hidden = usize::from(hints.hidden_result.contains(name));
    std::iter::repeat_n(None, hidden)
        .chain(params.iter().cloned())
        .collect()
}

/// Whether a function takes a pointer argument (`statics_apart`: an in-unit callee lends it together
/// with static data).
pub(super) fn has_pointer_arg(layout: &abi::Layout) -> bool {
    layout.args.iter().any(|arg| {
        matches!(
            arg,
            abi::Arg::Ptr | abi::Arg::Ref { .. } | abi::Arg::Slice { .. }
        )
    })
}

/// Thumb nested borrows from the C types and the source annotations: a nested region at a field
/// whose pointee is a complete struct lends at least the struct (its size and alignment), and
/// `nocompiler.borrow p->f N mode` adds the region at field `f` of `p`'s struct (its offset from
/// the DWARF of the image).
pub(super) fn nested_from_types(
    nested: &mut BTreeMap<String, thumb_arch::Nested>,
    fields: &BTreeMap<String, BTreeMap<usize, BTreeMap<String, c_types::PointerField>>>,
    annotations: &BTreeMap<String, source_annotations::Requirements>,
    layouts: &BTreeMap<String, abi::Layout>,
) -> Result<()> {
    for (name, layout) in layouts {
        let registers: Vec<(usize, u8)> = layout
            .registers_for(Target::Thumb)
            .map(|(index, _, register)| (index, register))
            .collect();
        let params = fields.get(name);
        let field_at = |register: u8, offset: i128| {
            let index = registers.iter().find(|&&(_, r)| r == register)?.0;
            params?
                .get(&index)?
                .values()
                .find(|f| i128::from(f.offset) == offset)
        };
        if let Some(regions) = nested.get_mut(name) {
            for (&(reg, offset), region) in regions.iter_mut() {
                if let Some((size, align)) = field_at(reg.0, offset).and_then(|f| f.pointee) {
                    region.bytes = region.bytes.max(i128::from(size));
                    region.alignment = region.alignment.max(i128::from(align));
                }
            }
        }
        let Some(requirements) = annotations.get(name) else {
            continue;
        };
        for ((index, field), &(bytes, writable)) in &requirements.nested {
            let found = params
                .and_then(|p| p.get(index))
                .and_then(|p| p.get(field))
                .ok_or_else(|| format!("{name}: borrow ->{field}: no pointer field {field}"))?;
            let register = registers
                .iter()
                .find(|&&(i, _)| i == *index)
                .map(|&(_, r)| r)
                .ok_or_else(|| format!("{name}: borrow ->{field}: no register parameter"))?;
            let region = nested
                .entry(name.clone())
                .or_default()
                .entry((
                    nocompiler_typed::language::Reg(register),
                    i128::from(found.offset),
                ))
                .or_insert(memory::Region {
                    bytes: 0,
                    alignment: 1,
                    writable: false,
                });
            region.bytes = region.bytes.max(i128::from(bytes));
            region.writable |= writable;
            if let Some((_, align)) = found.pointee {
                region.alignment = region.alignment.max(i128::from(align));
            }
        }
    }
    Ok(())
}

/// Thumb: `text` with a borrow at each pointer stored in a field of a pointer parameter
/// (`thumb_arch::nested_requirements`). The field names a new parameter `q` that only it names
/// (`{off: i32(q)}`): on a read-only parameter borrow it is added to the borrow; a writable one
/// is split around each such word, which becomes a read-only piece `p + off |-> bytes[4] ro {0:
/// i32(q)}` (the language keeps `i32` fields read-only: the function does not replace the
/// pointer). Then the borrow `q |-> bytes[n]`, and the entry conditions `k | q` (its alignment),
/// `q < 2^31` (a signed word) and, when one of the two is writable, `q` apart from each parameter
/// borrow. A parameter without a constant borrow covering its fields, or whose writable borrow
/// already has fields, is left out.
pub(super) fn nested_borrows(
    text: &str,
    nested: &thumb_arch::Nested,
    needed: &BTreeSet<String>,
) -> String {
    let head = text.split(" out ").next().unwrap_or_default().to_owned();
    let mut text = text.to_owned();
    let mut extra = String::new();
    // The nested borrows named so far: (name, length, writable).
    let mut pointees: Vec<(String, i128, bool)> = Vec::new();
    let mut by_reg: BTreeMap<u8, Vec<(i128, memory::Region)>> = BTreeMap::new();
    for (&(reg, offset), region) in nested {
        by_reg.entry(reg.0).or_default().push((offset, *region));
    }
    for (reg, fields) in by_reg {
        let key = format!("r{reg}: int(");
        let Some(name) = head.find(&key).and_then(|at| {
            let rest = &head[at + key.len()..];
            rest.find(')').map(|close| rest[..close].trim().to_owned())
        }) else {
            continue;
        };
        let marker = format!(" {name} |-> bytes[");
        let Some(at) = text.find(&marker) else {
            continue;
        };
        let after = at + marker.len();
        let Some(close) = text[after..].find(']').map(|c| after + c) else {
            continue;
        };
        let Ok(length) = text[after..close].trim().parse::<i128>() else {
            continue;
        };
        let rest = &text[close + 1..];
        if !["rw", "ro"]
            .into_iter()
            .any(|m| rest.starts_with(&format!(" {m}")))
        {
            continue;
        }
        let mode_end = close + 1 + 3;
        let has_fields = text[mode_end..].starts_with(" {");
        if fields.iter().any(|&(offset, _)| offset + 4 > length)
            || fields
                .iter()
                .any(|&(offset, _)| text.contains(&format!("({name}_f{offset})")))
        {
            continue;
        }
        let names: Vec<String> = fields
            .iter()
            .map(|(offset, _)| format!("{name}_f{offset}"))
            .collect();
        // The field goes on the parent borrow itself, writable or not: a callee borrow lies
        // inside one caller borrow, and a writable parent may still be lent whole (a function
        // that frees through the stored pointer and then clears the struct). A store or a
        // writable loan over the word drops its fact (Lean `fieldsAfterStore`, `fldKept`).
        let added: Vec<String> = fields
            .iter()
            .zip(&names)
            .map(|((offset, _), field)| format!("{offset}: i32({field})"))
            .collect();
        if has_fields {
            text.insert_str(mode_end + 2, &format!("{}, ", added.join(", ")));
        } else {
            text.insert_str(mode_end, &format!(" {{{}}}", added.join(", ")));
        }
        let Some(open) = text.find(" [") else {
            continue;
        };
        let Some(end) = text[open..].find(']').map(|e| open + e) else {
            continue;
        };
        let separator = if text[open + 2..end].trim().is_empty() {
            ""
        } else {
            ", "
        };
        text.insert_str(end, &format!("{separator}{}", names.join(", ")));
        for ((_, region), field) in fields.iter().zip(&names) {
            let mode = if region.writable { "rw" } else { "ro" };
            let bytes = region.bytes;
            extra.push_str(&format!(" borrow {field} |-> bytes[{bytes}] {mode}"));
            let mut conditions = vec![format!("{field} < 2147483648")];
            if region.alignment > 1 {
                conditions.push(format!("{} | {field}", region.alignment));
            }
            for (param, len, writable) in byte_borrows(&head) {
                let is_param =
                    param.starts_with('p') && param[1..].chars().all(|c| c.is_ascii_digit());
                if is_param && (writable || region.writable) {
                    conditions.push(format!(
                        "({param} + ({len}) <= {field} || {field} + {bytes} <= {param})"
                    ));
                }
            }
            // Two nested borrows are apart when one is writable (a caller lends both: the Lean
            // `sepOk`), as `md_info` and `md_ctx` of an `mbedtls_md_context_t`.
            for (other, other_bytes, other_writable) in &pointees {
                if *other_writable || region.writable {
                    conditions.push(format!(
                        "({other} + {other_bytes} <= {field} || {field} + {bytes} <= {other})"
                    ));
                }
            }
            pointees.push((field.clone(), bytes, region.writable));
            // A static word with a field fact (a pointer in the image) that the function holds
            // keeps it across a callee that writes `q`'s bytes only when the two are apart (the
            // Lean `fldKept`).
            // A static a callee borrows with a pointer argument is apart from `q`'s bytes when one
            // of the two is writable, as for parameter borrows (`statics_apart`, the Lean `sepOk`).
            for (address, size, writable) in byte_borrows(&text) {
                let has_field = text.contains(&format!("{address} |-> bytes[{size}] ro {{"));
                let kept = region.writable && has_field;
                let lent = needed.contains(&address) && (writable || region.writable);
                if address.starts_with("0x") && (kept || lent) {
                    conditions.push(format!(
                        "({field} + {bytes} <= {address} || {address} + {size} <= {field})"
                    ));
                }
            }
            extra.push_str(&format!(" requires {}", conditions.join(", ")));
        }
    }
    text.push_str(&extra);
    text
}

/// Byte borrows `BASE |-> bytes[LEN] MODE` in a contract text: (base, length, writable).
pub(super) fn byte_borrows(text: &str) -> Vec<(String, String, bool)> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(at) = rest.find(" |-> bytes[") {
        let base = rest[..at]
            .rsplit([' ', ','])
            .next()
            .unwrap_or_default()
            .to_owned();
        let after = &rest[at + " |-> bytes[".len()..];
        let Some(close) = after.find(']') else { break };
        let length = after[..close].to_owned();
        let writable = after[close + 1..].trim_start().starts_with("rw");
        out.push((base, length, writable));
        rest = &after[close + 1..];
    }
    out
}

/// Thumb: an entry condition that each parameter's byte borrow lies apart from each static
/// object the function borrows (`data`, at its address in the image) that one of its callees
/// borrows together with a pointer argument (`needed`), when one of the two is writable.
/// A caller owns both, so they are apart; the condition states it, so that the function can lend
/// both to that callee (the Lean `sepOk`), and each caller proves it. Only those pairs: every
/// disjunction doubles the cases of each entailment (the Lean search gives up past 256).
pub(super) fn statics_apart(contract: &str, data: &str, needed: &BTreeSet<String>) -> String {
    let statics: Vec<_> = byte_borrows(data)
        .into_iter()
        .filter(|(base, _, _)| needed.contains(base))
        .collect();
    let mut apart = Vec::new();
    for (param, length, writable) in byte_borrows(contract) {
        if !param.starts_with('p') || !param[1..].chars().all(|c| c.is_ascii_digit()) {
            continue;
        }
        for (address, size, static_writable) in &statics {
            if writable || *static_writable {
                apart.push(format!(
                    "({param} + ({length}) <= {address} || {address} + {size} <= {param})"
                ));
            }
        }
    }
    if apart.is_empty() {
        String::new()
    } else {
        format!(" requires {}", apart.join(", "))
    }
}
