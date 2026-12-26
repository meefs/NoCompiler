//! `nocompiler safe check FILE.s` for an AArch64 file: the same flags and the same output as
//! RISC-V (`crate::cli`). A flag the AArch64 profile does not have yet is refused by name.

use super::{check, export, parse};
use std::collections::{BTreeMap, BTreeSet};
use std::process::ExitCode;

pub(crate) fn check_file(file: &str, src: &str, args: &crate::cli::CheckArgs) -> ExitCode {
    let prog = match parse::parse(src) {
        Ok(p) => p,
        Err(e) => return crate::cli::input_error(format!("{file}:{}: [syntax] {}", e.line, e.msg)),
    };
    check_program(file, prog, args, false, |line| format!("{file}:{line}"))
}

/// Assemble one checker program from individually parsed translation units.
/// Branch labels stay inside their original function.
pub(crate) fn link_files(files: &[(String, String)], args: &crate::cli::CheckArgs) -> ExitCode {
    let mut prog = parse::Program::default();
    let mut source_starts = Vec::new();
    let mut bodies = BTreeSet::new();
    let mut signatures = BTreeMap::new();
    let mut offset = 0;
    for (file, src) in files {
        let part = match parse::parse(src) {
            Ok(part) => part,
            Err(err) => {
                return crate::cli::input_error(format!(
                    "{file}:{}: [syntax] {}",
                    err.line, err.msg
                ));
            }
        };
        source_starts.push((offset, file));
        for (sig, line) in part.sigs {
            if let Some((previous, _)) = signatures.get(&sig.name) {
                if previous != &sig {
                    return crate::cli::input_error(format!(
                        "{file}:{line}: conflicting signature for '{}'",
                        sig.name
                    ));
                }
            } else {
                signatures.insert(sig.name.clone(), (sig, offset + line));
            }
        }
        for mut f in part.funcs {
            if !bodies.insert(f.name.clone()) {
                return crate::cli::input_error(format!(
                    "{file}:{}: duplicate definition of '{}'",
                    f.line, f.name
                ));
            }
            f.line += offset;
            for instruction in &mut f.instrs {
                instruction.line += offset;
            }
            for (_, line) in f.invs.values_mut() {
                *line += offset;
            }
            prog.funcs.push(f);
        }
        for (name, mut data) in part.data {
            if prog.data.contains_key(&name) {
                return crate::cli::input_error(format!(
                    "{file}:{}: duplicate data symbol '{name}'",
                    data.line
                ));
            }
            data.line += offset;
            prog.data.insert(name, data);
        }
        offset += src.lines().count();
    }
    let location = |line| {
        source_starts
            .iter()
            .rev()
            .find(|(start, _)| *start < line)
            .map_or_else(
                || format!("{}:{line}", args.file),
                |(start, file)| format!("{file}:{}", line - start),
            )
    };
    for (name, (sig, line)) in signatures {
        if sig.kind == crate::language::syntax::FnKind::Safe && !bodies.contains(&name) {
            return crate::cli::input_error(format!(
                "{}: safe function '{name}' is declared but not defined",
                location(line)
            ));
        }
        prog.sigs.push((sig, line));
    }
    for name in &bodies {
        if prog.data.contains_key(name) {
            return crate::cli::input_error(format!("'{name}' is defined as both code and data"));
        }
    }
    check_program(&args.file, prog, args, true, location)
}

fn check_program(
    file: &str,
    prog: parse::Program,
    args: &crate::cli::CheckArgs,
    linked_sources: bool,
    location: impl Fn(usize) -> String,
) -> ExitCode {
    let natural = args.natural_loops();
    let crate::cli::CheckArgs {
        ledger: ledger_out,
        states,
        export_lean,
        image: image_file,
        object,
        prove,
        lean_dir,
        certs,
        export_json,
        ..
    } = args;
    let (states, prove, certs) = (*states, *prove, *certs);
    // the linked image: entry addresses and .text
    let image_bytes = match &image_file {
        None => None,
        Some(p) => match std::fs::read(p) {
            Ok(b) => Some(b),
            Err(e) => {
                eprintln!("{p}: {e}");
                return ExitCode::from(3);
            }
        },
    };
    if let Some(b) = &image_bytes
        && crate::target::Target::of_elf(b) != Some(crate::target::Target::Aarch64)
    {
        eprintln!(
            "{}: expected an AArch64 image",
            image_file.as_deref().unwrap_or("")
        );
        return ExitCode::from(3);
    }
    let image: Option<BTreeMap<String, u64>> = match &image_bytes {
        None => None,
        Some(b) => match crate::rv64::object::symbol_addresses(b) {
            Ok(m) => Some(m),
            Err(e) => {
                eprintln!("{}: {e}", image_file.as_deref().unwrap_or(""));
                return ExitCode::from(3);
            }
        },
    };
    let sizes = image_bytes
        .as_ref()
        .and_then(|b| crate::rv64::object::symbol_sizes_any(b).ok());
    let text = match &image_bytes {
        None => None,
        Some(b) => match crate::rv64::object::text_words(b) {
            Ok(t) => Some(t),
            Err(e) => {
                eprintln!("{}: {e}", image_file.as_deref().unwrap_or(""));
                return ExitCode::from(3);
            }
        },
    };
    // the data symbols' addresses: the symbol table, else from the code that takes them
    // and the functions' (for `blr` through an address the code takes)
    let sym_addr = match (&image, &text) {
        (Some(img), Some(tx)) => {
            let mut m = data_addresses(&prog, img, tx);
            for (n, a) in img {
                m.entry(n.clone()).or_insert(*a);
            }
            Some(m)
        }
        _ => None,
    };
    let mut rep = check::check_program_loops(&prog, sym_addr.as_ref(), natural);
    if linked_sources {
        let safe = rep
            .funcs
            .iter()
            .filter(|f| f.kind == crate::language::syntax::FnKind::Safe)
            .map(|f| f.name.as_str())
            .collect();
        let calls = rep
            .funcs
            .iter()
            .map(|f| (f.name.clone(), f.callees.iter().cloned().collect()))
            .collect();
        for name in crate::link::recursive_functions(&safe, &calls) {
            let line = prog
                .funcs
                .iter()
                .find(|f| f.name == name)
                .map_or(0, |f| f.line);
            rep.global.push(crate::rv64::check::CheckError {
                callee: None,
                rule: crate::rv64::check::Rule::Recursion,
                line,
                msg: format!("'{name}' is on a cycle of calls between safe functions (S5)"),
            });
        }
    }
    // --object: the assembled object has the instructions the checker read (one word each)
    if let Some(o) = &object {
        match std::fs::read(o) {
            Ok(bytes) => rep.global.extend(compare_object(&prog, &bytes)),
            Err(e) => {
                eprintln!("{o}: {e}");
                return ExitCode::from(3);
            }
        }
    }
    for e in &rep.global {
        println!("{}: [{}] {}", location(e.line), e.rule.as_str(), e.msg);
    }
    for f in &rep.funcs {
        let kind = match f.kind {
            crate::language::syntax::FnKind::Safe => "safe",
            crate::language::syntax::FnKind::Unsafe => "unsafe",
            crate::language::syntax::FnKind::Extern => "extern",
        };
        match &f.error {
            None if kind == "safe" => println!(
                "{}: checked ({} queries, {} µs)",
                f.name, f.nqueries, f.micros
            ),
            None => println!("{}: {kind} (contract assumed, body not checked)", f.name),
            Some(e) => println!(
                "{}: REJECTED {}: [{}] {}",
                f.name,
                location(e.line),
                e.rule.as_str(),
                e.msg
            ),
        }
        if states {
            for (k, t) in f.types.iter().enumerate() {
                if let Some(t) = t {
                    let regs: Vec<String> = t
                        .regs
                        .iter()
                        .map(|(r, e)| {
                            format!("{}: {}", parse::reg_num_name(*r), e.display(&rep.names))
                        })
                        .collect();
                    let facts: Vec<String> = t
                        .facts
                        .iter()
                        .map(|p| p.display(&rep.names).to_string())
                        .collect();
                    let flags = match &t.extra.flags {
                        Some(fl) => format!(
                            " | flags of {} {} {}",
                            fl.a.display(&rep.names),
                            if fl.sub { "-" } else { "+" },
                            fl.b.display(&rep.names)
                        ),
                        None => String::new(),
                    };
                    let mut regs = regs;
                    for (c, e) in &t.slots.wide {
                        regs.push(format!("[sp₀{c:+}]: {}", e.display(&rep.names)));
                    }
                    for (c, e) in &t.slots.narrow {
                        regs.push(format!("[sp₀{c:+}, 4]: {}", e.display(&rep.names)));
                    }
                    println!("  @{k}: {} | {}{flags}", regs.join(", "), facts.join(", "));
                }
            }
        }
    }
    let safe_functions: Vec<_> = rep
        .funcs
        .iter()
        .filter(|f| f.kind == crate::language::syntax::FnKind::Safe && f.error.is_none())
        .collect();
    let blocked = if !prove {
        None
    } else if !rep.global.is_empty() {
        Some("proof requires a checker report without global errors".to_owned())
    } else if safe_functions.is_empty() {
        Some("proof requires at least one accepted safe function".to_owned())
    } else {
        safe_functions.iter().find_map(|f| {
            f.callees.iter().find_map(|c| {
                if !image
                    .as_ref()
                    .is_some_and(|img| img.contains_key(c.as_str()))
                {
                    Some(format!(
                        "{} calls {c}, which is absent from the linked image",
                        f.name
                    ))
                } else if !safe_functions.iter().any(|g| g.name == *c)
                    && !sizes
                        .as_ref()
                        .and_then(|z| z.get(c.as_str()))
                        .is_some_and(|n| *n > 0)
                {
                    Some(format!(
                        "{} calls {c}, whose size in the linked image is unknown",
                        f.name
                    ))
                } else {
                    None
                }
            })
        })
    };
    if let Some(reason) = &blocked {
        println!("prove: blocked ({reason})");
    }
    let mut proof_errors = Vec::new();
    let stem = std::path::Path::new(file)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("prog");
    let module_id: String = stem
        .chars()
        .map(|c| if c.is_alphanumeric() { c } else { '_' })
        .collect();
    let module = format!("NoCompiler.ISA.AArch64.Export.{module_id}");
    let mut proved = BTreeMap::new();
    if let Some(out) = &export_lean {
        // --certs: no search-mode theorems in the record; the certificate module has its own
        let lean = export::to_lean(
            &rep,
            &module,
            image.as_ref(),
            text.as_ref(),
            sizes.as_ref(),
            prove && !certs && blocked.is_none(),
        );
        if let Err(e) = std::fs::write(out, &lean) {
            eprintln!("{out}: {e}");
            return ExitCode::from(3);
        }
        if prove && blocked.is_none() {
            let options = args.limits.resolve();
            let limits = options.limits();
            let dir = lean_dir
                .clone()
                .map(std::path::PathBuf::from)
                .unwrap_or_else(nocompiler_proof::lean_dir::default_lean_dir);
            // --certs: one kernel theorem per point, the certificates recorded beforehand
            let prepared = if certs {
                match crate::prove::certify_a64_with_limits(&dir, &lean, &module, limits) {
                    Ok(t) => {
                        if let Err(e) =
                            std::fs::write(crate::checker::certificate::artifact_path(out), &t)
                        {
                            return crate::cli::input_error(format!("{out}.certs.lean: {e}"));
                        }
                        Some((t, String::new()))
                    }
                    Err(e) => {
                        println!("prove: not proved: {e}");
                        proof_errors.push(e);
                        None
                    }
                }
            } else {
                Some((lean, format!("{module}.")))
            };
            if let Some((proof_text, prefix)) = prepared {
                for f in &safe_functions {
                    let thm = format!(
                        "{prefix}meets_{}",
                        crate::rv64::export::lean_ident(&f.name).trim_matches(['«', '»'])
                    );
                    match nocompiler_proof::axioms::run_lean_with_limits(
                        &dir,
                        &proof_text,
                        &thm,
                        limits,
                    ) {
                        Ok(ax) if nocompiler_proof::axioms::accepted(&ax) => {
                            println!("prove: {thm} (axioms: {})", ax.join(", "));
                            let lean_module = if certs {
                                crate::checker::certificate::artifact_path(out)
                            } else {
                                out.clone()
                            };
                            proved.insert(
                                f.name.clone(),
                                serde_json::json!({
                                    "lean_module": lean_module, "theorem": thm, "axioms": ax,
                                    "kind": if f.sig.as_ref().is_some_and(|sig| sig.partial) {
                                        crate::ledger::ProofKind::Partial
                                    } else {
                                        crate::ledger::ProofKind::Total
                                    }.as_str(),
                                }),
                            );
                        }
                        Ok(ax) => {
                            println!("prove: not proved: axioms not accepted {}", ax.join(", "));
                            proof_errors.push(format!("axioms not accepted {}", ax.join(", ")));
                        }
                        Err(e) => {
                            println!("prove: not proved: {e}");
                            proof_errors.push(e);
                        }
                    }
                }
            }
        }
    }
    if let Some(out) = &export_json {
        let j = export::to_json(&rep);
        if let Err(e) = std::fs::write(out, serde_json::to_string_pretty(&j).unwrap()) {
            eprintln!("{out}: {e}");
            return ExitCode::from(3);
        }
    }
    let proof_attempt = prove.then(|| {
        use serde_json::json;
        if let Some(reason) = &blocked {
            json!({"status": "blocked", "reason": reason})
        } else if !proof_errors.is_empty() {
            json!({"status": "failed", "reason": proof_errors.join("\n")})
        } else {
            json!({"status": "proved", "reason": null})
        }
    });
    let prove_ok = !prove || (blocked.is_none() && proof_errors.is_empty());
    if let Some(out) = ledger_out {
        let funcs: Vec<serde_json::Value> = rep
            .funcs
            .iter()
            .map(|f| {
                let status = match (&f.error, f.kind) {
                    (Some(_), _) => "rejected",
                    (None, crate::language::syntax::FnKind::Safe) => {
                        if proved.contains_key(&f.name) {
                            "proved"
                        } else {
                            "checked"
                        }
                    }
                    (None, _) => "assumed",
                };
                serde_json::json!({
                    "name": f.name,
                    "status": status,
                    "evidence": proved.get(&f.name),
                    "error": f.error.as_ref().map(|e| serde_json::json!({
                        "rule": e.rule.as_str(), "line": e.line, "msg": e.msg})),
                    "queries": f.nqueries,
                })
            })
            .collect();
        let j = crate::cli::finish_ledger(
            serde_json::json!({"file": file, "functions": funcs,
                "global_errors": rep.global.iter().map(|error| serde_json::json!({
                    "line": error.line, "rule": error.rule.as_str(), "message": error.msg,
                })).collect::<Vec<_>>(),
            }),
            crate::target::Target::Aarch64,
            rep.ok(),
            proof_attempt,
        );
        if let Err(e) = std::fs::write(out, serde_json::to_string_pretty(&j).unwrap()) {
            eprintln!("{out}: {e}");
            return ExitCode::from(3);
        }
    }
    if rep.ok() && prove_ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

/// The linked address of each data symbol the program names: from the symbol table, or (for
/// assembler-local labels such as `.LCPI0_0`) from an `adrp` and the `:lo12:` that pairs with
/// it, decoded from the image. Not trusted: the Lean checker sees the literal values.
fn data_addresses(
    prog: &parse::Program,
    syms: &BTreeMap<String, u64>,
    text: &(u64, Vec<u32>),
) -> BTreeMap<String, u64> {
    use parse::{Addr, Ins};
    let mut out: BTreeMap<String, u64> = prog
        .data
        .keys()
        .filter_map(|n| syms.get(n).map(|a| (n.clone(), *a)))
        .collect();
    let word = |a: u64| -> Option<u32> {
        let k = a.checked_sub(text.0)? / 4;
        text.1.get(k as usize).copied()
    };
    for f in &prog.funcs {
        let Some(&entry) = syms.get(&f.name) else {
            continue;
        };
        for (k, p) in f.instrs.iter().enumerate() {
            let Ins::Adr { at, page, .. } = &p.ins else {
                continue;
            };
            if out.contains_key(&at.sym) || !prog.data.contains_key(&at.sym) {
                continue;
            }
            let pc = entry + 4 * k as u64;
            let Some(w) = word(pc) else { continue };
            let imm = (((w >> 5) & 0x7ffff) << 2 | ((w >> 29) & 3)) as i64;
            let imm = (imm << 43) >> 43; // 21 bits, sign-extended
            let a = if *page {
                // the paired :lo12:
                let lo = f.instrs.iter().enumerate().find_map(|(m, q)| {
                    let w = word(entry + 4 * m as u64)?;
                    let imm12 = ((w >> 10) & 0xfff) as u64;
                    match &q.ins {
                        Ins::AddLo12 { at: b, .. } if b == at => Some(imm12),
                        Ins::Ldr {
                            addr: Addr::Lo12(_, b),
                            ..
                        } if b == at => Some(imm12 << (w >> 30)),
                        _ => None,
                    }
                });
                let Some(lo) = lo else { continue };
                ((pc & !0xfff) as i64 + (imm << 12) + lo as i64 - at.off) as u64
            } else {
                (pc as i64 + imm - at.off) as u64
            };
            out.insert(at.sym.clone(), a);
        }
    }
    out
}

/// `--object`: each function of the file is as long in the object as the checker read it (a
/// pseudo-instruction or relaxation that changes the instruction count shows here; the Lean
/// checker compares the words themselves against the linked image).
fn compare_object(prog: &parse::Program, bytes: &[u8]) -> Vec<crate::rv64::check::CheckError> {
    let mut out = Vec::new();
    let sizes = match crate::rv64::object::symbol_sizes_any(bytes) {
        Ok(s) => s,
        Err(e) => {
            out.push(crate::rv64::check::CheckError {
                rule: crate::rv64::check::Rule::Cfg,
                line: 0,
                msg: format!("object: {e}"),
                callee: None,
            });
            return out;
        }
    };
    for f in &prog.funcs {
        // (no `.size` directive: size 0, nothing to compare)
        if let Some(&n) = sizes.get(&f.name)
            && n != 0
            && n != 4 * f.instrs.len() as u64
        {
            out.push(crate::rv64::check::CheckError {
                rule: crate::rv64::check::Rule::Cfg,
                line: f.line,
                msg: format!(
                    "{}: {} instructions read, {} bytes in the object",
                    f.name,
                    f.instrs.len(),
                    n
                ),
                callee: None,
            });
        }
    }
    out
}
