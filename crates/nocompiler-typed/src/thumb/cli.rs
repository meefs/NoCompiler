use super::{check, parse};
use crate::checker::certificate::{lean_bindings, lean_formula, lean_lin, lean_sig, point_table};
use crate::cli::CheckArgs;
use crate::language::syntax::FnKind;
use crate::target::Target;
use nocompiler_logic::integer::checked::lin::Names;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::process::ExitCode;

fn offsets(text: &[u16], start: u64, count: usize) -> Option<Vec<u64>> {
    let start = usize::try_from(start / 2).ok()?;
    let mut index = start;
    let mut offsets = vec![0];
    for _ in 0..count {
        let head = *text.get(index)?;
        index = index.checked_add(if head >= 0xe800 { 2 } else { 1 })?;
        if index > text.len() {
            return None;
        }
        offsets.push(2 * (index - start) as u64);
    }
    Some(offsets)
}

pub(crate) fn check_file(file: &str, source: &str, args: &CheckArgs) -> ExitCode {
    if args.certs {
        return crate::cli::input_error("Thumb --certs is available through safe prove");
    }
    check_sources(file, [(file, source)], args)
}

pub(crate) fn check_sources<'a>(
    file: &str,
    sources: impl IntoIterator<Item = (&'a str, &'a str)>,
    args: &CheckArgs,
) -> ExitCode {
    let fail = |message: String| {
        eprintln!("{file}: {message}");
        ExitCode::FAILURE
    };
    if args.object.is_some() || args.states {
        return fail("Thumb assembly checking does not support --object or --states yet".into());
    }
    if args.image.is_none()
        && (args.export_lean.is_some() || args.export_json.is_some() || args.ledger.is_some())
    {
        return fail("Thumb assembly export needs a linked --image".into());
    }
    let mut declarations = BTreeMap::new();
    let mut functions = Vec::new();
    let mut unparsed = false;
    for (path, source) in sources {
        match parse::parse_tolerant(source) {
            Ok((program, left_out)) => {
                // A function outside the Thumb parser's profile: rejected on its own, and the
                // others checked (a caller of it has no contract).
                for (name, error, _) in left_out.iter().filter(|(_, _, signed)| *signed) {
                    eprintln!(
                        "{name}: rejected [profile] at line {}: {}",
                        error.line, error.msg
                    );
                    unparsed = true;
                }
                for (signature, line) in program.sigs {
                    use std::collections::btree_map::Entry;
                    match declarations.entry(signature.name.clone()) {
                        Entry::Vacant(entry) => {
                            entry.insert((signature, line, path));
                        }
                        Entry::Occupied(entry) => {
                            let (previous, _, previous_path) = entry.get();
                            if *previous_path == path || *previous != signature {
                                return fail(format!(
                                    "{path}:{line}: multiple signatures for '{}' (previous declaration in {previous_path})",
                                    signature.name
                                ));
                            }
                        }
                    }
                }
                functions.extend(program.funcs);
            }
            Err(error) => return fail(format!("{path}:{}: {}", error.line, error.msg)),
        }
    }
    let mut declarations: Vec<_> = declarations
        .into_values()
        .map(|(signature, line, _)| (signature, line))
        .collect();
    declarations.sort_by_key(|(_, line)| *line);
    let mut names = Names::default();
    let (signatures, errors) = crate::checker::program::resolve_signatures(
        &declarations,
        Target::Thumb,
        &mut names,
        &BTreeMap::new(),
        true,
        |_, error| error,
    );
    if let Some(error) = errors.first() {
        return fail(format!("{}: {}", error.line, error.msg));
    }

    let image = match args.image.as_deref() {
        Some(path) => {
            let result = std::fs::read(path)
                .map_err(|e| e.to_string())
                .and_then(|bytes| {
                    if Target::of_elf(&bytes) != Some(Target::Thumb) {
                        return Err("expected a Thumb ELF32 image".into());
                    }
                    Ok((
                        crate::rv64::object::text_halfwords(&bytes)?,
                        crate::rv64::object::symbol_addresses(&bytes)?,
                        crate::rv64::object::symbol_sizes(&bytes)?,
                    ))
                });
            match result {
                Ok(image) => Some(image),
                Err(err) => return fail(format!("{path}: {err}")),
            }
        }
        None => None,
    };
    let mut out = String::from(
        "import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness\n\nopen NoCompiler NoCompiler.ISA.Armv7EM NoCompiler.ISA.Armv7EM.Typed\n",
    );
    let safe: Vec<_> = signatures
        .values()
        .filter(|s| s.kind == FnKind::Safe)
        .map(|s| s.name.as_str())
        .collect();
    if functions
        .iter()
        .filter(|f| safe.contains(&f.name.as_str()))
        .flat_map(|f| &f.instrs)
        .any(|point| point.instr.is_dsp())
    {
        out.push_str("def requiredProfile : Profile := Profile.withDsp\n");
    }
    // The callees a `blx` of `name` may call: functions with a callable contract whose entry
    // (in the linked image) plus the Thumb bit is the constant of an `i32` field the function
    // borrows. A `blx` resolves only to one of these (the Lean `Fn.callees`).
    let pointers = |name: &str| -> Vec<(String, u64)> {
        let Some((_, symbols, _)) = &image else {
            return Vec::new();
        };
        let indirect = functions
            .iter()
            .filter(|f| f.name == name)
            .flat_map(|f| &f.instrs)
            .any(|p| matches!(p.instr, parse::Instr::Blx { .. }));
        let Some(sig) = signatures.get(name).filter(|_| indirect) else {
            return Vec::new();
        };
        let values: std::collections::BTreeSet<i128> = sig
            .borrow
            .iter()
            .filter_map(|cap| match &cap.kind {
                crate::language::sig::CapKind::Bytes { i32s, .. } => Some(i32s.values()),
                _ => None,
            })
            .flatten()
            .filter_map(|value| value.as_const())
            .map(|value| value.rem_euclid(1 << 32))
            .collect();
        signatures
            .values()
            .filter(|callee| check::callable(callee))
            .filter_map(|callee| {
                let &entry = symbols.get(&callee.name)?;
                values
                    .contains(&(i128::from(entry) + 1))
                    .then(|| (callee.name.clone(), entry))
            })
            .collect()
    };
    let dependencies = |name: &str| -> Vec<String> {
        functions
            .iter()
            .filter(|f| f.name == name)
            .flat_map(|f| &f.instrs)
            .filter_map(|p| match &p.instr {
                parse::Instr::Bl { target } => Some(target.clone()),
                _ => None,
            })
            .chain(pointers(name).into_iter().map(|(callee, _)| callee))
            .collect()
    };
    // Assumed contracts (`extern fn`, `unsafe fn`): callable, never checked here.
    let assumed: std::collections::BTreeSet<&str> = signatures
        .values()
        .filter(|s| s.kind != FnKind::Safe && check::callable(s))
        .map(|s| s.name.as_str())
        .collect();
    let (order, blocked) = crate::checker::cfg::callee_order(
        &safe,
        dependencies,
        |callee| assumed.contains(callee),
        crate::checker::cfg::CalleeOrder::FirstReady,
    );
    if !blocked.is_empty() {
        // Report each blocked function as a rejection at its first call that has no contract
        // (or that closes a cycle), like any other rejected function, so a caller can still
        // check the remaining functions on their own.
        let mut reported = false;
        for name in &blocked {
            let Some(func) = functions.iter().find(|f| f.name == *name) else {
                continue;
            };
            let call = func.instrs.iter().find_map(|p| match &p.instr {
                parse::Instr::Bl { target } if !assumed.contains(target.as_str()) => {
                    let missing = signatures.get(target).is_none_or(|s| !check::callable(s));
                    let blocked_callee = blocked.contains(&target.as_str());
                    (missing || blocked_callee).then_some((p.line, target, missing))
                }
                _ => None,
            });
            if let Some((line, target, missing)) = call {
                let why = if missing {
                    format!("callee {target} has no Thumb contract")
                } else {
                    format!(
                        "callee {target} is in a call cycle or calls a function without a contract"
                    )
                };
                eprintln!("{name}: rejected [call-sig] at line {line}: {why}");
                reported = true;
            }
        }
        if reported {
            return ExitCode::FAILURE;
        }
        return fail(format!(
            "missing safe callee or recursive call among {}",
            blocked.join(", ")
        ));
    }
    // An external contract switches the entire module to per-function proofs.
    // Every caller then needs a hypothesis for each direct callee, even a checked one.
    let mut assuming: BTreeMap<String, Vec<String>> = safe
        .iter()
        .filter_map(|name| {
            let callees: std::collections::BTreeSet<String> =
                dependencies(name).into_iter().collect();
            (!callees.is_empty()).then(|| (name.to_string(), callees.into_iter().collect()))
        })
        .collect();
    let has_calls = !assuming.is_empty();
    let called_assumed: std::collections::BTreeSet<&str> = assuming
        .values()
        .flatten()
        .filter_map(|c| assumed.get(c.as_str()).copied())
        .collect();
    if called_assumed.is_empty() {
        assuming.clear();
    }
    if image.is_some() {
        for sig in called_assumed.iter().map(|name| &signatures[*name]) {
            let _ = writeln!(
                out,
                "def sig_{} : NoCompiler.Typed.Sig := {}",
                sig.name,
                lean_sig(sig)
            );
        }
        for sig in safe.iter().map(|name| &signatures[*name]) {
            let _ = writeln!(
                out,
                "def sig_{} : NoCompiler.Typed.Sig := {}",
                sig.name,
                lean_sig(sig)
            );
        }
    }
    let mut checked = Vec::new();
    for sig in order.iter().map(|name| &signatures[*name]) {
        let mut bodies = functions.iter().filter(|f| f.name == sig.name);
        let Some(func) = bodies.next() else {
            return fail(format!("missing body for {}", sig.name));
        };
        if bodies.next().is_some() {
            return fail(format!("multiple bodies for {}", sig.name));
        }
        if !sig
            .name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            return fail(format!("unsupported function name {}", sig.name));
        }
        let record = match check::function(func, sig, &signatures, &pointers(&sig.name), &mut names)
        {
            Ok(record) => record,
            Err(error) => {
                eprintln!(
                    "{}: rejected [{}] at line {}: {}",
                    sig.name,
                    error.rule.as_str(),
                    error.line,
                    error.msg
                );
                return ExitCode::FAILURE;
            }
        };
        if let Some(((base, text), symbols, sizes)) = &image {
            let explicit_ownership = func.instrs.iter().flat_map(|point| &point.annots)
                .any(|(_, annotation)| matches!(annotation, crate::language::syntax::Annot::Inv(inv) if inv.owns.is_some()));
            if !check::supports_lean(sig) || explicit_ownership {
                return fail(format!(
                    "{}: contract requires a Thumb Lean certificate extension",
                    sig.name
                ));
            }
            let Some(&entry) = symbols.get(&sig.name) else {
                return fail(format!("{} is missing from the linked image", sig.name));
            };
            let Some(size_offsets) = entry
                .checked_sub(*base)
                .filter(|delta| delta % 2 == 0)
                .and_then(|delta| offsets(text, delta, record.points.len()))
            else {
                return fail(format!("{} has an invalid instruction range", sig.name));
            };
            if sizes
                .get(&sig.name)
                .is_some_and(|&size| size != 0 && Some(&size) != size_offsets.last())
            {
                return fail(format!(
                    "{}: source instruction count does not span the linked symbol",
                    sig.name
                ));
            }
            let id = &sig.name;
            let mut callees = Vec::new();
            for target in dependencies(id)
                .into_iter()
                .collect::<std::collections::BTreeSet<_>>()
            {
                let Some(address) = symbols.get(&target) else {
                    return fail(format!("{target} is missing from the linked image"));
                };
                callees.push(format!("(0x{address:x}#32, sig_{target})"));
            }
            let it_states = super::parse::it_states(&func.instrs);
            let points = point_table(
                &mut out,
                id,
                "Ty",
                record
                    .points
                    .iter()
                    .enumerate()
                    .filter_map(|(index, point)| {
                        point.as_ref().map(|point| (index, (index, point)))
                    }),
                |_, (index, point)| {
                    let registers = lean_bindings(&point.regs);
                    let it = it_states
                        .get(&index)
                        .map_or_else(String::new, |state| format!(", it := 0x{state:02x}#8"));
                    let facts = point
                        .facts
                        .iter()
                        .map(lean_formula)
                        .collect::<Vec<_>>()
                        .join(", ");
                    let slots = lean_bindings(&point.slots.wide);
                    // Known `i32` fields of the signature's unguarded borrows, as word field
                    // facts (the Lean `FieldFact`, numbered by the borrow).
                    let fields = point
                        .caps
                        .iter()
                        .filter(|cap| cap.guard == nocompiler_logic::integer::checked::formula::Formula::True)
                        .filter_map(|cap| match (&cap.origin, &cap.kind) {
                            (Some(index), crate::language::sig::CapKind::Bytes { i32s, .. }) => {
                                Some(i32s.iter().map(move |(offset, value)| {
                                    format!(
                                        "{{ cap := {index}, off := ({offset} : Int), val := {}, byte := false }}",
                                        lean_lin(value)
                                    )
                                }))
                            }
                            _ => None,
                        })
                        .flatten()
                        .collect::<Vec<_>>()
                        .join(", ");
                    let flags = point.extra.as_ref().map_or_else(
                        || "none".into(),
                        |cmp| {
                            format!(
                                "some {{ sub := {}, a := {}, b := {} }}",
                                !cmp.zero_only,
                                lean_lin(&cmp.left),
                                lean_lin(&cmp.right)
                            )
                        },
                    );
                    format!(
                        "{{ regs := {registers}, facts := [{facts}], slots4 := {slots}, fld := [{fields}], flags := {flags}{it} }}"
                    )
                },
            );
            let loops = record
                .loops
                .iter()
                .map(|lp| {
                    let vars: Vec<_> = lp.vars.iter().map(|v| v.0).collect();
                    format!(
                        "{{ head := {}, last := {}, vars := {vars:?}, meas := {} }}",
                        lp.head,
                        lp.last,
                        lean_lin(&lp.measure)
                    )
                })
                .collect::<Vec<_>>();
            let kept = record
                .kept
                .iter()
                .map(|(r, v)| format!("({r}, {})", v.0))
                .collect::<Vec<_>>();
            let _ = writeln!(
                out,
                "def fn_{id} : Fn where\n  sig := sig_{id}\n  entry := 0x{entry:x}#32\n  offsets := {size_offsets:?}\n  regVar := [{}]\n  fresh := {}\n  types := [{}]\n  callees := [{}]\n  loops := [{}]",
                kept.join(", "),
                record.fresh,
                points.join(", "),
                callees.join(", "),
                loops.join(", "),
            );
        }
        checked.push(&sig.name);
    }
    if checked.is_empty() {
        return fail("no safe Thumb functions have a signature".into());
    }
    if image.is_some() {
        // A closed program needs every callee checked in it: with an assumed callee each
        // function is checked on its own, under its callees' contracts.
        let linked_program = (has_calls || args.certs) && assuming.is_empty();
        if linked_program {
            let functions = order
                .iter()
                .map(|name| format!("fn_{name}"))
                .collect::<Vec<_>>();
            let _ = writeln!(out, "def program : List Fn := [{}]", functions.join(", "));
        }
        let code = crate::cli::check_thumb_lean(file, &out, args, linked_program, &assuming);
        return if unparsed { ExitCode::FAILURE } else { code };
    }
    for name in checked {
        match assuming.get(name.as_str()) {
            Some(callees) => println!(
                "{name}: checked (Thumb assembly, assuming the contracts of {})",
                callees.join(", ")
            ),
            None => println!("{name}: checked (Thumb assembly)"),
        }
    }
    if unparsed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// The closed-program proof: each function's `Fn.check` by the library tactic `nocompiler_check`
/// (one guarded `native_decide`; under kernel-only one kernel check for the structure and entry
/// and one per point), each call table by `nocompiler_decide`, joined into `Prog.check` and
/// `Prog.check_sound`.
pub(crate) fn write_link_certificates(
    out: &mut String,
    functions: &[(String, String)],
    profile: &str,
) {
    // the proof mode: one guarded `native_decide` per check by default (docs/trust.md)
    let native = nocompiler_proof::axioms::native_option_in();
    for (_, id) in functions {
        let _ = writeln!(
            out,
            "\n{native}private theorem cert_{id} : {id}.check {profile} code = true := by nocompiler_check"
        );
    }
    let _ = writeln!(out, "private def cert_lib_0 : Lib := []");
    for (i, (_, id)) in functions.iter().enumerate() {
        let next = i + 1;
        let _ = writeln!(
            out,
            "
{native}private theorem cert_call_{i} : {id}.callsOk cert_lib_{i} = true := by nocompiler_decide
private def cert_lib_{next} : Lib := ({id}.entry, {id}.sig, {id}.domIn cert_lib_{i}) :: cert_lib_{i}
"
        );
    }
    let size = functions.len();
    let _ = writeln!(
        out,
        "private theorem cert_prog_{size} : Prog.check {profile} code cert_lib_{size} [] = true := rfl"
    );
    for (i, (_, id)) in functions.iter().enumerate().rev() {
        let next = i + 1;
        let remaining = functions[i..]
            .iter()
            .map(|(_, id)| id.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let rest = functions[next..]
            .iter()
            .map(|(_, id)| id.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(
            out,
            "
private theorem cert_prog_{i} : Prog.check {profile} code cert_lib_{i} [{remaining}] = true := by
  change ({id}.check {profile} code && {id}.callsOk cert_lib_{i} &&
    Prog.check {profile} code cert_lib_{next} [{rest}]) = true
  simp only [cert_{id}, cert_call_{i}, cert_prog_{next}, Bool.true_and]"
        );
    }
    let _ = writeln!(
        out,
        "
theorem checked_program : Prog.check {profile} code [] program = true := cert_prog_0
theorem program_ok (T : TokEnv32) : Lib.Ok {profile} code T (Prog.lib [] program) :=
  Prog.check_sound program (by intro _ _ _ h; cases h) checked_program"
    );
}
