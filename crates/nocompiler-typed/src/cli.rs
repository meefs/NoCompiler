//! `nocompiler-typed check FILE.s [--ledger OUT.json] [--states] [--image LINKED.elf] …`
//!
//! Checks every safe function of a typed assembly file. Exit status 0 when all pass, 1 when
//! one is rejected or a requested proof is unavailable, 2 on usage, 3 on invalid input.

use crate::target::Target;
use crate::{ledger, rv64::asm, rv64::check};
use clap::{Args, Parser, Subcommand, ValueEnum};
use std::process::ExitCode;

pub(crate) fn finish_ledger(
    mut report: serde_json::Value,
    target: Target,
    accepted: bool,
    proof_attempt: Option<serde_json::Value>,
) -> serde_json::Value {
    use serde_json::json;
    report["schema_version"] = json!(1);
    report["target"] = json!(target.as_str());
    report["checker_status"] = json!(if accepted { "accepted" } else { "rejected" });
    report["status"] = json!(match (accepted, proof_attempt.as_ref()) {
        (false, _) => "checker-rejected",
        (true, None) => "checker-accepted",
        (true, Some(attempt)) if attempt["status"] == "proved" => "proved",
        (true, Some(_)) => "unknown",
    });
    if let Some(attempt) = proof_attempt {
        report["proof_attempt"] = attempt;
    }
    report
}

pub(crate) fn input_error(error: impl std::fmt::Display) -> ExitCode {
    eprintln!("{error}");
    ExitCode::from(3)
}

#[derive(Clone, Copy, ValueEnum)]
enum LoopMode {
    Natural,
    Interval,
}

#[derive(Args)]
pub(crate) struct LinkedLimits {
    /// Time limit per Lean job in seconds (KERNEL_TIMEOUT).
    #[arg(long, requires = "prove", value_parser = clap::value_parser!(u64).range(1..=i64::MAX as u64))]
    timeout: Option<u64>,
    /// Memory limit per Lean job (KERNEL_MEM).
    #[arg(long, requires = "prove", value_parser = nocompiler_proof::lean_runtime::memory_limit)]
    mem: Option<String>,
}

impl LinkedLimits {
    pub(crate) fn resolve(&self) -> crate::safe_prove::Opts {
        crate::safe_prove::Opts::resolve(self.mem.clone(), self.timeout, None)
    }
}

#[derive(Args)]
pub struct CheckArgs {
    #[command(flatten)]
    pub(crate) limits: LinkedLimits,
    pub(crate) file: String,
    #[arg(long, value_parser = parse_target)]
    target: Option<crate::target::Target>,
    #[arg(long)]
    pub(crate) ledger: Option<String>,
    #[arg(long)]
    pub(crate) states: bool,
    #[arg(long)]
    pub(crate) object: Option<String>,
    #[arg(long)]
    pub(crate) image: Option<String>,
    #[arg(long)]
    pub(crate) export_lean: Option<String>,
    #[arg(long)]
    pub(crate) export_json: Option<String>,
    #[arg(long, requires_all = ["image", "export_lean"])]
    pub(crate) prove: bool,
    #[arg(long)]
    pub(crate) certs: bool,
    #[arg(long)]
    pub(crate) lean_dir: Option<String>,
    #[arg(long, default_value = "natural")]
    loops: LoopMode,
    /// Also export the functions the checker rejected (their definitions only: `Fn.check` is
    /// false for them), for hand-written proofs. The exit status and the ledger are unchanged.
    #[arg(long, hide = true, requires = "export_lean")]
    pub(crate) export_rejected: bool,
}

impl CheckArgs {
    pub(crate) fn natural_loops(&self) -> bool {
        matches!(self.loops, LoopMode::Natural)
    }
}

fn parse_target(value: &str) -> Result<crate::target::Target, &'static str> {
    crate::target::Target::parse(value).ok_or("expected riscv64, aarch64, or thumb")
}

#[derive(Args)]
pub struct LinkArgs {
    #[command(flatten)]
    limits: LinkedLimits,
    #[arg(long, value_parser = parse_target)]
    target: Option<Target>,
    #[arg(required = true)]
    files: Vec<String>,
    #[arg(long, default_value = "natural")]
    loops: LoopMode,
    #[arg(long)]
    image: Option<String>,
    #[arg(long, requires = "prove")]
    export_lean: Option<String>,
    #[arg(long, requires = "prove")]
    lean_dir: Option<String>,
    /// Verify recorded point certificates against the linked image.
    #[arg(long, requires_all = ["prove", "export_lean"])]
    certs: bool,
    #[arg(long, requires = "image")]
    prove: bool,
}

#[derive(Subcommand)]
enum Command {
    /// Check the contracts of a typed assembly file.
    Check(CheckArgs),
    /// Check the contracts of a group of typed assembly files.
    Link(LinkArgs),
}

#[derive(Parser)]
#[command(name = "nocompiler-typed")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

/// The command line for the standalone checker and the top-level safety command.
pub fn run(args: Vec<String>) -> ExitCode {
    run_named("nocompiler-typed", args)
}

/// Parse the shared safety commands with a name appropriate to the entry point.
pub fn run_named(name: &str, args: Vec<String>) -> ExitCode {
    // `--kernel-only`: kernel-only proof mode (docs/trust.md "Proof modes"), for any subcommand
    let args = nocompiler_proof::axioms::take_kernel_only_flag(args);
    let cli = match Cli::try_parse_from(std::iter::once(name.to_owned()).chain(args)) {
        Ok(cli) => cli,
        Err(err) => {
            let code = err.exit_code();
            let _ = err.print();
            return ExitCode::from(code as u8);
        }
    };
    match cli.command {
        Command::Check(args) => check_file(args),
        Command::Link(args) => link(args),
    }
}

pub fn link(args: LinkArgs) -> ExitCode {
    let natural = matches!(args.loops, LoopMode::Natural);
    let mut files = Vec::new();
    for path in args.files {
        match std::fs::read_to_string(&path) {
            Ok(src) => files.push((path, src)),
            Err(e) => {
                eprintln!("{path}: {e}");
                return ExitCode::from(3);
            }
        }
    }
    let detected = files
        .iter()
        .filter_map(|(_, source)| Target::detect(source));
    let target = args
        .target
        .or_else(|| {
            let bytes = std::fs::read(args.image.as_ref()?).ok()?;
            Target::of_elf(&bytes)
        })
        .or_else(|| detected.clone().find(|&target| target == Target::Thumb))
        .or_else(|| detected.clone().next())
        .unwrap_or(Target::Riscv64);
    if target != Target::Riscv64 {
        if target == Target::Thumb && detected.into_iter().any(|target| target != Target::Thumb) {
            return input_error("Thumb link inputs must all target Thumb");
        }
        if target == Target::Aarch64 && args.prove && args.export_lean.is_none() {
            return input_error("AArch64 safe prove of a group requires --export-lean");
        }
        let args = CheckArgs {
            limits: args.limits,
            file: files[0].0.clone(),
            target: Some(target),
            ledger: None,
            states: false,
            object: None,
            image: args.image,
            export_lean: args.export_lean,
            export_json: None,
            prove: args.prove,
            certs: args.certs,
            lean_dir: args.lean_dir,
            loops: args.loops,
            export_rejected: false,
        };
        if target == Target::Aarch64 {
            return crate::a64::cli::link_files(&files, &args);
        }
        let sources = files
            .iter()
            .map(|(path, source)| (path.as_str(), source.as_str()));
        return crate::thumb::cli::check_sources(&args.file, sources, &args);
    }
    if args.certs {
        return input_error("--certs is available for AArch64 and Thumb-2");
    }
    let r = crate::link::link(
        &files,
        check::Options {
            record: false,
            natural_loops: natural,
        },
    );
    for e in &r.functions {
        println!("{}: {} ({})", e.name, e.status, e.file);
    }
    let mut proved = !args.prove;
    if let (true, Some(img_file)) = (args.prove && r.ok(), &args.image) {
        let bytes = match std::fs::read(img_file) {
            Ok(b) => b,
            Err(e) => {
                eprintln!("{img_file}: {e}");
                return ExitCode::from(3);
            }
        };
        if Target::of_elf(&bytes) != Some(Target::Riscv64) {
            return input_error(format!("{img_file}: expected an RV64 linked image"));
        }
        let (Ok(image), Ok(text)) = (
            crate::rv64::object::symbol_addresses(&bytes),
            crate::rv64::object::text_words(&bytes),
        ) else {
            eprintln!("{img_file}: not a linked ELF with .text");
            return ExitCode::from(3);
        };
        let sizes = crate::rv64::object::symbol_sizes(&bytes).ok();
        let mut checked = Vec::new();
        for (path, src) in &files {
            let prog = match asm::parse(src) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("{path}:{}: [syntax] {}", e.line, e.msg);
                    return ExitCode::from(3);
                }
            };
            let (ck, rep) = check::check_program_opts(
                &prog,
                check::Options {
                    record: true,
                    natural_loops: natural,
                },
            );
            checked.push((path.clone(), prog, ck, rep));
        }
        let dir = args
            .lean_dir
            .clone()
            .map(std::path::PathBuf::from)
            .unwrap_or_else(nocompiler_proof::lean_dir::default_lean_dir);
        let lean_dir = dir.as_path();
        let options = args.limits.resolve();
        let limits = options.limits();
        let result = crate::rv64::export::to_lean_linked(&checked, &image, &text, sizes.as_ref())
            .and_then(|m| crate::certgen::generate_with_limits(lean_dir, &m, limits))
            .and_then(|m| {
                if let Some(out) = &args.export_lean {
                    std::fs::write(out, &m).map_err(|e| format!("{out}: {e}"))?;
                }
                nocompiler_proof::axioms::run_lean_with_limits(lean_dir, &m, "prog_meets", limits)
            });
        match result {
            Ok(ax) if nocompiler_proof::axioms::accepted(&ax) => {
                proved = true;
                println!("prove: prog_meets (axioms: {})", ax.join(", "));
            }
            Ok(ax) => println!("prove: not proved: axioms not accepted {}", ax.join(", ")),
            Err(e) => println!("prove: not proved: {e}"),
        }
    }
    for (f, e) in &r.errors {
        println!(
            "{f}:{}: [{}] {}",
            e.line,
            e.rule.as_str(),
            e.msg.lines().next().unwrap_or("")
        );
    }
    if r.errors
        .iter()
        .any(|(_, e)| matches!(e.rule, check::Rule::Syntax))
    {
        ExitCode::from(3)
    } else if r.ok() && proved {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

pub fn check_file(args: CheckArgs) -> ExitCode {
    let file = &args.file;
    let src = match std::fs::read_to_string(file) {
        Ok(src) => src,
        Err(e) => {
            eprintln!("{file}: {e}");
            return ExitCode::from(3);
        }
    };
    let target = args
        .target
        .or_else(|| {
            let bytes = std::fs::read(args.image.as_ref()?).ok()?;
            crate::target::Target::of_elf(&bytes)
        })
        .or_else(|| crate::target::Target::detect(&src))
        .unwrap_or(crate::target::Target::Riscv64);
    if target == crate::target::Target::Aarch64 {
        return crate::a64::cli::check_file(file, &src, &args);
    }
    if target == crate::target::Target::Thumb {
        return if file.ends_with(".lean") {
            check_thumb_lean(file, &src, &args, false, &Default::default())
        } else {
            crate::thumb::cli::check_file(file, &src, &args)
        };
    }
    let options = args.limits.resolve();
    let limits = options.limits();
    let natural = args.natural_loops();
    let CheckArgs {
        ledger: ledger_out,
        object,
        image: image_file,
        prove,
        certs,
        lean_dir,
        states,
        export_lean,
        export_json,
        export_rejected,
        ..
    } = args;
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
    let image = match &image_bytes {
        None => None,
        Some(b) => match crate::rv64::object::symbol_addresses(b) {
            Ok(m) => Some(m),
            Err(e) => {
                eprintln!("{}: {e}", image_file.as_deref().unwrap_or(""));
                return ExitCode::from(3);
            }
        },
    };
    if let (Some(path), Some(bytes)) = (&image_file, &image_bytes)
        && let Some(got) = Target::of_elf(bytes)
        && got != Target::Riscv64
    {
        return input_error(format!("{path}: expected riscv64, found {}", got.as_str()));
    }
    let prog = match asm::parse(&src) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("{file}:{}: [syntax] {}", e.line, e.msg);
            return ExitCode::from(3);
        }
    };
    let mut resolved;
    let proof_program = if prove && let Some(image) = &image {
        resolved = prog.clone();
        crate::rv64::indirect::resolve_register_calls(&mut resolved, image);
        &resolved
    } else {
        &prog
    };
    let (ck, mut rep) = check::check_program_opts(
        proof_program,
        check::Options {
            record: ledger_out.is_some()
                || states
                || export_lean.is_some()
                || export_json.is_some(),
            natural_loops: natural,
        },
    );
    if let Some(o) = &object {
        match std::fs::read(o) {
            Ok(bytes) => rep
                .global
                .extend(crate::rv64::object::compare(&prog, &bytes)),
            Err(e) => {
                eprintln!("{o}: {e}");
                return ExitCode::from(3);
            }
        }
    }
    for e in &rep.global {
        println!("{file}:{}: [{}] {}", e.line, e.rule.as_str(), e.msg);
    }
    for f in &rep.funcs {
        let kind = match f.kind {
            Some(crate::language::syntax::FnKind::Safe) => "safe",
            Some(crate::language::syntax::FnKind::Unsafe) => "unsafe",
            Some(crate::language::syntax::FnKind::Extern) => "extern",
            None => "?",
        };
        match &f.error {
            None if kind == "safe" => println!(
                "{}: checked ({} queries, {} µs)",
                f.name, f.nqueries, f.micros
            ),
            None => println!("{}: {kind} (contract assumed, body not checked)", f.name),
            Some(e) => println!(
                "{}: REJECTED {file}:{}: [{}] {}",
                f.name,
                e.line,
                e.rule.as_str(),
                e.msg
            ),
        }
        if states {
            for (ix, line, s) in &f.states {
                println!("  @{ix} line {line}: {s}");
            }
        }
    }
    // the linked .text, for the program's theorem (--prove)
    // the linked .text: for local data symbols' addresses, and the program's theorem (--prove)
    // the linked image's symbol sizes: an external callee's code range
    let sizes = image_bytes
        .as_ref()
        .and_then(|b| crate::rv64::object::symbol_sizes(b).ok());
    let text = match &image_bytes {
        Some(b) => match crate::rv64::object::text_words(b) {
            Ok(c) => Some(c),
            Err(e) => {
                eprintln!("{}: {e}", image_file.as_deref().unwrap_or(""));
                return ExitCode::from(3);
            }
        },
        None => None,
    };
    let code = if prove { text.clone() } else { None };
    let stem = std::path::Path::new(file)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("prog");
    let module_id: String = stem
        .chars()
        .map(|c| if c.is_alphanumeric() { c } else { '_' })
        .collect();
    let module = format!("NoCompiler.Typed.Export.{module_id}");
    let mut proof = None;
    let mut partial_proofs = Vec::new();
    let mut proof_attempt = None;
    let mut record_proof = |status: &str, reason: Option<String>| {
        proof_attempt = Some(serde_json::json!({"status": status, "reason": reason}));
    };
    if let Some(out) = &export_lean {
        // `--export-rejected`: the rejected functions' definitions too, in the export only.
        let export_rep;
        let rep_for_export = if export_rejected {
            let mut r = rep.clone();
            for f in &mut r.funcs {
                if f.export.is_none() {
                    f.export = f.rejected_export.clone();
                }
            }
            export_rep = r;
            &export_rep
        } else {
            &rep
        };
        let text = crate::rv64::export::to_lean_text(
            proof_program,
            &ck,
            rep_for_export,
            &module,
            image.as_ref(),
            code.as_ref(),
            text.as_ref(),
            sizes.as_ref(),
        );
        if let Err(e) = std::fs::write(out, &text) {
            eprintln!("{out}: {e}");
            return ExitCode::from(3);
        }
        // The export contains the accepted functions. A rejected sibling keeps the file's
        // exit status nonzero, while the ledger can still record evidence for that subset.
        let blocked = if !rep.global.is_empty() {
            Some("proof requires a checker report without global errors")
        } else if !rep.funcs.iter().any(|f| f.export.is_some()) {
            Some("proof requires at least one accepted safe function")
        } else {
            None
        };
        if let (true, Some(reason)) = (prove, blocked) {
            record_proof("blocked", Some(reason.into()));
            println!("prove: blocked ({reason})");
        } else if prove {
            let dir = lean_dir
                .clone()
                .map(std::path::PathBuf::from)
                .unwrap_or_else(nocompiler_proof::lean_dir::default_lean_dir);
            let lean_dir = dir.as_path();
            let image = image.as_ref().expect("--prove requires --image");
            let partial = crate::rv64::export::partial_leaves(proof_program, &ck, &rep, image);
            let ext = crate::rv64::export::externals(proof_program, &ck, &rep, image);
            if let Err(reason) = &partial {
                println!("prove: blocked ({reason})");
                record_proof("blocked", Some(reason.clone()));
            } else if let Ok(Some(leaves)) = partial {
                let path = if certs {
                    crate::checker::certificate::artifact_path(out)
                } else {
                    out.clone()
                };
                let ids = leaves
                    .iter()
                    .map(|name| {
                        crate::rv64::export::lean_ident(name)
                            .trim_matches(['«', '»'])
                            .to_owned()
                    })
                    .collect::<Vec<_>>();
                match crate::prove::PartialProofModule::prepare(
                    lean_dir,
                    text,
                    &module,
                    ids.iter().cloned(),
                    certs,
                    limits,
                ) {
                    Ok(proof_module) => {
                        if certs && let Err(e) = std::fs::write(&path, &proof_module.text) {
                            return input_error(format!("{path}: {e}"));
                        }
                        let mut results = proof_module.audit(lean_dir, &path, limits);
                        let mut errors = Vec::new();
                        for (name, id) in leaves.into_iter().zip(ids) {
                            match results
                                .remove(&id)
                                .unwrap_or_else(|| Err(format!("missing proof job for {name}")))
                            {
                                Ok(crate::prove::AuditedLeaf {
                                    path,
                                    theorem,
                                    axioms,
                                }) => {
                                    println!("prove: {theorem} (axioms: {})", axioms.join(", "));
                                    partial_proofs.push(ledger::Proof {
                                        kind: ledger::ProofKind::Partial,
                                        module: path,
                                        theorem,
                                        axioms,
                                        functions: vec![(name, Vec::new())],
                                        assumes: Vec::new(),
                                    });
                                }
                                Err(e) => {
                                    println!("prove: not proved: {e}");
                                    errors.push(e);
                                }
                            }
                        }
                        if errors.is_empty() {
                            record_proof("proved", None);
                        } else {
                            record_proof("failed", Some(errors.join("\n")));
                        }
                    }
                    Err(e) => {
                        println!("prove: not proved: {e}");
                        record_proof("failed", Some(e));
                    }
                }
            } else if let Some(assumes) = ext {
                // --certs: the kernel checks recorded certificates, one theorem per point
                // theorem D, or relative to the external callees' contracts
                let thm = if assumes.is_empty() {
                    "prog_meets"
                } else {
                    "prog_meets_rel"
                };
                let (proof_text, theorem) = if certs {
                    (
                        crate::prove::certify_with_limits(lean_dir, &text, &module, limits),
                        thm.to_string(),
                    )
                } else {
                    (Ok(text.clone()), format!("{module}.{thm}"))
                };
                if certs && let Ok(t) = &proof_text {
                    // the module the proof is in, next to the export (written before the
                    // kernel check, so a killed check leaves it for diagnosis)
                    if let Err(e) =
                        std::fs::write(crate::checker::certificate::artifact_path(out), t)
                    {
                        return input_error(format!("{out}.certs.lean: {e}"));
                    }
                }
                let attempt = match &proof_text {
                    Ok(t) => nocompiler_proof::axioms::run_lean_with_limits(
                        lean_dir, t, &theorem, limits,
                    ),
                    Err(e) => Err(e.clone()),
                };
                match attempt {
                    Ok(ax) if nocompiler_proof::axioms::accepted(&ax) => {
                        record_proof("proved", None);
                        println!("prove: {theorem} (axioms: {})", ax.join(", "));
                        let order = crate::rv64::export::callee_first(proof_program, &rep);
                        proof = Some(crate::ledger::Proof {
                            kind: ledger::ProofKind::Total,
                            module: if certs {
                                crate::checker::certificate::artifact_path(out)
                            } else {
                                out.clone()
                            },
                            theorem,
                            axioms: ax,
                            assumes,
                            functions: order
                                .iter()
                                .map(|n| {
                                    (
                                        n.clone(),
                                        crate::rv64::export::checked_callees_in(
                                            proof_program,
                                            &rep,
                                            n,
                                        ),
                                    )
                                })
                                .collect(),
                        });
                    }
                    Ok(ax) => {
                        let reason = format!("axioms not accepted {}", ax.join(", "));
                        println!("prove: not proved: {reason}");
                        record_proof("failed", Some(reason));
                    }
                    Err(e) => {
                        println!("prove: not proved: {e}");
                        record_proof("failed", Some(e));
                    }
                }
            } else {
                let reason = "a callee has no verified or declared linked contract";
                record_proof("blocked", Some(reason.into()));
                println!("prove: blocked ({reason})");
            }
        }
    }
    let proved = proof_attempt
        .as_ref()
        .is_some_and(|p| p["status"] == "proved");
    if let Some(out) = ledger_out {
        let j = finish_ledger(
            ledger::with_evidence(file, &ck, &rep, proof.as_ref(), &partial_proofs),
            target,
            rep.ok(),
            proof_attempt,
        );
        if let Err(e) = std::fs::write(&out, serde_json::to_string_pretty(&j).unwrap()) {
            eprintln!("{out}: {e}");
            return ExitCode::from(3);
        }
    }
    if let Some(out) = export_json {
        let j = crate::rv64::export::to_json_image(&prog, &ck, &rep, image.as_ref());
        if let Err(e) = std::fs::write(&out, serde_json::to_string_pretty(&j).unwrap()) {
            eprintln!("{out}: {e}");
            return ExitCode::from(3);
        }
    }
    if rep.ok() && (!prove || proved) {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

/// Thin Lean-checker driver for Thumb-2 (`ISA.Armv7EM.Typed.Fn.check` / `Fn.check_sound`).
///
/// Runs the Lean checker on hand-supplied or assembly-generated `Fn` records,
/// optionally bound to an ELF32 `EM_ARM` image.
pub(crate) fn check_thumb_lean(
    file: &str,
    src: &str,
    args: &CheckArgs,
    linked_program: bool,
    // Functions checked under their callees' contracts (an assumed callee): name -> callees.
    assuming: &std::collections::BTreeMap<String, Vec<String>>,
) -> ExitCode {
    use nocompiler_proof::lean_runtime::{self, Mode};
    use std::fmt::Write as _;

    if args.certs && !args.prove {
        return input_error("Thumb --certs requires --prove");
    }
    if args.object.is_some() {
        return input_error("--object is not supported for Thumb-2");
    }
    let image_bytes = match &args.image {
        None => None,
        Some(p) => match std::fs::read(p) {
            Ok(b) => Some(b),
            Err(e) => return input_error(format!("{p}: {e}")),
        },
    };
    if let Some(b) = &image_bytes
        && Target::of_elf(b) != Some(Target::Thumb)
    {
        return input_error(format!(
            "{}: expected an ARM/Thumb ELF32 image",
            args.image.as_deref().unwrap_or("")
        ));
    }
    let text = match &image_bytes {
        None => None,
        Some(b) => match crate::rv64::object::text_halfwords(b) {
            Ok(t) => Some(t),
            Err(e) => {
                return input_error(format!("{}: {e}", args.image.as_deref().unwrap_or("")));
            }
        },
    };

    // Collect `def <id> : Fn` declarations in source order.
    let mut fn_defs: Vec<(String, String)> = Vec::new();
    for line in src.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("def ")
            && let Some((lhs, rhs)) = rest.split_once(':')
        {
            let id = lhs.trim();
            let ty = rhs.trim();
            if !id.is_empty()
                && id.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                && (ty == "Fn"
                    || ty.starts_with("Fn ")
                    || ty.starts_with("ISA.Armv7EM.Typed.Fn")
                    || ty.starts_with("NoCompiler.ISA.Armv7EM.Typed.Fn"))
            {
                let name = id.strip_prefix("fn_").unwrap_or(id).to_string();
                fn_defs.push((name, id.to_string()));
            }
        }
    }
    if fn_defs.is_empty() {
        return input_error(format!(
            "{file}: no `def <id> : Fn` declaration found for the Thumb-2 Lean checker"
        ));
    }
    let has_code = src.lines().any(|l| l.trim_start().starts_with("def code "));
    if !has_code && text.is_none() {
        return input_error(format!(
            "{file}: pass --image FILE.elf (or define `def code : Code` in the .lean file)"
        ));
    }
    let prof = if src.contains("Profile.withDsp") {
        "Profile.withDsp"
    } else {
        "Profile.base"
    };
    let stem = std::path::Path::new(file)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("thumb");
    let module_id: String = stem
        .chars()
        .map(|c| if c.is_alphanumeric() { c } else { '_' })
        .collect();
    let module = format!("NoCompiler.ISA.Armv7EM.Export.{module_id}");
    let body: String = src
        .lines()
        .filter(|l| !l.trim_start().starts_with("import "))
        .collect::<Vec<_>>()
        .join("\n");

    let mut base_module = String::new();
    let _ = writeln!(
        base_module,
        "import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness"
    );
    // the proofs use the library tactics `nocompiler_check` / `nocompiler_decide` (one guarded
    // `native_decide`; one kernel check per point under kernel-only)
    if args.prove {
        let _ = writeln!(base_module, "import NoCompiler.Tactic");
    }
    base_module.push('\n');
    let _ = writeln!(base_module, "set_option maxRecDepth 200000");
    let _ = writeln!(base_module, "set_option maxHeartbeats 0\n");
    let _ = writeln!(base_module, "namespace {module}");
    let _ = writeln!(
        base_module,
        "open NoCompiler NoCompiler.ISA.Armv7EM NoCompiler.ISA.Armv7EM.Typed\n"
    );
    if let Some((base, hws)) = &text
        && !has_code
    {
        let hs: Vec<String> = hws.iter().map(|h| format!("0x{h:04x}#16")).collect();
        let _ = writeln!(
            base_module,
            "def code : Code := ⟨0x{base:x}#32, #[{}]⟩\n",
            hs.join(", ")
        );
    }
    let _ = writeln!(base_module, "{body}\n");

    let dir = args
        .lean_dir
        .clone()
        .map(std::path::PathBuf::from)
        .unwrap_or_else(nocompiler_proof::lean_dir::default_lean_dir);

    // Stage 1: evaluate `Fn.check` in Lean for every declared `Fn`.
    let mut eval_module = base_module.clone();
    let _ = writeln!(eval_module, "#eval show IO Unit from do");
    for (name, id) in &fn_defs {
        let _ = writeln!(
            eval_module,
            "  IO.println s!\"THUMB_CHK {name} {{{id}.check {prof} code}} {{{id}.sig.isPartial}}\""
        );
    }
    if linked_program {
        let _ = writeln!(
            eval_module,
            "  IO.println s!\"THUMB_PROGRAM {{Prog.check {prof} code [] program}}\""
        );
    }
    let _ = writeln!(eval_module, "end {module}");
    let ws = match lean_runtime::workspace("thumb-safe-", None) {
        Ok(w) => w,
        Err(e) => return input_error(format!("workspace: {e}")),
    };
    let eval_file = ws.path().join("Check.lean");
    if let Err(e) = std::fs::write(&eval_file, &eval_module) {
        return input_error(format!("{}: {e}", eval_file.display()));
    }
    let options = args.limits.resolve();
    let limits = options.limits();
    let run = lean_runtime::run(&dir, &eval_file, Mode::Env, limits);
    if !run.success() {
        return input_error(format!(
            "{file}: Lean check {:?}: {}",
            run.completion,
            run.diagnostic()
        ));
    }
    struct Verdict {
        accepted: bool,
        kind: crate::ledger::ProofKind,
    }
    let mut verdicts = std::collections::BTreeMap::new();
    for line in run.out.lines() {
        if let Some(rest) = line.strip_prefix("THUMB_CHK ")
            && let Some((name, result)) = rest.split_once(' ')
            && let Some((val, partial)) = result.trim().split_once(' ')
        {
            let kind = match partial {
                "true" => crate::ledger::ProofKind::Partial,
                "false" => crate::ledger::ProofKind::Total,
                _ => continue,
            };
            verdicts.insert(
                name.to_string(),
                Verdict {
                    accepted: val == "true",
                    kind,
                },
            );
        }
    }
    let program_ok = !linked_program || run.out.lines().any(|line| line == "THUMB_PROGRAM true");
    if verdicts.len() != fn_defs.len()
        || fn_defs.iter().any(|(name, _)| !verdicts.contains_key(name))
    {
        let msg = run
            .out
            .lines()
            .find(|l| l.contains("error:"))
            .unwrap_or("Lean check failed");
        return input_error(format!("{file}: {msg}"));
    }

    let mut all_accepted = program_ok;
    if !program_ok {
        println!("{file}: REJECTED [lean] ISA.Armv7EM.Typed.Prog.check returned false");
    }
    for (name, _) in &fn_defs {
        let ok = verdicts[name].accepted;
        if ok {
            match assuming.get(name) {
                Some(callees) => println!(
                    "{name}: checked (lean, assuming the contracts of {})",
                    callees.join(", ")
                ),
                None => println!("{name}: checked (lean)"),
            }
        } else {
            all_accepted = false;
            println!("{name}: REJECTED {file}: [lean] ISA.Armv7EM.Typed.Fn.check returned false");
        }
    }

    let mut proved = std::collections::BTreeMap::new();
    let mut proof_errors = Vec::new();
    let blocked = if !args.prove {
        None
    } else if !all_accepted {
        Some("proof requires all functions to be accepted".to_string())
    } else {
        None
    };
    if let Some(out) = &args.export_lean {
        let definitions_only =
            (args.certs && blocked.is_none()).then(|| format!("{base_module}end {module}\n"));
        let mut proof_module = base_module;
        if args.prove && blocked.is_none() && linked_program {
            crate::thumb::cli::write_link_certificates(&mut proof_module, &fn_defs, prof);
        } else if args.prove && blocked.is_none() {
            for (name, id) in &fn_defs {
                let tid = crate::rv64::export::lean_ident(name)
                    .trim_matches(['«', '»'])
                    .to_string();
                let native = nocompiler_proof::axioms::native_option_in();
                if matches!(verdicts[name].kind, crate::ledger::ProofKind::Partial) {
                    let theorem = if assuming.contains_key(name) {
                        format!(
                            "theorem meets_{tid} (T : TokEnv32) {{D : Dom32}}\n    \
                               (hD : Machine.Dom.sub [({id}.entry, {id}.byteSize)] D)\n    \
                               (hcall : {id}.CalleesOkA {prof} code D T) :\n    \
                               MeetsFP {prof} code D {id}.entry T {id}.sig :=\n  \
                               Fn.check_soundP {id} code T hD hcall chk_{tid}\n"
                        )
                    } else {
                        format!(
                            "theorem meets_{tid} (T : TokEnv32) :\n    \
                               MeetsFP {prof} code [({id}.entry, {id}.byteSize)] {id}.entry T {id}.sig :=\n  \
                               Fn.check_soundFP {id} code T chk_{tid}\n"
                        )
                    };
                    let _ = writeln!(
                        proof_module,
                        "{native}theorem chk_{tid} : {id}.check {prof} code = true := by nocompiler_check\n\n{theorem}"
                    );
                    continue;
                }
                if assuming.contains_key(name) {
                    // Under the callees' contracts: `hcall` is the assumption.
                    let _ = writeln!(
                        proof_module,
                        "{native}theorem chk_{tid} : {id}.check {prof} code = true := by nocompiler_check\n\n\
                         theorem meets_{tid} (T : TokEnv32) {{D : Dom32}}\n    \
                           (hD : Machine.Dom.sub [({id}.entry, {id}.byteSize)] D)\n    \
                           (hcall : {id}.CalleesOk {prof} code D T) :\n    \
                           MeetsF {prof} code D {id}.entry T {id}.sig :=\n  \
                           Fn.check_soundIn {id} code T hD hcall chk_{tid}\n"
                    );
                    continue;
                }
                let _ = writeln!(
                    proof_module,
                    "{native}theorem chk_{tid} : {id}.check {prof} code = true := by nocompiler_check\n\n\
                     theorem meets_{tid} (T : TokEnv32) :\n    \
                       Meets {prof} code [({id}.entry, {id}.byteSize)] {id}.entry T {id}.sig :=\n  \
                       Fn.check_sound {id} code T chk_{tid}\n"
                );
            }
        }
        let _ = writeln!(proof_module, "end {module}");
        if let Err(e) = std::fs::write(out, definitions_only.as_ref().unwrap_or(&proof_module)) {
            return input_error(format!("{out}: {e}"));
        }
        let artifact = if definitions_only.is_some() {
            let path = crate::checker::certificate::artifact_path(out);
            if let Err(e) = std::fs::write(&path, &proof_module) {
                return input_error(format!("{path}: {e}"));
            }

            path
        } else {
            out.clone()
        };
        if args.prove && blocked.is_none() {
            let linked_proof = linked_program.then(|| {
                nocompiler_proof::axioms::run_lean_with_limits(
                    &dir,
                    &proof_module,
                    &format!("{module}.program_ok"),
                    limits,
                )
            });
            for (name, _) in &fn_defs {
                let tid = crate::rv64::export::lean_ident(name)
                    .trim_matches(['«', '»'])
                    .to_string();
                let thm = if linked_program {
                    format!("{module}.program_ok")
                } else {
                    format!("{module}.meets_{tid}")
                };
                let proof = linked_proof.clone().unwrap_or_else(|| {
                    nocompiler_proof::axioms::run_lean_with_limits(
                        &dir,
                        &proof_module,
                        &thm,
                        limits,
                    )
                });
                match proof {
                    Ok(ax) if nocompiler_proof::axioms::accepted(&ax) => {
                        println!("prove: {thm} (axioms: {})", ax.join(", "));
                        proved.insert(
                            name.clone(),
                            serde_json::json!({
                                "lean_module": artifact,
                                "theorem": thm,
                                "axioms": ax,
                                "kind": verdicts[name].kind.as_str(),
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

    let proof_attempt = args.prove.then(|| {
        use serde_json::json;
        if let Some(reason) = &blocked {
            json!({"status": "blocked", "reason": reason})
        } else if !proof_errors.is_empty() {
            json!({"status": "failed", "reason": proof_errors.join("\n")})
        } else {
            json!({"status": "proved", "reason": null})
        }
    });
    let prove_ok = !args.prove || (blocked.is_none() && proof_errors.is_empty());
    if let Some(out) = &args.ledger {
        let funcs: Vec<serde_json::Value> = fn_defs
            .iter()
            .map(|(name, _)| {
                let ok = program_ok && verdicts[name].accepted;
                let status = if !ok {
                    "rejected"
                } else if proved.contains_key(name) && assuming.contains_key(name) {
                    "proved_assuming"
                } else if proved.contains_key(name) {
                    "proved"
                } else {
                    "checked"
                };
                serde_json::json!({
                    "name": name,
                    "status": status,
                    "assumed_callee_contracts": assuming.get(name),
                    "evidence": proved.get(name),
                    "error": if ok { serde_json::Value::Null } else {
                        serde_json::json!({"rule": "lean", "line": 0, "msg": "ISA.Armv7EM.Typed.Fn.check returned false"})
                    },
                })
            })
            .collect();
        let j = finish_ledger(
            serde_json::json!({
                "file": file,
                "functions": funcs,
                "global_errors": [],
            }),
            Target::Thumb,
            all_accepted,
            proof_attempt,
        );
        if let Err(e) = std::fs::write(out, serde_json::to_string_pretty(&j).unwrap()) {
            return input_error(format!("{out}: {e}"));
        }
    }
    if all_accepted && prove_ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
