//! `nocompiler proof …`: Lean proof artifacts on their own.
//!
//! - `proof export ORIG.elf:FUNC CAND` (or `ORIG.elf CAND --function FUNC`) writes the Lean
//!   definitions of a replaced region and the obligation a hand proof must discharge, whatever
//!   the checkers say (`nocompiler_rel::api::export`); with `-o OUT.lean`, one Lean file of the
//!   definitions and the ELF binding for library users (`api::export_file`); with `--modules`,
//!   the modules `equiv prove` would build for the program, not built.
//! - `proof check FILE --theorem T [--for ELF:FUNC --candidate CAND]` compiles FILE as its own
//!   module and audits it (`nocompiler_proof::check`): `proved` only when T is a theorem of FILE,
//!   its axioms pass the policy, FILE changes nothing about elaboration, and — with `--for` — T
//!   states exactly the generated statement about those ELF bytes, which are unchanged.
//! - `proof inspect FILE --theorem T` runs the same audit and prints what it found (axioms,
//!   untrusted modules, violations) without a verdict.
//!
//! Every report is the unified proof report (`nocompiler_proof::report`); a proof command exits 0
//! only with `proved` (or, for `export`/`inspect`, when nothing is claimed).

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Args, Subcommand};
use nocompiler_proof::check::{CheckRequest, check};
use nocompiler_proof::lean_dir::default_lean_dir;
use nocompiler_proof::report::{ProofReport, Property, Reason, Scope, Trust};
use serde_json::{Value, json};

#[derive(Subcommand)]
pub enum ProofCommand {
    /// Reuse a trusted typed placement proof on two FILE:FUNCTION selectors.
    /// Pin the audited Stage2 module with NOCOMPILER_PROOF_SHA256.
    Bind {
        proof: PathBuf,
        original: String,
        candidate: String,
        /// Save the checked link theorem and its inputs in a new directory.
        #[arg(long)]
        keep: Option<PathBuf>,
    },
    /// Write Lean definitions for a replacement, whatever the checkers say: the region and the
    /// obligation a hand proof gives; one file (`-o`); or the program's modules (`--modules`).
    Export(Box<ExportArgs>),
    /// Check that FILE proves THEOREM (about ELF:FUNC with --for), with only the allowed axioms.
    #[command(after_help = nocompiler_proof::axioms::KERNEL_ONLY_HELP)]
    Check(CheckArgs),
    /// Report what the audit finds in a proof file: axioms, untrusted modules, violations.
    #[command(after_help = nocompiler_proof::axioms::KERNEL_ONLY_HELP)]
    Inspect(InspectArgs),
    /// Check a certificate module (`safe prove --certs`) in separate Lean processes: the record,
    /// each part, then the final theorems, each compiled alone into OUTDIR.
    #[command(after_help = nocompiler_proof::axioms::KERNEL_ONLY_HELP)]
    Replay(ReplayArgs),
}

#[derive(Args)]
pub struct ExportArgs {
    /// The original: `ORIG.elf:FUNCTION`, `ORIG.elf:START:END` (RV64), or `ORIG.elf` with
    /// `--function`.
    #[arg(value_name = "ORIG")]
    pub target: String,
    /// The candidate replacement, typed assembly `CAND.s[:FUNCTION]` (one per function,
    /// comma-separated). Without one (`-o` only): the region's code, domain and ELF binding.
    #[arg(value_name = "CAND")]
    pub candidate: Option<PathBuf>,
    /// The functions of ORIG.elf the candidate replaces (as `equiv prove --function`).
    #[arg(long, value_name = "F[,G…]")]
    pub function: Option<String>,
    /// Write one Lean file here instead of modules of the Lean project.
    #[arg(
        short = 'o',
        long = "output",
        value_name = "OUT.lean",
        conflicts_with = "modules"
    )]
    pub out: Option<PathBuf>,
    /// With `-o`: the namespace of the definitions (default: from the file name).
    #[arg(long, value_name = "NS", requires = "out")]
    pub namespace: Option<String>,
    /// Write the modules `equiv prove` builds for the program, without building them (no
    /// theorem).
    #[arg(long)]
    pub modules: bool,
    /// Work directory for the checkers' artifacts.
    #[arg(long, value_name = "DIR")]
    pub keep: Option<PathBuf>,
    #[command(flatten)]
    pub replacement: nocompiler_rel::api::ReplacementOptions,
}

#[derive(Args)]
pub struct CheckArgs {
    /// The Lean file holding the proof (compiled as its own module).
    #[arg(value_name = "FILE.lean")]
    pub file: PathBuf,
    /// The fully qualified theorem to check.
    #[arg(long, value_name = "NAME")]
    pub theorem: String,
    /// Bind the theorem to this function of a linked program: it must state the generated
    /// statement about these ELF bytes.
    #[arg(long = "for", value_name = "ELF:FUNC", requires = "candidate")]
    pub for_: Option<String>,
    /// Verifier-owned Lean specification defining approvedStatement : Prop.
    #[arg(long, value_name = "FILE.lean", conflicts_with = "for_")]
    pub expect: Option<PathBuf>,
    /// With --for: the candidate replacement (`CAND.s[:FUNCTION]`).
    #[arg(long, value_name = "CAND", requires = "for_")]
    pub candidate: Option<PathBuf>,
    /// With --for: the module root the statement's modules are exported under (a `lean_lib` of
    /// the Lean project covers it; default: `Generated`).
    #[arg(long, value_name = "ROOT", requires = "for_")]
    pub module_root: Option<String>,
    /// The Lean project (default: the installed or source-tree lean/).
    #[arg(long, value_name = "DIR")]
    pub lean_dir: Option<PathBuf>,
    /// Time limit for each Lean job in seconds.
    #[arg(long, value_name = "SECONDS")]
    pub timeout: Option<u64>,
    /// Memory limit for each Lean job, e.g. 8G.
    #[arg(long)]
    pub mem: Option<String>,
    /// Emit the report as JSON (the default; kept for symmetry with other commands).
    #[arg(long)]
    pub json: bool,
}

#[derive(Args)]
pub struct InspectArgs {
    /// The Lean file to inspect.
    #[arg(value_name = "FILE.lean")]
    pub file: PathBuf,
    /// The theorem to report on.
    #[arg(long, value_name = "NAME")]
    pub theorem: String,
    /// The Lean project (default: the installed or source-tree lean/).
    #[arg(long, value_name = "DIR")]
    pub lean_dir: Option<PathBuf>,
    /// Emit the report as JSON (the default).
    #[arg(long)]
    pub json: bool,
}

#[derive(Args)]
pub struct ReplayArgs {
    /// The certificate module (`OUT.lean.certs.lean`, written by `safe prove --certs`).
    #[arg(value_name = "CERTS.lean")]
    pub certificate: PathBuf,
    /// A new directory for the modules (`ProofRecord`, `ProofPart<i>`, `ProofReplay`) and
    /// their .olean files.
    #[arg(value_name = "OUTDIR")]
    pub output: PathBuf,
    /// Write the modules without running Lean.
    #[arg(long)]
    pub emit_only: bool,
    /// The Lean project (default: the installed or source-tree lean/).
    #[arg(long, value_name = "DIR")]
    pub lean_dir: Option<PathBuf>,
    /// Time limit for each Lean job in seconds.
    #[arg(long, value_name = "SECONDS")]
    pub timeout: Option<u64>,
    /// Memory limit for each Lean job, e.g. 8G.
    #[arg(long)]
    pub mem: Option<String>,
}

/// Print one JSON report on stdout and its status on stderr.
fn finish(report: Value, code: u8) -> ExitCode {
    eprintln!("{}", report["status"].as_str().unwrap_or_default());
    println!("{report}");
    ExitCode::from(code)
}

/// `ORIG.elf:FUNC` (FUNC may itself be `START:END`).
fn split_target(target: &str) -> Result<(&Path, &str), String> {
    match target.split_once(':') {
        Some((elf, func)) if !elf.is_empty() && !func.is_empty() => Ok((Path::new(elf), func)),
        _ => Err(format!(
            "{target:?}: expected ELF:FUNCTION or ELF:START:END"
        )),
    }
}

/// A report that establishes nothing, for an error before any Lean ran.
fn failed(property: Property, scope: Scope, reason: Reason, error: String) -> ExitCode {
    let mut r = ProofReport::new(property, scope);
    r.fail(reason, error);
    finish(r.to_json(), r.exit_code())
}

impl ExportArgs {
    fn run(self) -> ExitCode {
        let invalid = |e: String| {
            failed(
                Property::Equivalence,
                Scope::Region,
                Reason::InvalidInput,
                e,
            )
        };
        let cand = self
            .candidate
            .as_ref()
            .map(|c| c.display().to_string())
            .unwrap_or_default();
        let (left, right) = match nocompiler_rel::cli::equiv::fold_functions(
            &self.target,
            &cand,
            self.function.as_deref(),
        ) {
            Ok(x) => x,
            Err(e) => return invalid(e),
        };
        let r = self.replacement;
        let lean_dir = r
            .lean_dir
            .clone()
            .map_or_else(default_lean_dir, PathBuf::from);
        if self.modules {
            if self.candidate.is_none() {
                return invalid("--modules needs the candidate".into());
            }
            return nocompiler_rel::api::VerifyArgs {
                left,
                right,
                keep: self.keep.map(|k| k.display().to_string()),
                mode: nocompiler_rel::api::VerificationMode::Export,
                scope: None,
                property: None,
                infer: None,
                cert: None,
                lemmas: None,
                strategy: None,
                goal_secs: None,
                goal_rounds: 0,
                opts: r,
            }
            .run();
        }
        if let Some(flag) = r
            .first_given()
            .filter(|f| !matches!(*f, "--name" | "--lean-dir" | "--overwrite"))
        {
            return invalid(format!("{flag} applies to `proof export --modules`"));
        }
        if let Some(out) = self.out {
            if out.exists() && !out.is_file() {
                return invalid(format!("{}: not a file", out.display()));
            }
            let req = nocompiler_rel::api::ExportFileRequest {
                target: left,
                candidate: self.candidate,
                out,
                namespace: self.namespace,
                lean_dir,
                keep: self.keep,
            };
            return match nocompiler_rel::api::export_file(&req) {
                // Definitions and the binding, no proof claim: `exported` is not a proof status.
                Ok(mut v) => {
                    if let Value::Object(m) = &mut v {
                        m.insert("command".into(), json!("proof export"));
                    }
                    finish(v, 0)
                }
                Err(e) => invalid(e),
            };
        }
        let (elf, func) = match split_target(&left) {
            Ok(t) => t,
            Err(e) => return invalid(e),
        };
        let req = nocompiler_rel::api::ExportRequest {
            elf: elf.to_path_buf(),
            func: func.to_owned(),
            candidate: self.candidate,
            lean_dir,
            module_root: r.module_root.unwrap_or_default(),
            name: r.name.unwrap_or_default(),
            overwrite: r.overwrite,
        };
        match nocompiler_rel::api::export(&req) {
            // Definitions and obligations, no theorem: `exported` is not a proof status.
            Ok(mut v) => {
                if let Value::Object(m) = &mut v {
                    m.entry("status").or_insert(json!("exported"));
                    m.insert("command".into(), json!("proof export"));
                }
                finish(v, 0)
            }
            Err(e) => invalid(e),
        }
    }
}

fn read_approved_statement(
    path: &Path,
) -> Result<nocompiler_proof::check::ExpectedStatement, String> {
    use nocompiler_proof::{check::ExpectedStatement, report::Guarantees};
    let source = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut imports = Vec::new();
    let mut definitions = String::new();
    let mut body = false;
    for line in source.lines() {
        if !body {
            if let Some(module) = line.trim().strip_prefix("import ") {
                imports.push(module.to_owned());
                continue;
            }
            if line.trim().is_empty() {
                continue;
            }
            body = true;
        }
        definitions.push_str(line);
        definitions.push('\n');
    }
    Ok(ExpectedStatement {
        imports,
        definitions,
        statement: "approvedStatement".into(),
        artifacts: vec![],
        property: Property::Equivalence,
        scope: Scope::Function,
        target: None,
        guarantees: Guarantees::default(),
    })
}

impl CheckArgs {
    fn run(self) -> ExitCode {
        let lean_dir = self.lean_dir.unwrap_or_else(default_lean_dir);
        let expected = match &self.for_ {
            None => match self
                .expect
                .as_deref()
                .map(read_approved_statement)
                .transpose()
            {
                Ok(expected) => expected,
                Err(error) => {
                    return failed(
                        Property::Equivalence,
                        Scope::Function,
                        Reason::InvalidInput,
                        error,
                    );
                }
            },
            Some(target) => {
                let bound = split_target(target).and_then(|(elf, func)| {
                    nocompiler_rel::api::expected_for(
                        elf,
                        func,
                        self.candidate.as_deref(),
                        &lean_dir,
                        self.module_root.as_deref().unwrap_or_default(),
                    )
                });
                match bound {
                    Ok(e) => Some(e),
                    Err(e) => {
                        return failed(
                            Property::Equivalence,
                            Scope::Region,
                            Reason::InvalidInput,
                            format!("--for {target}: {e}"),
                        );
                    }
                }
            }
        };
        let report = check(&CheckRequest {
            lean_dir,
            file: self.file,
            theorem: self.theorem,
            // the proof mode (docs/trust.md): native unless `--kernel-only`
            trust: Trust::configured(),
            expected,
            timeout_secs: self.timeout,
            memory: self.mem,
        });
        finish(report.to_json(), report.exit_code())
    }
}

impl InspectArgs {
    fn run(self) -> ExitCode {
        // The kernel policy's audit, read for its findings rather than its verdict.
        let report = check(&CheckRequest {
            lean_dir: self.lean_dir.unwrap_or_else(default_lean_dir),
            file: self.file.clone(),
            theorem: self.theorem.clone(),
            trust: Trust::Kernel,
            expected: None,
            timeout_secs: None,
            memory: None,
        });
        let Some(audit) = report.details.get("audit") else {
            // Lean never got to the audit (the file does not compile, say): that report says why.
            return finish(report.to_json(), report.exit_code());
        };
        finish(
            json!({
                "schema_version": 2,
                "command": "proof inspect",
                "status": "inspected",
                "file": self.file.display().to_string(),
                "theorem": self.theorem,
                "audit": audit,
                "kernel_check": report.to_json()["status"],
            }),
            0,
        )
    }
}

impl ReplayArgs {
    fn run(self) -> ExitCode {
        let req = nocompiler_proof::replay::ReplayRequest {
            certificate: self.certificate.clone(),
            output: self.output.clone(),
            lean_dir: self.lean_dir.unwrap_or_else(default_lean_dir),
            emit_only: self.emit_only,
            memory: self.mem,
            timeout_secs: self.timeout,
        };
        let base = json!({
            "schema_version": 2,
            "command": "proof replay",
            "file": self.certificate.display().to_string(),
            "output": self.output.display().to_string(),
        });
        let with = |mut v: Value, extra: Value| {
            if let (Some(v), Some(extra)) = (v.as_object_mut(), extra.as_object()) {
                v.extend(extra.clone());
            }
            v
        };
        match nocompiler_proof::replay::replay(&req) {
            Err(e) => finish(with(base, json!({"status": "error", "error": e})), 2),
            Ok(runs) => {
                let modules: Vec<Value> = runs
                    .iter()
                    .map(
                        |r| json!({"module": r.name, "ok": r.ok, "secs": r.secs, "error": r.error}),
                    )
                    .collect();
                let (status, code) = if self.emit_only {
                    ("emitted", 0)
                } else if runs.iter().all(|r| r.ok) {
                    ("checked", 0)
                } else {
                    ("failed", 1)
                };
                finish(
                    with(base, json!({"status": status, "modules": modules})),
                    code,
                )
            }
        }
    }
}

impl ProofCommand {
    pub fn run(self) -> ExitCode {
        match self {
            Self::Export(args) => (*args).run(),
            Self::Check(args) => args.run(),
            Self::Inspect(args) => args.run(),
            Self::Replay(args) => args.run(),
            Self::Bind {
                proof,
                original,
                candidate,
                keep,
            } => {
                let result = std::env::var("NOCOMPILER_PROOF_SHA256")
                    .map_err(|_| "missing trusted NOCOMPILER_PROOF_SHA256".to_owned())
                    .and_then(|digest| {
                        nocompiler_rel::api::reuse::bind_with_output(
                            &proof,
                            &digest,
                            [&original, &candidate],
                            keep.as_deref(),
                        )
                    });
                match result {
                    Ok(report) => {
                        println!("{report}");
                        ExitCode::SUCCESS
                    }
                    Err(error) => {
                        println!("{}", json!({"status":"not-bound","error":error}));
                        ExitCode::FAILURE
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn targets_split_at_the_first_colon() {
        assert_eq!(split_target("a.elf:f").unwrap(), (Path::new("a.elf"), "f"));
        assert_eq!(
            split_target("a.elf:0x10:0x20").unwrap(),
            (Path::new("a.elf"), "0x10:0x20")
        );
        assert!(split_target("a.elf").is_err());
        assert!(split_target("a.elf:").is_err());
        assert!(split_target(":f").is_err());
    }
}
