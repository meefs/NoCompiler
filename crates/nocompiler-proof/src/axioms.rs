//! Axiom audit of a Lean theorem: the policy (`AxiomPolicy`), the in-file report
//! (`axiom_command`, `reported_axioms`) and the evidence a proof claim needs (`Evidence`).

use crate::lean_runtime::{self, Limits, Mode, Run};
use std::path::Path;
/// The axioms a proof in the Lean core may use (docs/trust.md); in kernel-only mode anything
/// else (`sorryAx`, a user axiom, `Lean.ofReduceBool` from `native_decide`) means not proved.
pub const STANDARD_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// The proof mode (docs/trust.md, "Proof modes"). Native is the default: the checkers run by
/// `native_decide` / `bv_decide`, and a proof may use `Lean.ofReduceBool`, `Lean.trustCompiler`
/// and their per-call axioms (`*._native.native_decide.ax_*`, `*._native.bv_decide.ax_*`) besides
/// the standard ones. Kernel-only (`--kernel-only`, or this variable set to anything but `0` or
/// empty) is the high-assurance mode: kernel reduction, the standard axioms only. `sorryAx` and
/// user axioms are refused in both.
pub const KERNEL_ONLY_ENV: &str = "NOCOMPILER_KERNEL_ONLY";
/// The flag every proving command accepts; it sets [`KERNEL_ONLY_ENV`] for the whole process
/// tree (the tools run each other).
pub const KERNEL_ONLY_FLAG: &str = "--kernel-only";
/// The help text every `check`/`prove` command shows for `--kernel-only` (the flag is taken
/// from the command line before the subcommand is parsed, so it is not one of its options).
pub const KERNEL_ONLY_HELP: &str = "Proof mode: `--kernel-only`, anywhere on the command line (or \
    NOCOMPILER_KERNEL_ONLY=1), selects the high-assurance mode for every Lean job of this run: \
    kernel checking, the standard axioms only. Default: `native_decide`/`bv_decide`, whose \
    compiler axioms are reported (docs/trust.md).";
/// The native tactics whose per-call axioms the native mode accepts.
pub const NATIVE_KINDS: [&str; 2] = ["native_decide", "bv_decide"];

/// Whether the high-assurance kernel-only mode is selected.
pub fn kernel_only() -> bool {
    std::env::var_os(KERNEL_ONLY_ENV).is_some_and(|v| !v.is_empty() && v != "0")
}

/// Select kernel-only mode for this process and the tools it runs.
pub fn set_kernel_only() {
    // SAFETY: called by the binaries' `main` before any thread is spawned.
    unsafe { std::env::set_var(KERNEL_ONLY_ENV, "1") };
}

/// Remove every `--kernel-only` from `args` (a command line), selecting kernel-only mode if any.
pub fn take_kernel_only_flag<T: AsRef<std::ffi::OsStr>>(args: Vec<T>) -> Vec<T> {
    let before = args.len();
    let args: Vec<T> = args
        .into_iter()
        .filter(|a| a.as_ref() != std::ffi::OsStr::new(KERNEL_ONLY_FLAG))
        .collect();
    if args.len() != before {
        set_kernel_only();
    }
    args
}

/// For a generated theorem proved by a library tactic (`nocompiler_check`, `nocompiler_kernel`,
/// `nocompiler_decide`): the prefix selecting the proof mode, `set_option nocompiler.native true in`
/// (one guarded `native_decide`) unless kernel-only.
pub fn native_option_in() -> &'static str {
    if kernel_only() {
        ""
    } else {
        "set_option nocompiler.native true in\n"
    }
}

/// For a generated closed decidable check in a module without the library tactics: `native_decide`,
/// or `decide +kernel` under kernel-only.
pub fn decide_tactic() -> &'static str {
    if kernel_only() {
        "decide +kernel"
    } else {
        "native_decide"
    }
}

/// The axioms beyond the standard ones that a theorem uses (reported with every native proof).
pub fn extra_axioms(axioms: &[String]) -> Vec<String> {
    axioms
        .iter()
        .filter(|a| !STANDARD_AXIOMS.contains(&a.as_str()))
        .cloned()
        .collect()
}

/// The configured policy accepts `axioms` (see [`AxiomPolicy::configured`]).
pub fn accepted(axioms: &[String]) -> bool {
    AxiomPolicy::configured().accepts(axioms)
}

pub const AXIOM_REPORT: &str = "NOCOMPILER_AXIOMS ";

/// Ask Lean for the transitive axioms of a fully qualified theorem.
pub fn axiom_command(theorem: &str) -> String {
    format!(
        r#"
run_cmd do
  let name := `{theorem}
  let .thmInfo _ ← Lean.getConstInfo name
    | throwError "expected a theorem: {{name}}"
  let axioms ← Lean.collectAxioms name
  let report := Lean.Json.mkObj [("theorem", Lean.toJson name.toString),
    ("axioms", Lean.toJson (axioms.map Lean.Name.toString))]
  IO.println ("{AXIOM_REPORT}" ++ report.compress)
"#
    )
}

/// Read exactly one report for the requested theorem.
pub fn reported_axioms(text: &str, theorem: &str) -> Option<Vec<String>> {
    let mut reports = text
        .lines()
        .filter_map(|line| line.strip_prefix(AXIOM_REPORT));
    let report = reports.next()?;
    if reports.next().is_some() {
        return None;
    }
    parse_axiom_report(report, theorem)
}

pub fn parse_axiom_report(report: &str, theorem: &str) -> Option<Vec<String>> {
    let record: serde_json::Value = serde_json::from_str(report).ok()?;
    if record["theorem"].as_str()? != theorem {
        return None;
    }
    serde_json::from_value(record["axioms"].clone()).ok()
}

#[derive(Clone, Copy)]
pub enum AxiomPolicy<'a> {
    Kernel,
    Native(&'a [&'a str]),
}

impl AxiomPolicy<'static> {
    /// The policy of the selected proof mode: `Kernel` under kernel-only, else `Native` with
    /// [`NATIVE_KINDS`].
    pub fn configured() -> Self {
        if kernel_only() {
            Self::Kernel
        } else {
            Self::Native(&NATIVE_KINDS)
        }
    }
}

impl AxiomPolicy<'_> {
    pub fn unexpected(self, axioms: &[String]) -> Vec<String> {
        axioms
            .iter()
            .filter(|name| {
                let name = name.as_str();
                if STANDARD_AXIOMS.contains(&name) {
                    return false;
                }
                let Self::Native(kinds) = self else {
                    return true;
                };
                !matches!(name, "Lean.ofReduceBool" | "Lean.trustCompiler")
                    && !kinds.iter().any(|kind| native_axiom(name, kind))
            })
            .cloned()
            .collect()
    }

    pub fn accepts(self, axioms: &[String]) -> bool {
        self.unexpected(axioms).is_empty()
    }
}

fn native_axiom(name: &str, kind: &str) -> bool {
    name.split_once(&format!("._native.{kind}.ax_"))
        .is_some_and(|(prefix, suffix)| {
            !prefix.is_empty()
                && prefix
                    .chars()
                    .all(|c| c.is_alphanumeric() || "_.'".contains(c))
                && suffix.split_once('_').is_some_and(|(n, m)| {
                    [n, m]
                        .iter()
                        .all(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
                })
        })
}

/// The exact theorem and the evidence policy for a proof claim.
pub struct Evidence<'a> {
    pub theorem: &'a str,
    pub policy: AxiomPolicy<'a>,
}

impl Evidence<'_> {
    pub fn module(&self, body: &str) -> String {
        format!("import Lean\n{body}\n{}", axiom_command(self.theorem))
    }

    pub fn report(&self, run: &Run) -> Option<Vec<String>> {
        reported_axioms(run.stdout(), self.theorem)
    }

    pub fn accepts(&self, run: &Run, report: Option<&[String]>) -> bool {
        run.success() && report.is_some_and(|axioms| self.policy.accepts(axioms))
    }
}

/// Check a generated module and return the named theorem's audited axioms, accepted by the
/// selected proof mode ([`AxiomPolicy::configured`]).
pub fn run_lean(lean_dir: &Path, module_text: &str, theorem: &str) -> Result<Vec<String>, String> {
    run_lean_with_limits(lean_dir, module_text, theorem, Limits::default())
}

pub fn run_lean_with_limits(
    lean_dir: &Path,
    module_text: &str,
    theorem: &str,
    limits: Limits<'_>,
) -> Result<Vec<String>, String> {
    run_lean_with_imports(lean_dir, module_text, theorem, limits, None)
}

/// Audit a theorem using a private directory of trusted compiled dependencies.
pub fn run_lean_with_imports(
    lean_dir: &Path,
    module_text: &str,
    theorem: &str,
    limits: Limits<'_>,
    imports: Option<&Path>,
) -> Result<Vec<String>, String> {
    let evidence = Evidence {
        theorem,
        policy: AxiomPolicy::configured(),
    };
    let job = run_module_with_limits(lean_dir, &evidence.module(module_text), limits, imports)?;
    let axioms = evidence
        .report(&job)
        .ok_or_else(|| format!("no valid axiom report for {theorem}"))?;
    if !evidence.policy.accepts(&axioms) {
        return Err(format!(
            "axioms not accepted{}: {}",
            if kernel_only() { " (kernel-only)" } else { "" },
            evidence.policy.unexpected(&axioms).join(", ")
        ));
    }
    Ok(axioms)
}

pub fn run_module(lean_dir: &Path, source: &str) -> Result<Run, String> {
    run_module_with_limits(lean_dir, source, Limits::default(), None)
}

pub fn run_module_with_limits(
    lean_dir: &Path,
    source: &str,
    limits: Limits<'_>,
    imports: Option<&Path>,
) -> Result<Run, String> {
    let temp = lean_runtime::workspace("nocompiler-proof-", None)
        .map_err(|e| format!("Lean workspace: {e}"))?;
    let file = temp.path().join("Proof.lean");
    std::fs::write(&file, source).map_err(|e| format!("{}: {e}", file.display()))?;
    let job = lean_runtime::run_with(
        lean_dir,
        &file,
        Mode::Env,
        limits,
        &lean_runtime::Extra {
            lean_path: imports.map(Path::to_owned),
            ..Default::default()
        },
    );
    if !job.success() {
        let diagnostic = job.diagnostic();
        return Err(if diagnostic.is_empty() {
            format!("lean failed (exit {})", job.rc)
        } else {
            diagnostic.to_owned()
        });
    }
    Ok(job)
}

/// Only the standard axioms (what kernel-only accepts; see [`accepted`] for the selected mode).
pub fn standard(axioms: &[String]) -> bool {
    AxiomPolicy::Kernel.accepts(axioms)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn v(xs: &[&str]) -> Vec<String> {
        xs.iter().map(|x| x.to_string()).collect()
    }

    #[test]
    fn modes_accept_and_refuse() {
        let native = AxiomPolicy::Native(&NATIVE_KINDS);
        let ok = v(&[
            "propext",
            "Lean.ofReduceBool",
            "Lean.trustCompiler",
            "M.rel_ok._native.native_decide.ax_1_3",
            "M.q._native.bv_decide.ax_2_1",
        ]);
        assert!(native.accepts(&ok));
        assert_eq!(AxiomPolicy::Kernel.unexpected(&ok), ok[1..].to_vec());
        assert_eq!(extra_axioms(&ok), ok[1..].to_vec());
        for bad in [
            "sorryAx",
            "My.axiom",
            "M._native.other.ax_1_1",
            "._native.bv_decide.ax_1_1",
        ] {
            assert!(!native.accepts(&v(&[bad])), "{bad}");
            assert!(!AxiomPolicy::Kernel.accepts(&v(&[bad])), "{bad}");
        }
        assert!(AxiomPolicy::Kernel.accepts(&v(&STANDARD_AXIOMS)));
    }

    #[test]
    fn kernel_only_flag_is_taken() {
        let args = take_kernel_only_flag(vec!["prove".to_string(), "x".into()]);
        assert_eq!(args, ["prove", "x"]);
    }
}
