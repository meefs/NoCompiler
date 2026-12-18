//! The trusted audit of a built proof artifact (`audit.lean.in`).
//!
//! A proof is accepted only when a fresh Lean process that imports nothing but `Lean` loads the
//! artifact's modules as a value and reports, exactly once:
//! - the expected theorem, a theorem, in the expected module;
//! - its transitive axioms, which the [`AxiomPolicy`] accepts (no `sorryAx`, no user axiom, and
//!   in kernel mode no native axiom);
//! - no statement dependency on an untrusted (hand-written) module;
//! - no elaboration-changing declaration (syntax, macro, elaborator, instance, alias,
//!   initializer) in an untrusted module, so the generated statement means what it says.
//!
//! Every failure, including a missing or duplicated report, is "not established": the audit
//! fails closed.

use std::path::Path;

use serde_json::Value;

use crate::axioms::AxiomPolicy;
use crate::lean_runtime::{self, Limits, Mode};

const AUDIT_REPORT: &str = "NOCOMPILER_AUDIT ";

/// What to audit.
#[derive(Clone, Debug, Default)]
pub struct AuditSpec {
    /// The modules to load (the artifact's root module, and the untrusted ones).
    pub imports: Vec<String>,
    /// Modules whose import closure is trusted (the library modules the generated files import,
    /// and generated modules elaborated before any untrusted import). `Init` and `Lean` always are.
    pub trusted: Vec<String>,
    /// Hand-written (user-chosen) modules: their import closure minus the trusted one is linted.
    pub untrusted: Vec<String>,
    /// The expected theorem (fully qualified) and its module; `None` lints only.
    pub theorem: Option<(String, String)>,
    /// A generated constant (`def expected : Prop := …`, in a trusted module) whose value the
    /// theorem must state, up to kernel definitional equality.
    pub expected: Option<String>,
}

/// The parsed audit report.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AuditReport {
    pub theorem: Option<String>,
    pub found: bool,
    pub is_theorem: bool,
    pub module: Option<String>,
    pub expected_module: Option<String>,
    pub axioms: Option<Vec<String>>,
    pub statement_deps: Vec<String>,
    pub untrusted_modules: Vec<String>,
    pub violations: Vec<String>,
    /// With [`AuditSpec::expected`]: the theorem states it.
    pub statement_matches: Option<bool>,
}

fn ident(name: &str) -> Result<String, String> {
    let ok = !name.is_empty()
        && name.split('.').all(|part| {
            let mut cs = part.chars();
            cs.next()
                .is_some_and(|c| c.is_alphabetic() || c == '_' || c == '«')
                && part
                    .chars()
                    .all(|c| c.is_alphanumeric() || "_'!?«»".contains(c))
        });
    if ok {
        Ok(format!("`{name}"))
    } else {
        Err(format!("invalid Lean name {name:?}"))
    }
}

fn names(xs: &[String]) -> Result<String, String> {
    Ok(xs
        .iter()
        .map(|x| ident(x))
        .collect::<Result<Vec<_>, _>>()?
        .join(", "))
}

/// The audit's Lean source.
pub fn audit_source(spec: &AuditSpec) -> Result<String, String> {
    source_with_policy(spec, AxiomPolicy::Kernel)
}

fn source_with_policy(spec: &AuditSpec, policy: AxiomPolicy<'_>) -> Result<String, String> {
    if spec.imports.is_empty() {
        return Err("audit: nothing to import".into());
    }
    let trusted = names(&spec.trusted)?;
    let (module, theorem) = match &spec.theorem {
        Some((thm, module)) => (
            format!("some {}", ident(module)?),
            format!("some {}", ident(thm)?),
        ),
        None => ("none".into(), "none".into()),
    };
    let vars = [
        (
            "TRUSTED",
            if trusted.is_empty() {
                String::new()
            } else {
                format!(", {trusted}")
            },
        ),
        ("UNTRUSTED", names(&spec.untrusted)?),
        (
            "NATIVE",
            matches!(policy, AxiomPolicy::Native(_)).to_string(),
        ),
        ("MODULE", module),
        ("THEOREM", theorem),
        ("IMPORTS", names(&spec.imports)?),
        (
            "EXPECTED",
            match &spec.expected {
                Some(e) => format!("some {}", ident(e)?),
                None => "none".into(),
            },
        ),
    ];
    let mut out = include_str!("audit.lean.in").to_owned();
    for (k, v) in vars {
        out = out.replace(&format!("@{k}@"), &v);
    }
    Ok(out)
}

/// Read exactly one audit report.
pub fn parse_audit(stdout: &str) -> Option<AuditReport> {
    let mut reports = stdout
        .lines()
        .filter_map(|line| line.strip_prefix(AUDIT_REPORT));
    let report = reports.next()?;
    if reports.next().is_some() {
        return None;
    }
    let v: Value = serde_json::from_str(report).ok()?;
    let strs = |key: &str| -> Option<Vec<String>> {
        v.get(key)?
            .as_array()?
            .iter()
            .map(|x| x.as_str().map(str::to_owned))
            .collect()
    };
    Some(AuditReport {
        theorem: v.get("theorem").and_then(Value::as_str).map(str::to_owned),
        found: v.get("found").and_then(Value::as_bool) == Some(true),
        is_theorem: v.get("is_theorem").and_then(Value::as_bool) == Some(true),
        module: v.get("module").and_then(Value::as_str).map(str::to_owned),
        expected_module: v
            .get("expected_module")
            .and_then(Value::as_str)
            .map(str::to_owned),
        axioms: strs("axioms"),
        statement_deps: strs("statement_deps").unwrap_or_default(),
        untrusted_modules: strs("untrusted_modules")?,
        statement_matches: v.get("statement_matches").and_then(Value::as_bool),
        violations: v
            .get("violations")?
            .as_array()?
            .iter()
            .map(|x| x.to_string())
            .collect(),
    })
}

impl AuditReport {
    /// The verdict under `policy` for the audited `spec`: `Ok(axioms)` only when every check
    /// passes.
    pub fn verdict(
        &self,
        spec: &AuditSpec,
        policy: AxiomPolicy<'_>,
    ) -> Result<Vec<String>, String> {
        if self
            .violations
            .iter()
            .any(|v| v.contains("invalid_native_axiom"))
        {
            return Err(format!(
                "native axiom validation failed: {}",
                self.violations.join("; ")
            ));
        }
        if !self.violations.is_empty() {
            return Err(format!(
                "untrusted module changes elaboration (syntax/macro/elaborator/instance/alias/initializer): {}",
                self.violations.join("; ")
            ));
        }
        let Some((thm, module)) = &spec.theorem else {
            return Ok(vec![]);
        };
        if self.theorem.as_deref() != Some(thm.as_str()) {
            return Err(format!("audit report for another theorem (expected {thm})"));
        }
        if !self.found {
            return Err(format!("theorem {thm} not found"));
        }
        if !self.is_theorem {
            return Err(format!("{thm} is not a theorem"));
        }
        if self.module.as_deref() != Some(module.as_str()) {
            return Err(format!(
                "{thm} is declared in {:?}, expected {module}",
                self.module
            ));
        }
        if let Some(e) = &spec.expected
            && self.statement_matches != Some(true)
        {
            return Err(format!("{thm} does not state the expected statement {e}"));
        }
        if !self.statement_deps.is_empty() {
            return Err(format!(
                "the statement of {thm} depends on untrusted declarations: {}",
                self.statement_deps.join(", ")
            ));
        }
        let Some(axioms) = &self.axioms else {
            return Err(format!("no axiom report for {thm}"));
        };
        let bad = policy.unexpected(axioms);
        if !bad.is_empty() {
            return Err(format!(
                "{thm} depends on nonstandard axioms: {}",
                bad.join(", ")
            ));
        }
        Ok(axioms.clone())
    }
}

/// The audit's outcome: the report (when one was read) and the verdict.
pub struct Audit {
    pub report: Option<AuditReport>,
    pub verdict: Result<Vec<String>, String>,
}

/// Run the audit in `lean_dir` (built modules; `lake env lean`).
pub fn run_audit(lean_dir: &Path, spec: &AuditSpec, policy: AxiomPolicy<'_>) -> Audit {
    run_audit_with(lean_dir, spec, policy, None)
}

/// [`run_audit`], with `lean_path` searched for modules too (oleans built outside the project).
pub fn run_audit_with(
    lean_dir: &Path,
    spec: &AuditSpec,
    policy: AxiomPolicy<'_>,
    lean_path: Option<&Path>,
) -> Audit {
    let fail = |e: String| Audit {
        report: None,
        verdict: Err(e),
    };
    let source = match source_with_policy(spec, policy) {
        Ok(s) => s,
        Err(e) => return fail(e),
    };
    let temp = match lean_runtime::workspace("nocompiler-audit-", None) {
        Ok(t) => t,
        Err(e) => return fail(format!("audit workspace: {e}")),
    };
    let file = temp.path().join("Audit.lean");
    if let Err(e) = std::fs::write(&file, source) {
        return fail(format!("{}: {e}", file.display()));
    }
    let run = lean_runtime::run_with(
        lean_dir,
        &file,
        Mode::Env,
        Limits {
            wall_secs: Some(3600),
            memory: Some("8G"),
            ..Limits::default()
        },
        &lean_runtime::Extra {
            lean_args: vec![],
            lean_path: lean_path.map(Path::to_path_buf),
        },
    );
    if !run.success() {
        return fail(format!("audit failed: {}", run.diagnostic()));
    }
    match parse_audit(run.stdout()) {
        Some(report) => {
            let verdict = report.verdict(spec, policy);
            Audit {
                report: Some(report),
                verdict,
            }
        }
        None => fail("no unique audit report".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn spec() -> AuditSpec {
        AuditSpec {
            imports: vec!["Tests.Generated.X.Main".into()],
            trusted: vec!["NoCompiler.Deployment.Analysis.Address.RV64.Miss".into()],
            untrusted: vec!["Hand.Proof".into()],
            theorem: Some((
                "Tests.Generated.X.Main.l4_contracts".into(),
                "Tests.Generated.X.Main".into(),
            )),
            expected: None,
        }
    }

    fn line(axioms: &str, deps: &str, violations: &str) -> String {
        format!(
            r#"NOCOMPILER_AUDIT {{"theorem":"Tests.Generated.X.Main.l4_contracts","found":true,"is_theorem":true,"module":"Tests.Generated.X.Main","expected_module":"Tests.Generated.X.Main","axioms":[{axioms}],"statement_deps":[{deps}],"untrusted_modules":["Hand.Proof"],"violations":[{violations}]}}"#
        )
    }

    const STD: &str = r#""propext","Classical.choice","Quot.sound""#;

    #[test]
    fn source_fills_every_placeholder() {
        let s = audit_source(&spec()).unwrap();
        assert!(!s.contains("@TRUSTED@") && !s.contains("@THEOREM@") && !s.contains("@IMPORTS@"));
        assert!(s.contains("some `Tests.Generated.X.Main.l4_contracts"));
        assert!(
            audit_source(&AuditSpec {
                imports: vec!["Bad Name".into()],
                ..spec()
            })
            .is_err()
        );
    }

    #[test]
    fn accepts_only_clean_standard_reports() {
        let s = spec();
        let ok = parse_audit(&line(STD, "", "")).unwrap();
        assert!(ok.verdict(&s, AxiomPolicy::Kernel).is_ok());
        // sorry, a custom axiom, a native axiom in kernel mode
        for ax in [
            r#""sorryAx""#,
            r#""Hand.Proof.myAx""#,
            r#""Lean.ofReduceBool""#,
        ] {
            let r = parse_audit(&line(&format!("{STD},{ax}"), "", "")).unwrap();
            assert!(r.verdict(&s, AxiomPolicy::Kernel).is_err(), "{ax}");
        }
        // a statement depending on the hand module
        let r = parse_audit(&line(STD, r#""Hand.Proof.evil""#, "")).unwrap();
        assert!(r.verdict(&s, AxiomPolicy::Kernel).is_err());
        // a macro in the hand module
        let r = parse_audit(&line(
            STD,
            "",
            r#"{"module":"Hand.Proof","extension":"Lean.Elab.macroAttribute","entries":1}"#,
        ))
        .unwrap();
        assert!(r.verdict(&s, AxiomPolicy::Kernel).is_err());
    }

    #[test]
    fn missing_or_duplicate_reports_fail_closed() {
        let s = spec();
        assert!(parse_audit("").is_none());
        let l = line(STD, "", "");
        assert!(parse_audit(&format!("{l}\n{l}")).is_none());
        assert!(parse_audit("NOCOMPILER_AUDIT {").is_none());
        // no axioms field
        let r = parse_audit(
            r#"NOCOMPILER_AUDIT {"theorem":"Tests.Generated.X.Main.l4_contracts","found":true,"is_theorem":true,"module":"Tests.Generated.X.Main","untrusted_modules":[],"violations":[]}"#,
        )
        .unwrap();
        assert!(r.verdict(&s, AxiomPolicy::Kernel).is_err());
        // another theorem, another module, not found
        let other = l.replace(
            r#""theorem":"Tests.Generated.X.Main.l4_contracts""#,
            r#""theorem":"Hand.Proof.l4_contracts""#,
        );
        assert!(
            parse_audit(&other)
                .unwrap()
                .verdict(&s, AxiomPolicy::Kernel)
                .is_err()
        );
        let moved = l.replace(
            r#""module":"Tests.Generated.X.Main","expected"#,
            r#""module":"Hand.Proof","expected"#,
        );
        assert!(
            parse_audit(&moved)
                .unwrap()
                .verdict(&s, AxiomPolicy::Kernel)
                .is_err()
        );
        let missing = l.replace(r#""found":true"#, r#""found":false"#);
        assert!(
            parse_audit(&missing)
                .unwrap()
                .verdict(&s, AxiomPolicy::Kernel)
                .is_err()
        );
    }
}
