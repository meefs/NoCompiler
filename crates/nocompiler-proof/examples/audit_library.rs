//! Audit a built AArch64 library whose contracts live alongside its proofs.
//! Unlike a standalone submitted proof there is no external expected statement.
//! The audit still scans the entire library and replays its native equations.
use nocompiler_proof::{
    audit::{AuditSpec, run_audit},
    axioms::{AXIOM_REPORT, AxiomPolicy, axiom_command, parse_axiom_report},
    lean_runtime::{self, Limits, Mode},
};
use std::path::Path;

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let root = args.next().ok_or("expected module and theorem names")?;
    let names: Vec<_> = args.collect();
    if names.is_empty() || names.iter().any(|s| !valid_name(s)) || !valid_name(&root) {
        return Err("expected simple qualified Lean names".into());
    }
    let lean = Path::new("lean");
    let policy = AxiomPolicy::configured();
    let spec = AuditSpec {
        imports: vec![root.clone()],
        // Include the pinned Arm64 semantics imported by the machine model.
        trusted: vec!["NoCompiler.ISA.AArch64.Model.Machine".into()],
        untrusted: vec![root.clone()],
        ..AuditSpec::default()
    };
    run_audit(lean, &spec, policy).verdict?;

    let dir = lean_runtime::workspace("library-audit-", None).map_err(|e| e.to_string())?;
    let file = dir.path().join("Dependencies.lean");
    let mut source = format!("import Lean\nimport {root}\n");
    for name in &names {
        source.push_str(&axiom_command(name));
    }
    std::fs::write(&file, source).map_err(|e| e.to_string())?;
    let run = lean_runtime::run(
        lean,
        &file,
        Mode::Env,
        Limits {
            wall_secs: Some(600),
            memory: Some("8G"),
            ..Limits::default()
        },
    );
    if !run.success() {
        return Err(run.diagnostic().into());
    }
    let mut reports = run
        .stdout()
        .lines()
        .filter_map(|l| l.strip_prefix(AXIOM_REPORT));
    for name in &names {
        let axioms = reports
            .next()
            .and_then(|r| parse_axiom_report(r, name))
            .ok_or_else(|| format!("missing or mismatched report for {name}"))?;
        let bad = policy.unexpected(&axioms);
        if !bad.is_empty() {
            return Err(format!("{name} depends on {bad:?}"));
        }
        println!("{name}: {axioms:?}");
    }
    if reports.next().is_some() {
        return Err("unexpected extra axiom report".into());
    }
    Ok(())
}

fn valid_name(name: &str) -> bool {
    name.split('.').all(|part| {
        let mut chars = part.chars();
        chars
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
            && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
    })
}
