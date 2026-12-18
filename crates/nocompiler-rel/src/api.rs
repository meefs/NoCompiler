//! Library entries for the `proof` commands (the CLI calls these, with
//! `nocompiler_proof::check` for `proof check`).
//!
//! - [`export`]: `proof export ORIG.elf:FUNC CAND.s`: the region's Lean definitions and the
//!   region equivalence a hand-written proof must give, whatever the checkers say.
//! - [`expected_for`]: the statement `proof check FILE --theorem T --for ORIG.elf:FUNC CAND.s`
//!   binds the theorem to (the same obligation, over a fresh export).
//! - [`VerifyArgs`], [`VerificationMode`], [`ReplacementOptions`]: the options of an `equiv`
//!   verification run, for callers that build one.

use std::path::{Path, PathBuf};

/// The verification options `nocompiler proof` builds (the rest of the crate is internal).
pub use crate::equivalence::{ReplacementOptions, VerificationMode, VerifyArgs};

use nocompiler_proof::artifact::Artifact;
use nocompiler_proof::check::ExpectedStatement;
use nocompiler_proof::report::{Guarantees, Property, Scope};
use serde_json::Value;

#[derive(Clone, Debug)]
pub struct ExportRequest {
    /// The original static RV64 ELF.
    pub elf: PathBuf,
    /// The replaced function (a `.symtab` symbol) or `START:END` (hex, END exclusive).
    pub func: String,
    /// The candidate (typed assembly, `CAND.s[:FUNCTION]`). Without one: not supported yet
    /// (the memory-safety export needs the function's typed source).
    pub candidate: Option<PathBuf>,
    /// The Lean project (a `lean_lib` of it covers `module_root`).
    pub lean_dir: PathBuf,
    /// The module root of the generated modules; empty: `Generated`.
    pub module_root: String,
    /// The instance name (`<ROOT>.<NAME>`); empty: derived from the ELF and the function.
    pub name: String,
    pub overwrite: bool,
}

fn instance_name(req: &ExportRequest) -> String {
    if !req.name.is_empty() {
        return req.name.clone();
    }
    let func = (!req.func.contains(':')).then_some(req.func.as_str());
    crate::equivalence::l4_name(&req.elf.display().to_string(), func.or(Some("Region")))
}

/// `proof export`: writes `<ROOT>.<NAME>.{Region, Obligation}` and returns the report (modules,
/// `obligation` constant, `statement`, `remaining_obligations`, `artifacts`, the checkers'
/// verdict for information only).
pub fn export(req: &ExportRequest) -> Result<Value, String> {
    let Some(cand) = &req.candidate else {
        return Err(
            "proof export without a candidate is not supported yet (give CAND.s; the \
             memory-safety export is `safe check FILE.s --export-lean`)"
                .into(),
        );
    };
    let args = crate::deployment::replacement::generate::L4Args {
        region: format!("{}:{}", req.elf.display(), req.func),
        cand: cand.display().to_string(),
        name: instance_name(req),
        module_root: req.module_root.clone(),
        lean: req.lean_dir.clone(),
        overwrite: req.overwrite,
        export_only: true,
        ..Default::default()
    };
    args.generate()
}

/// `nocompiler proof export ORIG.elf[:FUNC] [CAND.s] -o OUT.lean`.
#[derive(Clone, Debug)]
pub struct ExportFileRequest {
    /// `ORIG.elf:FUNC` or `ORIG.elf:START:END` (RV64, static).
    pub target: String,
    /// The candidate (typed assembly, `CAND.s[:FUNCTION]`); without one, the region's code,
    /// domain and binding only.
    pub candidate: Option<PathBuf>,
    /// The Lean file to write.
    pub out: PathBuf,
    /// Its namespace (default: from the file's stem).
    pub namespace: Option<String>,
    /// The Lean project the checkers use.
    pub lean_dir: PathBuf,
    /// Work directory for the checkers' artifacts.
    pub keep: Option<PathBuf>,
}

/// `nocompiler proof export`: one Lean file of definitions and the ELF binding
/// (`generate/export.rs`), whatever the checkers say; the report names its constants.
pub fn export_file(req: &ExportFileRequest) -> Result<Value, String> {
    use crate::deployment::replacement::generate::export;
    let ns = match &req.namespace {
        Some(n) => {
            export::check_namespace(n)?;
            n.clone()
        }
        None => export::default_namespace(&req.out)?,
    };
    let Some(cand) = &req.candidate else {
        return export::export_code(&req.target, &req.out, Some(&ns));
    };
    let args = crate::deployment::replacement::generate::L4Args {
        region: req.target.clone(),
        cand: cand.display().to_string(),
        name: "Export".into(),
        lean: req.lean_dir.clone(),
        keep: req.keep.clone(),
        export_only: true,
        export_file: Some(req.out.clone()),
        export_ns: ns,
        ..Default::default()
    };
    args.generate()
}

/// The statement for `proof check … --for ORIG.elf:FUNC CAND.s`: exports the instance (as
/// [`export`], name `Check<…>`, overwriting) and states its region obligation.
pub fn expected_for(
    elf: &Path,
    func: &str,
    candidate: Option<&Path>,
    lean_dir: &Path,
    module_root: &str,
) -> Result<ExpectedStatement, String> {
    let req = ExportRequest {
        elf: elf.to_path_buf(),
        func: func.to_owned(),
        candidate: candidate.map(Path::to_path_buf),
        lean_dir: lean_dir.to_path_buf(),
        module_root: module_root.to_owned(),
        name: String::new(),
        overwrite: true,
    };
    let name = format!("Check{}", instance_name(&req));
    let report = export(&ExportRequest {
        name: name.clone(),
        ..req
    })?;
    let s = |k: &str| {
        report[k]
            .as_str()
            .map(str::to_owned)
            .ok_or_else(|| format!("export report: no {k}"))
    };
    let mut artifacts = vec![Artifact::read("original_elf", elf)?];
    if let Some(c) = candidate {
        let path = c
            .display()
            .to_string()
            .rsplit_once(':')
            .filter(|(p, _)| Path::new(p).is_file())
            .map_or(c.to_path_buf(), |(p, _)| PathBuf::from(p));
        artifacts.push(Artifact::read("candidate", &path)?);
    }
    Ok(ExpectedStatement {
        imports: vec![
            format!(
                "{}.{name}.Region",
                if module_root.is_empty() {
                    crate::deployment::replacement::generate::DEFAULT_MODULE_ROOT
                } else {
                    module_root
                }
            ),
            "NoCompiler.Deployment.Analysis.Liveness.RV64.Dead".into(),
        ],
        definitions: s("opens")?,
        statement: s("statement")?,
        artifacts,
        property: Property::Equivalence,
        scope: Scope::Region,
        target: Some("riscv64".into()),
        guarantees: Guarantees {
            memory_safety: false,
            termination: false,
            functional_refinement: true,
        },
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn export_needs_a_candidate() {
        let e = export(&ExportRequest {
            elf: "x.elf".into(),
            func: "f".into(),
            candidate: None,
            lean_dir: "lean".into(),
            module_root: String::new(),
            name: String::new(),
            overwrite: false,
        })
        .unwrap_err();
        assert!(e.contains("not supported yet"), "{e}");
    }

    #[test]
    fn obligation_statement_names_the_instance() {
        let s = crate::deployment::replacement::generate::region_obligation("10, 1, 2");
        assert!(
            s.contains("RegionEqV codeL codeR (regionDL fnL []) fnL.entry (sigPreRdV fnL fnR T)")
        );
        assert!(s.contains("(obsOf [10, 1, 2])"));
        assert!(
            crate::deployment::replacement::generate::obligation_opens("Tests.Generated.X")
                .ends_with("open Tests.Generated.X.R")
        );
    }
}

pub mod reuse;
