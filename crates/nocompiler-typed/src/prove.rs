//! `--prove`: compile the generated Lean module for the linked image
//! with the repository's Lean checker, and read the axioms its theorem depends on. The ledger
//! records `proved` only when this succeeds with the axioms the proof mode accepts (ledger.rs `Proof`;
//! docs/trust.md "Proof modes": native by default, `--kernel-only` the standard axioms only).

use nocompiler_proof::axioms::{
    AXIOM_REPORT, accepted, axiom_command, parse_axiom_report, run_module_with_limits,
};
use nocompiler_proof::lean_runtime::Limits;
use std::path::Path;

/// The certificate path (docs/implementation/typed.md "Certificates"): the exported module's record and
/// `def code` (cut before its search-mode theorems) go through compiled Lean evaluation.
/// This records the search's certificates and writes the
/// program's theorem D with one kernel theorem per point (`prog_meets`, in the root namespace).
/// Returns that module's text. The certificates are hints: the kernel re-checks every one.
pub fn certify(lean_dir: &Path, module_text: &str, module: &str) -> Result<String, String> {
    certify_with_limits(lean_dir, module_text, module, Limits::default())
}

pub(crate) fn certify_with_limits(
    lean_dir: &Path,
    module_text: &str,
    module: &str,
    limits: Limits<'_>,
) -> Result<String, String> {
    crate::certgen::generate_with_limits(lean_dir, &rv64_cert_input(module_text, module)?, limits)
}

struct PartialLeaf {
    theorem: String,
    expected_type: String,
    body: String,
}

impl PartialLeaf {
    fn new(module: &str, id: &str, certs: bool, body: String) -> Self {
        let prefix = if certs {
            String::new()
        } else {
            format!("{module}.")
        };
        let record = format!("{module}.fn_{id}");
        Self {
            theorem: format!("{prefix}meets_{id}"),
            expected_type: format!(
                "(T : NoCompiler.Typed.TokEnv) → NoCompiler.ISA.RV64.Typed.MeetsP {module}.code \
                 [({record}.entry, 4 * {record}.size)] {record}.entry T {module}.sig_{id}"
            ),
            body,
        }
    }

    fn audit_command(&self) -> String {
        let Self {
            theorem,
            expected_type,
            ..
        } = self;
        format!(
            r#"
run_cmd Lean.Elab.Command.liftTermElabM do
  let name := `{theorem}
  let info ← Lean.getConstInfo name
  let expected ← Lean.Elab.Term.elabTerm (← `({expected_type})) none
  unless ← Lean.Meta.isDefEq info.type expected do
    throwError "unexpected type for {{name}}"
{}"#,
            axiom_command(theorem)
        )
    }
}

pub(crate) struct AuditedLeaf {
    pub path: String,
    pub theorem: String,
    pub axioms: Vec<String>,
}

type AxiomAudit = Result<Vec<String>, String>;

pub(crate) struct PartialProofModule {
    shared: String,
    end: String,
    leaves: Vec<(String, PartialLeaf)>,
    pub text: String,
}

impl PartialProofModule {
    pub(crate) fn prepare(
        lean_dir: &Path,
        text: String,
        module: &str,
        ids: impl IntoIterator<Item = String>,
        certs: bool,
        limits: Limits<'_>,
    ) -> Result<Self, String> {
        use crate::rv64::export::{write_partial_leaf, write_search_check};
        let (shared, end, leaves, text) = if certs {
            let input = rv64_cert_input(&text, module)?;
            let crate::certgen::Rv64Certificates { shared, checks } =
                crate::certgen::generate_rv64(lean_dir, &input, limits)?;
            let mut text = shared.clone();
            let leaves = checks
                .into_iter()
                .map(|(id, mut body)| {
                    write_partial_leaf(&mut body, &id, &format!("fnc_{id}"));
                    text.push_str(&body);
                    let leaf = PartialLeaf::new(module, &id, certs, body);
                    (id, leaf)
                })
                .collect();
            (shared, String::new(), leaves, text)
        } else {
            let shared = rv64_shared(&text)?.to_owned();
            let leaves = ids
                .into_iter()
                .map(|id| {
                    let mut body = String::new();
                    write_search_check(&mut body, &id);
                    write_partial_leaf(&mut body, &id, &format!("fn_{id}"));
                    let leaf = PartialLeaf::new(module, &id, certs, body);
                    (id, leaf)
                })
                .collect();
            (shared, format!("end {module}\n"), leaves, text)
        };
        Ok(Self {
            shared,
            end,
            leaves,
            text,
        })
    }

    pub(crate) fn audit(
        &self,
        lean_dir: &Path,
        path: &str,
        limits: Limits<'_>,
    ) -> std::collections::BTreeMap<String, Result<AuditedLeaf, String>> {
        let leaves: Vec<_> = self.leaves.iter().map(|(_, leaf)| leaf).collect();
        // A failed process's reports are discarded. The independent jobs contain only the
        // shared definitions and the requested leaf's proof, including its certificates.
        let batch = audit_partial_job(lean_dir, &self.text, &leaves, limits);
        self.leaves
            .iter()
            .enumerate()
            .map(|(index, (id, leaf))| {
                let result = match &batch {
                    Ok(results) => results[index].clone().map(|ax| (path.to_owned(), ax)),
                    Err(error) if leaves.len() == 1 => Err(error.clone()),
                    Err(_) => {
                        let body = format!("{}{}{}", self.shared, leaf.body, self.end);
                        audit_partial_job(lean_dir, &body, &[leaf], limits).and_then(
                            |mut results| {
                                let axioms = results.remove(0)?;
                                let standalone = format!("{path}.leaf-{index}.lean");
                                std::fs::write(&standalone, body)
                                    .map_err(|e| format!("{standalone}: {e}"))?;
                                Ok((standalone, axioms))
                            },
                        )
                    }
                };
                let theorem = &leaf.theorem;
                (
                    id.clone(),
                    result
                        .map(|(path, axioms)| AuditedLeaf {
                            path,
                            theorem: theorem.clone(),
                            axioms,
                        })
                        .map_err(|e| format!("{theorem}: {e}")),
                )
            })
            .collect()
    }
}

fn audit_partial_job(
    lean_dir: &Path,
    body: &str,
    leaves: &[&PartialLeaf],
    limits: Limits<'_>,
) -> Result<Vec<AxiomAudit>, String> {
    let mut source = format!("import Lean\n{body}\n");
    for leaf in leaves {
        source.push_str(&leaf.audit_command());
    }
    let job = run_module_with_limits(lean_dir, &source, limits, None)?;
    let reports: Vec<_> = job
        .stdout()
        .lines()
        .filter_map(|line| line.strip_prefix(AXIOM_REPORT))
        .collect();
    if reports.len() != leaves.len() {
        return Err("incomplete partial theorem audit".into());
    }
    reports
        .into_iter()
        .zip(leaves)
        .map(|(report, leaf)| {
            let axioms = parse_axiom_report(report, &leaf.theorem)
                .ok_or_else(|| format!("no valid axiom report for {}", leaf.theorem))?;
            Ok(if accepted(&axioms) {
                Ok(axioms)
            } else {
                Err(format!("axioms not accepted {}", axioms.join(", ")))
            })
        })
        .collect()
}

fn rv64_shared(module_text: &str) -> Result<&str, String> {
    module_text
        .split_once(crate::rv64::export::SEARCH_CHECK_START)
        .map(|(shared, _)| shared)
        .ok_or_else(|| {
            "no per-function theorems in the module (needs --image and the linked code)".into()
        })
}

fn rv64_cert_input(module_text: &str, module: &str) -> Result<String, String> {
    let shared = rv64_shared(module_text)?;
    Ok(format!(
        "{shared}end {module}\n\nopen {module}\nopen NoCompiler NoCompiler.ISA.RV64 NoCompiler.Typed NoCompiler.ISA.RV64.Typed\nopen NoCompiler.Logic\n"
    ))
}

/// `certify` for an AArch64 record (`a64::export::to_lean` without theorems): the module
/// closed and reopened at the root, then `certgen::generate_a64`.
pub fn certify_a64(lean_dir: &Path, module_text: &str, module: &str) -> Result<String, String> {
    certify_a64_with_limits(lean_dir, module_text, module, Limits::default())
}

pub(crate) fn certify_a64_with_limits(
    lean_dir: &Path,
    module_text: &str,
    module: &str,
    limits: Limits<'_>,
) -> Result<String, String> {
    let end = format!("end {module}");
    let body = module_text
        .rfind(&end)
        .map(|i| &module_text[..i])
        .ok_or("no end of the record's namespace")?;
    let input = format!(
        "{body}{end}\n\nopen {module}\nopen NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Typed\nopen NoCompiler.Typed (Sig TokEnv CertMode rangeAll_succ rangeAll_zero)\nopen NoCompiler.Logic (Constr)\n"
    );
    crate::certgen::generate_a64_with_limits(lean_dir, &input, limits)
}

/// Generate a Lean module with logged certificates and per-point kernel theorems.
pub fn certgen_text(lean_dir: &Path, input: &str) -> Result<String, String> {
    crate::certgen::generate(lean_dir, input)
}

#[cfg(test)]
mod partial_audit_tests {
    use super::*;

    #[test]
    fn partial_leaf_audit_rejects_wrong_types_and_sorry() {
        let lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
        if !lean
            .join(".lake/build/lib/lean/NoCompiler/ISA/RV64/Typed/Checker/Soundness/Prog.olean")
            .is_file()
        {
            assert!(
                std::env::var_os("NOCOMPILER_REQUIRE_SAFETY_ORACLES").is_none(),
                "missing built RV64 Lean checker in {}",
                lean.display()
            );
            eprintln!("SKIPPED: needs the built RV64 Lean checker");
            return;
        }
        let shared = r#"
import NoCompiler.ISA.RV64.Typed.Checker.Soundness.Prog
open NoCompiler NoCompiler.ISA.RV64 NoCompiler.Typed NoCompiler.ISA.RV64.Typed
namespace Audit
def code : Code := ⟨0x1000#64, #[0x00008067#32]⟩
def otherCode : Code := ⟨0x1000#64, #[0x0000006f#32]⟩
def sig_leaf : Sig := { params := [], inRegs := [], stack := 0, isPartial := true }
def otherSig : Sig := { sig_leaf with stack := 16 }
def fn_leaf : Fn := {
  sig := sig_leaf, entry := 0x1000, size := 1, regVar := [], types := [], fresh := 0
}
"#;
        let leaf = PartialLeaf::new("Audit", "leaf", false, String::new());
        let audit = |declaration: &str| {
            audit_partial_job(
                &lean,
                &format!("{shared}\n{declaration}\nend Audit"),
                &[&leaf],
                Limits::default(),
            )
        };
        let wrong_type = |declaration: &str| {
            let error = audit(declaration).unwrap_err();
            assert!(
                error.contains("unexpected type for Audit.meets_leaf"),
                "{error}"
            );
        };
        wrong_type("theorem meets_leaf : True := True.intro");
        for (expected, wrong) in [
            ("Audit.code", "Audit.otherCode"),
            ("4 * Audit.fn_leaf.size", "8"),
            ("] Audit.fn_leaf.entry", "] 0x1004"),
            ("Audit.sig_leaf", "Audit.otherSig"),
            ("ISA.RV64.Typed.MeetsP", "ISA.RV64.Typed.Meets"),
        ] {
            let statement = leaf.expected_type.replace(expected, wrong);
            assert_ne!(statement, leaf.expected_type);
            wrong_type(&format!("theorem meets_leaf : {statement} := by sorry"));
        }
        let results = audit(&format!(
            "theorem meets_leaf : {} := by sorry",
            leaf.expected_type
        ))
        .unwrap();
        let error = results[0].as_ref().unwrap_err();
        assert!(
            error.starts_with("axioms not accepted ") && error.contains("sorryAx"),
            "{error}"
        );
    }
}
