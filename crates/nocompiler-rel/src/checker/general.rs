//! Moved from `prove.rs` (section(s) of `nocompiler-rel prove`; move-only, P10).

#![allow(unused_imports)]

use crate::{checker::sigpre, isa::rv64::rules};
use nocompiler_proof::{
    axioms::{AxiomPolicy, Evidence},
    lean_runtime::{self, Completion, Limits, Mode, Run},
};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

#[allow(unused_imports)]
use crate::equivalence::*;

// ---------------------------------------------------------------------------------------------
// The general (path-based) checker: certificates with cut points (`NoCompiler.ISA.RV64.Rel.check`)

/// The certificate with its table entries as separate definitions `ref_i` (for kernel proofs).
pub(crate) fn split_table(cert: &str) -> Result<(String, Vec<String>), String> {
    let i = cert
        .find("table := [")
        .ok_or("no table in the certificate")?
        + "table := ".len();
    let c: Vec<char> = cert.chars().collect();
    // work on chars, but `i` is a byte index: convert
    let ci = cert[..i].chars().count();
    let (mut depth, mut j, mut start, mut ents) = (0i32, ci, None::<usize>, Vec::new());
    loop {
        let ch = *c.get(j).ok_or("unbalanced table")?;
        if ch == '(' || ch == '[' {
            depth += 1;
            if depth == 2 && ch == '(' {
                start = Some(j);
            }
        } else if ch == ')' || ch == ']' {
            depth -= 1;
            if depth == 1 && ch == ')' {
                if let Some(st) = start.take() {
                    ents.push(c[st..=j].iter().collect::<String>());
                }
            }
            if depth == 0 {
                break;
            }
        }
        j += 1;
    }
    let names: Vec<String> = (0..ents.len()).map(|k| format!("ref_{k}")).collect();
    let head: String = c[..ci].iter().collect();
    let tail: String = c[j + 1..].iter().collect();
    Ok((format!("{head}[{}]{tail}", names.join(", ")), ents))
}

/// The text between `REL cert ` and the line `REL end`.
pub(crate) fn rel_cert(out: &str) -> Option<String> {
    let i = out.lines().position(|l| l.starts_with("REL cert "))?;
    let lines: Vec<&str> = out.lines().collect();
    let mut s = lines[i]["REL cert ".len()..].to_string();
    for l in &lines[i + 1..] {
        if *l == "REL end" {
            return Some(s.trim().to_string());
        }
        s.push('\n');
        s.push_str(l);
    }
    None
}

pub(crate) fn rel_line<'a>(out: &'a str, key: &str) -> Option<&'a str> {
    out.lines()
        .find_map(|l| l.strip_prefix(&format!("REL {key} ")))
}

/// A goal of the path checker: its name, literals (Lean), the proof named for it (file, theorem).
/// How a goal of the path checker is proved.
#[derive(Clone, Debug)]
pub(crate) enum GoalProof {
    /// `(proof lean FILE THEOREM)`.
    Named(String, String),
    /// By a tactic of GOAL_TACTICS: the compiled module import and the tactic.
    Auto(String, String),
    /// Not proved (assumed by the checker): the tactics' reasons.
    Open(Vec<String>),
}

impl GoalProof {
    pub(crate) fn proved(&self) -> bool {
        !matches!(self, GoalProof::Open(_))
    }
    /// As for the rewrite lemmas (`lemma_proofs`): "named Lean proof", the tactic, or "open".
    pub(crate) fn how(&self) -> String {
        match self {
            GoalProof::Named(..) => "named Lean proof".into(),
            GoalProof::Auto(_, t) => t.clone(),
            GoalProof::Open(_) => "open".into(),
        }
    }
}

/// A goal of the path checker (`HandGoal`): its name, its literals (a Lean term), its proof,
/// and where it comes from (`None`: the lemma file; else why it was written).
#[derive(Clone, Debug)]
pub(crate) struct GoalItem {
    pub(crate) name: String,
    pub(crate) lits: String,
    pub(crate) proof: GoalProof,
    pub(crate) found: Option<String>,
}

pub(crate) const GOAL_IMPORTS: [&str; 1] = ["import NoCompiler.Rel.Symbolic.HandGoal"];

/// Try the tactics on a goal (`bv_decide` only for a native proof).
pub(crate) fn auto_goal(
    name: &str,
    lits: &str,
    kernel: bool,
    tmp: &Path,
) -> Result<GoalProof, String> {
    let tactics: &[(&str, &str)] = if kernel {
        &GOAL_TACTICS[1..]
    } else {
        &GOAL_TACTICS
    };
    let policy = if kernel {
        AxiomPolicy::Kernel
    } else {
        AxiomPolicy::Native(&["bv_decide"])
    };
    let key = format!("{:x}", Sha256::digest(format!("{name}\n{lits}\n{kernel}")));
    let module_root = tmp.join("hand");
    std::fs::create_dir_all(&module_root).map_err(|e| e.to_string())?;
    Ok(
        match auto_prove(
            &format!("RelGoal.{name}"),
            &format!("NoCompiler.Rel.HandGoal {lits}"),
            &GOAL_IMPORTS,
            tactics,
            policy,
            &format!("NcAutoGoal_{key}"),
            &module_root,
            true,
        )? {
            Ok((thm, tac)) => GoalProof::Auto(thm, tac),
            Err(why) => GoalProof::Open(why),
        },
    )
}

/// The goals of `--lemmas` (the file's `(goal …)` items), those without a named proof tried
/// with the tactics.
pub(crate) fn load_goals(o: &Opts, tmp: &Path) -> Result<Vec<GoalItem>, String> {
    let Some(f) = &o.lemmas else {
        return Ok(vec![]);
    };
    load_goals_from(Path::new(f), o.kernel, tmp)
}

pub(crate) fn load_goals_from(f: &Path, kernel: bool, tmp: &Path) -> Result<Vec<GoalItem>, String> {
    let src = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
    let dir = f.parent().unwrap_or(Path::new("."));
    let mut out = Vec::new();
    for g in rules::parse_goals(&src, dir).map_err(|e| format!("{}: {e}", f.display()))? {
        let proof = match g.proof {
            Some((file, thm)) => GoalProof::Named(file, thm),
            None => auto_goal(&g.name, &g.lits, kernel, tmp)?,
        };
        out.push(GoalItem {
            name: g.name,
            lits: g.lits,
            proof,
            found: None,
        });
    }
    audit_named(&out, kernel, tmp)?;
    Ok(out)
}

/// Keep submitted code in its own module even during local search.
fn audit_named(goals: &[GoalItem], kernel: bool, tmp: &Path) -> Result<(), String> {
    let mut files = Vec::new();
    let mut refs = Vec::new();
    let mut lits = Vec::new();
    for g in goals {
        if let GoalProof::Named(file, thm) = &g.proof {
            let index = files.iter().position(|f| f == file).unwrap_or_else(|| {
                files.push(file.clone());
                files.len() - 1
            });
            refs.push(format!("@RelGoalProof{index}.{thm}"));
            lits.push(g.lits.as_str());
        }
    }
    if files.is_empty() {
        return Ok(());
    }
    let mut imports = String::from("import NoCompiler.Rel.Symbolic.HandGoal\n");
    let mut bodies = String::new();
    for (i, f) in files.iter().enumerate() {
        let src = std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?;
        bodies.push_str(&format!(
            "namespace RelGoalProof{i}\nopen NoCompiler NoCompiler.Rel\n"
        ));
        for line in src.lines() {
            let t = line.trim();
            if t.starts_with("import ") {
                imports.push_str(line);
                imports.push('\n');
            } else if let Some(item) = t.strip_prefix("hand_goal ") {
                let (name, body) = item
                    .split_once(" := ")
                    .ok_or("expected hand_goal NAME := PROOF")?;
                for goal in goals {
                    if matches!(&goal.proof,GoalProof::Named(path,thm) if path == f && thm==name) {
                        bodies.push_str(&format!(
                            "theorem {name} : HandGoal {} := {body}\n",
                            goal.lits
                        ));
                    }
                }
            } else {
                bodies.push_str(line);
                bodies.push('\n');
            }
        }
        bodies.push_str(&format!("end RelGoalProof{i}\n"));
    }
    let proof = refs.iter().rev().fold("HandOk.nil".to_string(), |acc, r| {
        format!("(HandOk.cons ({r}) {acc})")
    });
    let statement = format!("HandOk [{}]", lits.join(", "));
    audit_facts(
        tmp,
        &crate::equivalence::lean_dir(),
        kernel,
        FactKind::Goal,
        &format!("{imports}{bodies}"),
        statement,
        proof,
    )?;
    Ok(())
}

pub(crate) fn independent_audit(kernel: bool) -> bool {
    kernel || std::env::var_os("NOCOMPILER_AUDIT_HAND").is_some()
}
pub(crate) enum FactKind {
    Goal,
    Rewrite,
    CheckRewrite,
}
pub(crate) fn audit_facts(
    tmp: &Path,
    lean_dir: &Path,
    kernel: bool,
    kind: FactKind,
    source: &str,
    statement: String,
    proof: String,
) -> Result<Vec<String>, String> {
    use nocompiler_proof::{
        check::{CheckRequest, ExpectedStatement, check_and_export},
        report::{Property, Scope, Trust},
    };
    let dir = tmp.join("hand/NcCheck");
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let file = dir.join("Proof.lean");
    let (module, defs) = if matches!(kind, FactKind::Goal) {
        (
            "NoCompiler.Rel.Symbolic.HandGoal",
            "open NoCompiler NoCompiler.Rel\nset_option maxRecDepth 200000\nset_option maxHeartbeats 0",
        )
    } else {
        (
            "NoCompiler.ISA.RV64.Machine",
            "open NoCompiler NoCompiler.ISA.RV64",
        )
    };
    std::fs::write(
        &file,
        format!("{source}\n{defs}\ntheorem submittedGoals : {statement} := {proof}\n"),
    )
    .map_err(|e| e.to_string())?;
    let req = CheckRequest {
        lean_dir: lean_dir.into(),
        file,
        theorem: "submittedGoals".into(),
        trust: if kernel { Trust::Kernel } else { Trust::Native },
        expected: Some(ExpectedStatement {
            imports: vec![module.into()],
            definitions: defs.into(),
            statement,
            artifacts: vec![],
            property: Property::Equivalence,
            scope: Scope::Region,
            target: None,
            guarantees: Default::default(),
        }),
        timeout_secs: None,
        memory: None,
    };
    if !independent_audit(kernel) && !matches!(kind, FactKind::CheckRewrite) {
        nocompiler_proof::check::compile_dependency(&req, &tmp.join("hand"))?;
        return Ok(Vec::new());
    }
    let report = check_and_export(&req, Some(&dir.join("Proof.olean")));
    if !report.is_proved() {
        return Err(format!("hand goal audit failed: {}", report.to_json()));
    }
    Ok(report.proof.ok_or("missing audit evidence")?.axioms)
}

pub(crate) fn goals_head(head: &str, goals: &[GoalItem]) -> Result<String, String> {
    let mut files: Vec<String> = Vec::new();
    for g in goals {
        if let GoalProof::Named(f, _) = &g.proof {
            if !files.contains(f) {
                files.push(f.clone());
            }
        }
    }
    let mut imports: Vec<String> = GOAL_IMPORTS.iter().map(|x| x.to_string()).collect();
    if !files.is_empty() {
        imports.push("import NcCheck.Proof".to_owned());
    }
    for goal in goals {
        if let GoalProof::Auto(import, _) = &goal.proof
            && !imports.contains(import)
        {
            imports.push(import.clone());
        }
    }
    let mut defs =
        String::from("\n-- goals proved by hand (docs/implementation/relational-checker.md)\n");
    for g in goals {
        let n = &g.name;
        defs += &format!("def hg_{n} : List (Tm × Bool) := {}\n", g.lits);
        match &g.proof {
            GoalProof::Named(f, thm) => {
                let i = files.iter().position(|x| x == f).unwrap();
                defs += &format!("theorem hg_{n}_ok : HandGoal hg_{n} := @RelGoalProof{i}.{thm}\n");
            }
            GoalProof::Auto(..) => {
                defs += &format!("theorem hg_{n}_ok : HandGoal hg_{n} := RelGoal.{n}\n");
            }
            GoalProof::Open(_) => {}
        }
    }
    let names: Vec<String> = goals.iter().map(|g| format!("hg_{}", g.name)).collect();
    defs += &format!("def hand : HandRefs := [{}]\n", names.join(", "));
    if goals.iter().all(|g| g.proof.proved()) {
        let ok = goals.iter().rev().fold("HandOk.nil".to_string(), |acc, g| {
            format!("(HandOk.cons hg_{}_ok {acc})", g.name)
        });
        defs += &format!("theorem hand_ok : HandOk hand := {ok}\n");
    }
    Ok(imports.join("\n") + "\n" + head + &defs)
}

/// The lemma file with every goal (the given file, then each goal found here as
/// `(goal NAME (lits …))`, to which a proof is added as `(proof lean FILE THEOREM)`), and a Lean
/// file with a `sorry` slot per open goal.
pub(crate) fn write_goal_files(
    given: Option<&str>,
    goals: &[GoalItem],
    tmp: &Path,
) -> Result<(PathBuf, PathBuf), String> {
    let lem = tmp.join("goals.lem");
    let slots = tmp.join("goals.slots.lean");
    let mut text = match given {
        Some(f) => std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))? + "\n",
        None => String::new(),
    };
    for g in goals {
        if let Some(why) = &g.found {
            text += &format!(
                "; {why}; {}\n; {}\n(goal {}\n  (lits {}))\n\n",
                g.proof.how(),
                crate::certificate::explain_text(crate::certificate::Target::Riscv64, &g.lits)
                    .replace('\n', " "),
                g.name,
                g.lits
            );
        }
    }
    write(&lem, &text)?;
    let mut parts = vec![
        GOAL_IMPORTS.join("\n"),
        String::new(),
        "/-! Proof slots for the goals the path checker could not decide (or decided too slowly),".into(),
        "and that `bv_decide` and `omega` did not prove: no environment satisfies the literals (the".into(),
        "path, and the condition with the polarity the check needs). Replace each `sorry` with a".into(),
        "proof (`goal_unfold` unfolds the literals to words), and name it in `goals.lem` with".into(),
        "`(proof lean FILE THEOREM)`; a goal may drop literals (it then settles every path that".into(),
        "contains the rest). `prove … --lemmas goals.lem` checks that each theorem states its goal. -/".into(),
        String::new(),
        "open NoCompiler NoCompiler.Rel".into(),
        String::new(),
    ];
    for g in goals {
        if let GoalProof::Open(why) = &g.proof {
            parts.push(format!(
                "-- {}\n-- tried: {}\ntheorem {} : HandGoal {} := by\n  goal_unfold\n  sorry\n",
                crate::certificate::explain_text(crate::certificate::Target::Riscv64, &g.lits)
                    .replace('\n', " "),
                why.join("; "),
                g.name,
                g.lits
            ));
        }
    }
    write(&slots, &parts.join("\n"))?;
    Ok((lem, slots))
}

pub(crate) struct Gen<'a> {
    pub(crate) o: &'a Opts,
    pub(crate) l: &'a Side,
    pub(crate) r: &'a Side,
    pub(crate) typed: bool,
    pub(crate) head: String,
    pub(crate) tmp: &'a Path,
    /// Hand-supplied lemmas and goals (`hand`, `hand_ok` in the header): the checks are `checkVH`/`checkH`.
    pub(crate) goals: bool,
}

impl Gen<'_> {
    /// Stage 2: the theorems, proved by the kernel or natively. Updates `res`.
    pub(crate) fn prove(
        &self,
        cert: &str,
        weaker: bool,
        res: &mut Map<String, Value>,
    ) -> Result<bool, String> {
        let (o, typed) = (self.o, self.typed);
        let dec = if o.kernel {
            "decide +kernel"
        } else {
            "native_decide"
        };
        let mut thms = String::new();
        if o.kernel {
            let (main, ents) = split_table(cert)?;
            for (k, e) in ents.iter().enumerate() {
                thms += &format!("def ref_{k} : List (Tm × Bool) × List Logic.Cert := {e}\n");
            }
            thms += &format!("\n    def cert : Cert := {main}\n\n    ");
            // the library tactics (NoCompiler.Tactic): one kernel check per table entry, one for
            // the path check
            thms += &format!(
                "theorem tab_ok : TableOk cert.table := by nocompiler_table
    {}
    ",
                if self.goals {
                    "theorem rel_ok : checkVH codeL DL eL codeR DR eR cert hand = true := by nocompiler_kernel
    theorem rel_equiv : PartialEquiv codeL DL eL codeR DR eR
        (fun s => cert.Pre s ∧ cert.Uni codeL DL codeR DR eR s) cert.obs := checkVH_soundU rel_ok tab_ok hand_ok"
                } else {
                    "theorem rel_ok : checkV codeL DL eL codeR DR eR cert = true := by nocompiler_kernel
    theorem rel_equiv : PartialEquiv codeL DL eL codeR DR eR
        (fun s => cert.Pre s ∧ cert.Uni codeL DL codeR DR eR s) cert.obs := checkV_soundU rel_ok tab_ok"
                }
            );
        } else {
            thms += &format!("\n    @[irreducible] def cert : Cert := {cert}\n\n    ");
        }
        if !typed && !o.kernel {
            thms += &crate::equivalence::path::Path::linked(
                crate::certificate::Target::Riscv64,
                self.goals,
            );
        } else if !typed {
            thms += &format!(
                "theorem partial_equiv : PartialEquiv codeL DL eL codeR DR eR cert.Pre cert.obs :=
      rel_equiv.noUni (by {dec})
    "
            );
        }
        if typed && !o.kernel {
            // one compiled evaluation for all the checks (each native_decide has a fixed cost)
            let (chk, snd) = if self.goals {
                (
                    "checkH codeL DL eL codeR DR eR cert hand",
                    "checkH_soundU rel_ok' hand_ok",
                )
            } else {
                ("check codeL DL eL codeR DR eR cert", "check_soundU rel_ok'")
            };
            thms += &format!(
                "
    theorem all_ok : ((((fnL.check codeL && fnR.check codeR) && {chk}) &&
        sigPreOk2 fnL.sig fnR.sig cert.pre) && cert.uniOkWith fnL fnR) = true := by nocompiler_kernel
    theorem chkL : fnL.check codeL = true := (and5 all_ok).1
theorem chkR : fnR.check codeR = true := (and5 all_ok).2.1
theorem rel_ok' : {chk} = true := (and5 all_ok).2.2.1
theorem pre_ok : sigPreOk2 fnL.sig fnR.sig cert.pre = true := (and5 all_ok).2.2.2.1
theorem uni_ok : cert.uniOkWith fnL fnR = true := (and5 all_ok).2.2.2.2
    theorem rel_equiv : PartialEquiv codeL DL eL codeR DR eR
        (fun s => cert.Pre s ∧ cert.Uni codeL DL codeR DR eR s) cert.obs := {snd}
    "
            );
        }
        if typed {
            if o.kernel {
                thms += &format!(
                    "
    theorem chkL : fnL.check codeL = true := by nocompiler_check
    theorem chkR : fnR.check codeR = true := by nocompiler_check
    theorem pre_ok : sigPreOk2 fnL.sig fnR.sig cert.pre = true := by {dec}
    theorem uni_ok : cert.uniOkWith fnL fnR = true := by {dec}
    "
                );
            }
            if !o.replacement {
                thms += "

    /-- Both functions finish, meet their signatures, and agree on what the caller observes. -/
    theorem total_equiv (T : Typed.TokEnv) (s : State) (a b : Logic.Val × Typed.TokFp)
        (heL : Entry DL eL s) (hpL : fnL.sig.Pre T a.1 a.2 s)
        (heR : Entry DR eR (s.setPc eR)) (hpR : fnR.sig.Pre T b.1 b.2 (s.setPc eR)) :
        (∃ sL sR, Run codeL DL s sL ∧ Run codeR DR (s.setPc eR) sR) ∧
        (∀ sL, Run codeL DL s sL → (fnL.sig.spec T).Done a s sL) ∧
        (∀ sR, Run codeR DR (s.setPc eR) sR → (fnR.sig.spec T).Done b (s.setPc eR) sR) ∧
        (∀ sL sR, Run codeL DL s sL → Run codeR DR (s.setPc eR) sR → cert.obs.Eq s sL sR) :=
      equiv_of_typed chkL chkR rfl rfl (by decide) (by decide) rel_equiv pre_ok uni_ok s a b heL hpL heR hpR
    ";
            }
            if weaker && !o.replacement {
                thms += &format!(
                    "
    theorem weaker_ok : sigWeaker fnL.sig fnR.sig = true := by {dec}

    /-- On every input of the left function: the right one asks no more. -/
    theorem total_equiv_left (T : Typed.TokEnv) (s : State) (a : Logic.Val × Typed.TokFp)
        (heL : Entry DL eL s) (hpL : fnL.sig.Pre T a.1 a.2 s) (heR : Entry DR eR (s.setPc eR)) :
        (∃ sL sR, Run codeL DL s sL ∧ Run codeR DR (s.setPc eR) sR) ∧
        (∀ sL, Run codeL DL s sL → (fnL.sig.spec T).Done a s sL) ∧
        (∀ sR, Run codeR DR (s.setPc eR) sR → (fnR.sig.spec T).Done a (s.setPc eR) sR) ∧
        (∀ sL sR, Run codeL DL s sL → Run codeR DR (s.setPc eR) sR → cert.obs.Eq s sL sR) :=
      equiv_of_typed_left chkL chkR rfl rfl (by decide) (by decide) rel_equiv pre_ok uni_ok weaker_ok s a
        heL hpL heR
    "
                );
                if o.entry_zone != 0 && o.kernel {
                    thms += &format!(
                        "
    theorem memfree_ok : fnR.sig.memFree = true := by {dec}

    /-- The same from a right entry `t` that differs from `s` in the `cert.entryZone` bytes below
        `sp`: equal wherever the two entry memories agree, outside the compared zone. -/
    theorem total_equiv_left_zone (T : Typed.TokEnv) (s t : State) (a : Logic.Val × Typed.TokFp)
        (heL : Entry DL eL s) (hpL : fnL.sig.Pre T a.1 a.2 s) (heR : Entry DR eR t)
        (zt : ZoneEntry cert.entryZone eR s t) :
        (∃ sL sR, Run codeL DL s sL ∧ Run codeR DR t sR) ∧
        (∀ sL, Run codeL DL s sL → (fnL.sig.spec T).Done a s sL) ∧
        (∀ sR, Run codeR DR t sR → (fnR.sig.spec T).Done a t sR) ∧
        (∀ sL sR, Run codeL DL s sL → Run codeR DR t sR → ObsFrom cert.obs s sL sR t.mem) :=
      equiv_of_typed_leftZ chkL chkR rfl rfl (by decide) (by decide) rel_ok tab_ok pre_ok uni_ok
        weaker_ok memfree_ok s t a heL hpL heR zt
    "
                    );
                }
            }
        }
        const REPLACEMENT: &str = "RelCheck.verified_replacement";
        if o.replacement {
            // Tie the typed function descriptors to the selected symbols in the linked images.
            for (name, side) in [("L", self.l), ("R", self.r)] {
                thms += &format!(
                    "theorem linked_{name} : D{name} = [(0x{:x}, {})] := by rfl\n",
                    side.entry, side.size
                );
            }
            thms += r#"
    theorem replacement_domain : DR.sub DL := by
      rw [linked_R, linked_L]
      apply replacementDom_sub
      decide +kernel

    theorem replacement_pre : sigWeaker fnL.sig fnR.sig = true := by decide +kernel
    theorem replacement_contract :
        {fnR.sig with inRegs := fnL.sig.inRegs, pre := fnL.sig.pre} = fnL.sig := by rfl
    theorem replacement_obs : cert.obs = replacementObs fnL.sig := by rfl

    theorem verified_replacement (T : Typed.TokEnv) (s : State) (a : Logic.Val × Typed.TokFp)
        (heL : Entry DL eL s) (hpL : fnL.sig.Pre T a.1 a.2 s) :
        Exec codeR ((fnL.sig.spec T).perm a (s.setPc eR)) DR
          ((fnL.sig.spec T).Done a (s.setPc eR)) (s.setPc eR) ∧
        (∃ sL sR, Run codeL DL s sL ∧ Run codeR DR (s.setPc eR) sR) ∧
        (∀ sL, Run codeL DL s sL → (fnL.sig.spec T).Done a s sL) ∧
        (∀ sR, Run codeR DR (s.setPc eR) sR → (fnL.sig.spec T).Done a (s.setPc eR) sR) ∧
        (∀ sL sR, Run codeL DL s sL → Run codeR DR (s.setPc eR) sR →
          (replacementObs fnL.sig).Eq s sL sR) := by
      have heR := replacementEntry (eR := eR) replacement_domain heL
      have hpR := sigWeaker_sound replacement_pre hpL eR
      have safeR := ISA.RV64.Typed.Fn.check_sound_leaf fnR codeR T chkR rfl (by decide) a (s.setPc eR) heR hpR
      obtain ⟨runs, doneL, doneR, obs⟩ := equiv_of_typed_left chkL chkR rfl rfl
        (by decide) (by decide) rel_equiv pre_ok uni_ok replacement_pre s a heL hpL
        heR
      exact ⟨replacementExec replacement_contract safeR, runs, doneL, fun _ hr => replacementDone replacement_contract (doneR _ hr),
        replacement_obs ▸ obs⟩
"#;
        }
        let f2 = self.tmp.join("Stage2.lean");
        if !o.kernel {
            thms += "#eval IO.println s!\"REL cert {cert.toLean}\"\n#eval IO.println \"REL end\"\n";
        }
        if typed {
            thms += "#eval IO.println s!\"REL weaker {sigWeaker fnL.sig fnR.sig}\"\n";
        }
        let theorem = if o.replacement {
            REPLACEMENT
        } else if typed && weaker {
            TOTAL_EQUIV_LEFT
        } else if typed {
            TOTAL_EQUIV
        } else {
            PARTIAL_EQUIV
        };
        let (head, theorem) = typed_placement(
            o,
            nocompiler_format::relocatable::Isa::Rv64,
            &self.head,
            &mut thms,
            theorem,
        )?;
        let module = format!("{head}{thms}\nend RelCheck\n");
        let module = if o.replacement {
            format!(
                "import NoCompiler.Rel.Replacement\nimport NoCompiler.ISA.RV64.Rel.Replacement.Spec\n{module}"
            )
        } else {
            module
        };
        let evidence = Evidence {
            theorem,
            policy: path_policy(o.kernel, self.goals),
        };
        write(&f2, &evidence.module(&module))?;
        let (lr, pending) = run_stage2(&f2, !o.kernel, o.replacement, None)?;
        res.insert("kernel_seconds".into(), json!(lr.secs));
        if let Some(c) = rel_cert(&lr.out) {
            match crate::certificate::format_certificate(
                &c,
                crate::certificate::Target::Riscv64,
                Some(&self.l.labels),
                Some(&self.r.labels),
            ) {
                Ok(t) => {
                    let p = self.tmp.join("cert.txt");
                    write(&p, &t)?;
                    res.insert("cert_text".into(), json!(p.to_string_lossy()));
                }
                Err(e) => {
                    res.insert("cert_text_error".into(), json!(e));
                }
            }
        }
        if typed {
            if let Some(w) = rel_line(&lr.out, "weaker") {
                res.insert("pre_weaker".into(), json!(w.trim() == "true"));
            }
        }
        let errs = errors(&lr.out);
        let axioms = evidence
            .report(&lr)
            .filter(|a| o.replacement || !a.is_empty());
        if o.replacement {
            match &axioms {
                Some(axioms) => {
                    res.insert("axioms".into(), json!(axioms));
                    if !evidence.policy.accepts(axioms) {
                        res.insert(
                            "error".into(),
                            json!("replacement theorem depends on nonstandard axioms"),
                        );
                    }
                }
                None => {
                    res.insert(
                        "error".into(),
                        json!("no axiom audit for the replacement theorem"),
                    );
                }
            }
            if let Some(status) = replacement_lean_failure(&lr) {
                res.insert("status".into(), json!(status));
                res.insert("error".into(), json!(lr.out.trim()));
            }
        }
        res.insert(
            "mode".into(),
            json!(if o.kernel { "kernel" } else { "native" }),
        );
        let good = evidence.accepts(&lr, axioms.as_deref()) && errs.is_empty();
        if good && let Some(proof) = pending {
            proof.publish(evidence.theorem, axioms.as_deref().unwrap_or_default(), res)?;
        }
        if let (false, Some(axioms)) = (o.replacement, &axioms) {
            res.insert("axioms".into(), json!(axioms));
        }
        if good {
            // an earlier attempt's error (the fast route) does not describe this theorem
            res.remove("error");
        }
        if good && (o.replacement || o.typed_images.is_some()) {
            res.insert("theorem".into(), json!(theorem));
        }
        res.insert(
            "proof".into(),
            json!(if good {
                if typed { "total" } else { "partial" }
            } else {
                "failed"
            }),
        );
        res.insert("module".into(), json!(f2.to_string_lossy()));
        if let Some(e) = errs.first() {
            res.insert("error".into(), json!(e));
        }
        Ok(good)
    }
}

/// The signatures' entry-fact candidates (`typed::Sig::entry_facts`: the precondition's atoms
/// and the input registers' relations, `m = 8n`, `a1 = ρ + 8n`) as a Lean list appended to the
/// signatures' bounds, kept when a signature entails them (`entails`: the ISA's `sigEntails`, the
/// check `sigPreOk2` repeats). Empty when the pair has no typed export.
pub(crate) fn sig_entry_facts(
    l: &Side,
    r: &Side,
    isa: crate::certificate::Target,
    entails: &str,
) -> String {
    let names = match isa {
        crate::certificate::Target::Aarch64 => &crate::certificate::REGS_A64,
        _ => &crate::certificate::inference::ABI,
    };
    let mut rel: Vec<String> = Vec::new();
    for s in [l, r] {
        if let Some((_, t)) = &s.types {
            for f in t.sig.entry_facts(names) {
                if let Ok(tm) = crate::certificate::fact_term(&f, isa)
                    && !rel.contains(&tm)
                {
                    rel.push(tm);
                }
            }
        }
    }
    if rel.is_empty() {
        return String::new();
    }
    format!(
        " ++ ([{}] : List Tm).filter (fun f => {entails} sigL f || {entails} sigR f)",
        rel.join(", ")
    )
}

/// The general checker (stage 1: the certificate and its check; stage 2: the theorems): the exit code.
#[allow(clippy::too_many_arguments)]
pub(crate) fn general(
    o: &Opts,
    l: &Side,
    r: &Side,
    outs: &[u8],
    zone: u64,
    typed: bool,
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<u8, String> {
    let outs_lean = format!(
        "[{}]",
        outs.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    );
    // the entry facts: --pre, --sext, --range, and for a typed pair the signatures' bounds
    let mut facts: Vec<String> = o
        .pre
        .iter()
        .map(|p| crate::certificate::pre_term(p, crate::certificate::Target::Riscv64))
        .collect::<Result<_, _>>()?;
    for x in o.sext.split(',').filter(|x| !x.trim().is_empty()) {
        let q = reg(x)?;
        facts.push(format!(
            "(.br .beq (.var {q}) (.rwop .addw (.var {q}) (.lit 0)))"
        ));
    }
    for x in &o.range {
        let p: Vec<&str> = x.split(':').collect();
        if p.len() != 3 {
            return Err(format!("--range {x}: REG:LO:HI expected"));
        }
        let q = reg(p[0])?;
        facts.push(format!(
            "(.br .bge (.var {q}) (.lit (BitVec.ofInt 64 ({}))))",
            int0(p[1])?
        ));
        facts.push(format!(
            "(.br .bge (.lit (BitVec.ofInt 64 ({}))) (.var {q}))",
            int0(p[2])?
        ));
    }
    let mut pre = format!("([{}] : List Tm)", facts.join(", "));
    // the facts added to a proposed certificate's entry and to every cut (entry values are fixed,
    // so the checker re-establishes them at each cut from the entry's)
    let mut auto_pre = if facts.is_empty() {
        "[]".to_string()
    } else {
        pre.clone()
    };
    if typed {
        let caps = if o.no_cap {
            ""
        } else {
            " ++ sigCapSeps sigL ++ sigCapSeps sigR"
        };
        let rel = if o.no_sty {
            String::new()
        } else {
            sig_entry_facts(l, r, crate::certificate::Target::Riscv64, "sigEntails")
        };
        let sig = format!("(sigBounds sigL ++ sigBounds sigR{caps}{rel}).eraseDups");
        pre = format!("({pre} ++ {sig})");
        // (a typed pair's certificate precondition must follow from the signatures: sigPreOk2)
        auto_pre = sig;
    }
    // goals proved by hand (`(goal …)` in `--lemmas`), and those assumed for a further round
    let mut goals = if o.replacement {
        vec![]
    } else {
        load_goals(o, tmp)?
    };
    let mut base_head = header(
        l,
        r,
        typed,
        "NoCompiler.ISA.RV64.Rel.Certificate.InferTyped",
    );
    // the proofs use the library tactics; native mode checks each part by `native_decide`
    base_head = base_head.replacen(
        "import NoCompiler.ISA.RV64.Rel.Certificate.InferTyped\n",
        "import NoCompiler.ISA.RV64.Rel.Certificate.InferTyped\nimport NoCompiler.Tactic\n",
        1,
    );
    if !o.kernel {
        base_head = base_head.replacen(
            "set_option maxHeartbeats 0\n",
            "set_option maxHeartbeats 0\nset_option nocompiler.native true\n",
            1,
        );
    }
    let mk_head = |goals: &[GoalItem]| -> Result<String, String> {
        if goals.is_empty() {
            Ok(base_head.clone() + "\ndef hand : HandRefs := []\n")
        } else {
            goals_head(&base_head, goals)
        }
    };
    let mut g = Gen {
        o,
        l,
        r,
        typed,
        head: mk_head(&goals)?,
        tmp,
        goals: !goals.is_empty(),
    };
    let all_proved = goals.iter().all(|x| x.proof.proved());
    if !goals.is_empty() {
        // (again below with the goals found here)
        let how: Map<String, Value> = goals
            .iter()
            .map(|x| (x.name.clone(), json!(x.proof.how())))
            .collect();
        res.insert("lemma_proofs".into(), Value::Object(how));
    }
    let sty = typed && !o.no_sty;
    let uni = if sty {
        format!(
            "(uniFor fnL fnR {})",
            if o.no_cap { "false" } else { "true" }
        )
    } else {
        "(fun _ _ => [])".into()
    };
    // the entry zone (`Cert.entryZone`), in every certificate built or read here
    let ez = o.entry_zone;
    let with_ez = |c: String| -> String {
        if ez == 0 || c.contains("entryZone :=") {
            c
        } else {
            c.replacen('{', &format!("{{ entryZone := {ez},"), 1)
        }
    };
    let base = with_ez(format!("{{ outs := {outs_lean}, zone := {zone} }}"));
    let outs64: Vec<u64> = outs.iter().map(|&x| x as u64).collect();

    let mut given: Option<String> = None;
    if let Some(cf) = &o.cert {
        let text = std::fs::read_to_string(cf)
            .map_err(|e| format!("{cf}: {e}"))?
            .trim()
            .to_string();
        if text.starts_with('{') {
            given = Some(with_ez(text));
        } else {
            match crate::certificate::parse_certificate_lean(
                crate::certificate::Target::Riscv64,
                &text,
                Some(outs64.clone()),
                Some(zone),
                Some(&l.labels),
                Some(&r.labels),
            ) {
                Ok(c) => given = Some(with_ez(c)),
                Err(e) => {
                    res.insert("verdict".into(), json!("cert-error"));
                    res.insert("error".into(), json!(e));
                    return Ok(2);
                }
            }
        }
    }
    let with_a = |x0: &str| {
        format!(
            "let X0 : Cert := {x0}\n  let A := {auto_pre}\n  let X0 := {{ X0 with pre := X0.pre ++ A, cuts := X0.cuts.map fun (C : Cut) => {{ C with facts := A ++ C.facts }} }}\n"
        )
    };
    if let (Some(gv), true, false, true) = (&given, o.proves(), o.kernel, all_proved) {
        // annotations given: straight to the proof (one compiled check); stage 1 only for the
        // reasons of a rejection
        let fast = format!(
            "(let X0 : Cert := {gv}\n  let A := {auto_pre}\n  {{ X0 with pre := X0.pre ++ A, cuts := X0.cuts.map fun (C : Cut) => {{ C with facts := A ++ C.facts }} }})"
        );
        // Annotated binaries require the original-signature theorem. The
        // fast path can prove sigWeaker in Stage2 without running inference.
        if g.prove(&fast, o.typed_images.is_some(), res)? {
            res.insert("verdict".into(), json!("accept"));
            return Ok(0);
        }
        res.insert("proof".into(), json!("failed"));
    }

    // stage 1
    // the Lean proposer (`--infer lean` only: a rejection by the Rust proposers stays fast)
    let lean_make = || {
        let blocks = if o.paths { "false" } else { "true" };
        let table = if o.kernel { "true" } else { "false" };
        format!(
            "let (X, ok0, blk) := inferBlocks codeL DL eL codeR DR eR {outs_lean} {zone} {pre} {uni} {blocks} {table}\n  IO.println s!\"REL blocks {{blk}}\"\n  -- again with the goals proved by hand, logged (the goal export)\n  let ok := ok0 || chk X\n  let X := if ok && !ok0 && {table} then withTableH hand codeL DL eL codeR DR eR X else X"
        )
    };
    let make = if let Some(gv) = &given {
        // the signatures' entry facts are added; the table of refutations is built here
        with_a(gv)
            + if o.kernel {
                "  let X := if chk X0 then withTableH hand codeL DL eL codeR DR eR X0 else X0\n"
            } else {
                "  let X := X0\n"
            }
            + if o.kernel {
                "  let ok := chk X"
            } else {
                // one timed traversal (`Obs.checkStatsZ`: `checkWith`'s, the logged decider with
                // the goals proved by hand), its numbers and first failure printed
                "  let S ← NoCompiler.Rel.Gen.Obs.Stats.new
  let t0 ← IO.monoNanosNow
  let (segs, why0) ← NoCompiler.Rel.Gen.Obs.checkStatsZ NoCompiler.ISA.RV64.Rel.Lowered.isa (NoCompiler.Rel.Gen.Obs.statDec S (logDec log (decH hand (NoCompiler.Rel.Gen.Obs.statRef S (refutesT X.table X.search))))) S [] codeL DL eL codeR DR eR X Cut.uniFacts
  NoCompiler.Rel.Gen.Obs.report S segs why0 ((← IO.monoNanosNow) - t0)
  let ok := why0.isNone"
            }
    } else if let Some(c) = if o.infer != "lean" && !typed && ez == 0 {
        ported_search(o, l, r, outs, zone, res)
    } else {
        search_only("skipped (typed, Lean proposer, or entry zone)");
        None
    } {
        // the ported Lean search found a certificate its own check accepts: Lean checks it once
        res.insert("inference".into(), json!("rust"));
        res.insert("candidates".into(), json!(1));
        format!(
            "let X0 : Cert := {c}\n  let ok := chk X0\n  let X := if ok && {} then withTableH hand codeL DL eL codeR DR eR X0 else X0",
            o.kernel
        )
    } else if o.infer != "lean" {
        let t0 = Instant::now();
        let mut cmd = self_command(&["cert", "infer"])?;
        cmd.arg("--left")
            .arg(format!("{}:{:#x}:{:#x}", l.elf, l.entry, l.size))
            .arg("--right")
            .arg(format!("{}:{:#x}:{:#x}", r.elf, r.entry, r.size))
            .arg("--outs")
            .arg(
                outs.iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(","),
            )
            .arg("--zone")
            .arg(zone.to_string());
        for c in &l.callees {
            cmd.arg("--left-extra")
                .arg(format!("{:#x}:{:#x}", c.0, c.1));
        }
        for c in &r.callees {
            cmd.arg("--right-extra")
                .arg(format!("{:#x}:{:#x}", c.0, c.1));
        }
        if typed {
            // a typed pair's precondition must follow from the signatures (sigPreOk2): no
            // sample-based buffer facts, the signatures' bounds instead
            cmd.arg("--no-buffer-facts");
        }
        // the signatures guide the sampling (entry states that meet both preconditions)
        if typed && !o.no_sty {
            for (flag, s) in [("--left-typed", l), ("--right-typed", r)] {
                if let Some((p, t)) = &s.types {
                    cmd.arg(flag).arg(format!("{}:{}", p.display(), t.name));
                }
            }
        }
        let rr = run(&mut cmd)?;
        res.insert(
            "propose_seconds".into(),
            json!((t0.elapsed().as_secs_f64() * 100.0).round() / 100.0),
        );
        let stderr = String::from_utf8_lossy(&rr.stderr);
        let differs: Vec<String> = stderr
            .lines()
            .filter_map(|x| {
                x.strip_prefix("# ")
                    .filter(|y| y.starts_with("differs"))
                    .map(String::from)
            })
            .collect();
        let stdout = String::from_utf8_lossy(&rr.stdout);
        let cands: Vec<String> = stdout
            .split("---\n")
            .filter(|t| !t.trim().is_empty())
            .filter_map(|t| {
                crate::certificate::parse_certificate_lean(
                    crate::certificate::Target::Riscv64,
                    t,
                    Some(outs64.clone()),
                    Some(zone),
                    Some(&l.labels),
                    Some(&r.labels),
                )
                .ok()
                .map(&with_ez)
            })
            .collect();
        res.insert("candidates".into(), json!(cands.len()));
        if cands.is_empty() && typed && differs.is_empty() && o.infer.is_empty() && ez == 0 {
            // a typed pair (the samples met both signatures, none disagreed) whose loops the
            // Rust proposer did not align: the Lean proposer, which reads the types at the cuts
            res.insert("inference".into(), json!("lean (no rust candidate)"));
            lean_make()
        } else if cands.is_empty() {
            res.insert("inference".into(), json!("rust"));
            // nothing to check: the sample runs disagree, or no alignment of the loops was found
            res.insert("verdict".into(), json!("reject"));
            let why = if differs.is_empty() {
                vec![
                    "no certificate proposed (no alignment of the loops fits the sample runs)"
                        .to_string(),
                ]
            } else {
                differs
            };
            res.insert("why".into(), json!(why));
            return Ok(1);
        } else {
            res.insert("inference".into(), json!("rust"));
            // the entry facts given (`--pre`, `--sext`, `--range`) and the signatures' bounds join
            // each candidate's precondition and its cuts' facts, as in the Lean proposer
            // each candidate with the signatures' entry facts, the facts that are not inductive
            // dropped (Houdini), then the checker; then again with the types' unary facts
            // the point types asked about the undecided goals first (`uniAsk`), then every
            // unary candidate (`uniFor`); `REL_UNI_ASK=0`: only the latter (the ablation)
            let ask = sty && nocompiler_typed::toolchain::env_or("REL_UNI_ASK", "1") != "0";
            // Lean elaborates both branches of an if. Untyped pairs have no
            // fnL/fnR exports, so omit the signature-dependent code entirely.
            let ask_stage = if ask {
                r#"  let ask : Cert → IO (Cert × Bool) := fun (Y0 : Cert) => do
    let mut Y := prep false Y0
    let mut ok := false
    for _ in [0:8] do
      log.last.set none
      if chk Y then
        ok := true
        break
      match ← log.last.get with
      | some ((c, _) :: P) =>
        -- the undecided condition and the path's conditions (a branch the type refutes)
        let Z := P.foldl (fun (Z : Cert) (q : Tm × Bool) => uniAsk fnL fnR Z q.1) (uniAsk fnL fnR Y c)
        if Z.cuts.map (fun (C : Cut) => C.uniL.length + C.uniR.length) == Y.cuts.map (fun (C : Cut) => C.uniL.length + C.uniR.length) then
          IO.println s!"REL unasked {tmLean c}"
          break
        Y := Z
      | _ => break
    pure (Y, ok)
  let r ← if r0.2 then pure r0 else cands.foldlM (fun (acc : Cert × Bool) (Y0 : Cert) => if acc.2 then pure acc else ask Y0) r0
"#
            } else {
                "  let r := r0\n"
            };
            format!(
                "let A := {pre}\n  let U := {uni}\n  let cands : List Cert := [{}]\n  let prep := fun (u : Bool) (X0 : Cert) => houdini {{ X0 with pre := X0.pre ++ A, cuts := X0.cuts.map fun (C : Cut) => {{ C with facts := A ++ C.facts, uniL := if u then U false C.pcL else [], uniR := if u then U true C.pcR else [] }} }} codeL DL eL codeR DR eR 8\n  let first := fun (u : Bool) => cands.foldl (fun (acc : Cert × Bool) (Y0 : Cert) => if acc.2 then acc else let Y := prep u Y0; (Y, chk Y)) ({base}, false)\n  let r0 := first false\n{ask_stage}  IO.println s!\"REL uniask {{if r0.2 then \"plain\" else if r.2 then \"asked\" else \"eager\"}}\"\n  let (X, ok) := if r.2 || !{sty} then r else first true\n{}",
                cands.join(", "),
                if o.kernel {
                    "  let X := if ok then withTableH hand codeL DL eL codeR DR eR X else X"
                } else {
                    "  let X := X"
                }
            )
        }
    } else {
        if ez != 0 {
            return Err("--entry-zone needs --infer rust or --cert".into());
        }
        res.insert("inference".into(), json!("lean"));
        lean_make()
    };
    // Stage 1, again while a rejection leaves a new goal and `--goal-rounds` allows (the goal
    // assumed)
    let goal_secs = o.goal_secs.unwrap_or(60);
    let observed = given.is_some() && !o.kernel;
    let watch = if goal_secs == 0 {
        String::new()
    } else {
        format!("let _ ← IO.asTask (watchGoals log {goal_secs} stop) .dedicated")
    };
    // the goals in the header of the run (the others were found by it)
    let mut in_head = goals.len();
    let mut round = 0u32;
    let (lr, ok) = loop {
        let stage1 = format!(
        "import NoCompiler.Rel.Checker.Gen.Observe\n{}
#eval do
  let log ← NoCompiler.ISA.RV64.Rel.GoalLog.new
  let stop ← IO.mkRef false
  {watch}
  let chk := fun (Y : Cert) => checkG hand log codeL DL eL codeR DR eR Y
  {make}
  stop.set true
  IO.println s!\"REL verdict {{ok && {}}}\"
  if !ok then
    if let some e ← log.last.get then IO.println s!\"REL goal {{litsLean e}}\"
  {}
  {}
  if {paths} && (!X.cuts.isEmpty || ((loopCands codeL DL).isEmpty && (loopCands codeR DR).isEmpty)) then
    IO.println s!\"REL paths {{pathCount X codeL DL eL codeR DR eR}}\"
  IO.println s!\"REL unis {{(X.cuts.map fun (C : Cut) => C.uniL.length + C.uniR.length).foldl (· + ·) 0}}\"
  IO.println s!\"REL cert {{X.toLean}}\"
  IO.println \"REL end\"
  -- (without cuts a loop cannot be explored: no reasons then)
  if !ok && {explain} && (!X.cuts.isEmpty || ((loopCands codeL DL).isEmpty && (loopCands codeR DR).isEmpty)) then
    for l in explain codeL DL eL codeR DR eR X do IO.println s!\"REL why {{l}}\"
",
        g.head,
        if o.kernel {
            "checkVH codeL DL eL codeR DR eR X hand"
        } else {
            "true"
        },
        if typed { "IO.println s!\"REL weaker {sigWeaker sigL sigR}\"" } else { "pure ()" },
        if typed { "IO.println s!\"REL uniok {X.uniOkWith fnL fnR}\"" } else { "pure ()" },
        // observed (a given certificate in native mode): the first failure is data and the
        // segments count the paths; `explain` and `pathCount` re-explore (on request:
        // `REL_EXPLAIN_FULL=1`)
        explain = !observed || std::env::var_os("REL_EXPLAIN_FULL").is_some(),
        paths = !observed,
    );
        let f1 = tmp.join("Stage1.lean");
        write(&f1, &stage1)?;
        // Verify's proposal uses #eval, and its certificate is checked separately by the kernel.
        let lr = run_lean_with_mem(&f1, !o.replacement, None, o.replacement);
        res.insert("infer_seconds".into(), json!(lr.secs));
        if o.replacement {
            if let Some(status) = replacement_lean_failure(&lr) {
                res.insert("status".into(), json!(status));
                res.insert("error".into(), json!(lr.out.trim()));
                return Ok(if status == "resource-limit" { 5 } else { 6 });
            }
        }
        let verdict = rel_line(&lr.out, "verdict")
            .filter(|_| !o.replacement || lr.success() && errors(&lr.out).is_empty());
        let Some(verdict) = verdict else {
            let err = lean_diagnostic(&lr.out);
            res.insert("verdict".into(), json!("lean-error"));
            res.insert("error".into(), json!(err));
            return Ok(if o.replacement { 6 } else { 2 });
        };
        let ok = verdict.trim() == "true";
        if let Some(inf) = rel_line(&lr.out, "inference") {
            res.insert("inference".into(), json!(inf.trim()));
        }
        // a named proof that does not state its goal (or does not check) is an error, not a
        // goal left open
        if g.goals {
            let errs = errors(&lr.out);
            if !errs.is_empty() {
                res.insert("verdict".into(), json!("lean-error"));
                res.insert(
                    "error".into(),
                    json!(format!(
                        "the goals' proofs (hg_NAME_ok : HandGoal hg_NAME := PROOF) do not check: {}",
                        errs.join("; ").chars().take(2000).collect::<String>()
                    )),
                );
                return Ok(2);
            }
        }
        // the goals: each one undecided after `goal_secs` s, and the one a rejection left open;
        // each tried with the tactics
        let mut found: Vec<(String, String, String)> = Vec::new();
        for line in lr.out.lines() {
            if let Some((secs, lits)) = line
                .strip_prefix("REL slow ")
                .and_then(|x| x.split_once(' '))
            {
                found.push((
                    "slow".into(),
                    lits.to_string(),
                    format!("undecided after {secs} s"),
                ));
            }
        }
        if !ok {
            if let Some(lits) = rel_line(&lr.out, "goal") {
                found.push((
                    "goal".into(),
                    lits.to_string(),
                    format!("the goal the rejection left open (round {})", round + 1),
                ));
            }
        }
        let mut fresh = None;
        for (kind, lits, why) in found {
            if goals.iter().any(|x| x.lits == lits) {
                continue;
            }
            let name = format!("{kind}_{}", goals.len() + 1);
            let proof = auto_goal(&name, &lits, o.kernel, tmp)?;
            if kind == "goal" {
                fresh = Some(proof.proved());
            }
            goals.push(GoalItem {
                name,
                lits,
                proof,
                found: Some(why),
            });
        }
        // again with the goal: while `--goal-rounds` allows, or (a few times) when a tactic
        // proved it
        if !ok
            && fresh.is_some_and(|auto| round < o.goal_rounds || auto && round < o.goal_rounds + 8)
        {
            round += 1;
            in_head = goals.len();
            g.head = mk_head(&goals)?;
            g.goals = true;
            continue;
        }
        break (lr, ok);
    };
    res.insert("goal_rounds".into(), json!(round));
    // the report, as for the rewrite lemmas of `--lemmas`: how each goal is proved, the slots
    if !goals.is_empty() {
        let how: Map<String, Value> = goals
            .iter()
            .map(|x| (x.name.clone(), json!(x.proof.how())))
            .collect();
        res.insert("lemma_proofs".into(), Value::Object(how));
    }
    let mut slots_path = None;
    if goals.iter().any(|x| x.found.is_some() || !x.proof.proved()) {
        let (lem, slots) = write_goal_files(o.lemmas.as_deref(), &goals, tmp)?;
        res.insert("lemma_slots".into(), json!(slots.to_string_lossy()));
        res.insert("goals_file".into(), json!(lem.to_string_lossy()));
        res.insert(
            "open_goals".into(),
            json!(
                goals
                    .iter()
                    .filter(|x| x.found.is_some())
                    .map(|x| format!(
                        "{}: {} ({}; {})",
                        x.name,
                        crate::certificate::explain_text(
                            crate::certificate::Target::Riscv64,
                            &x.lits
                        ),
                        x.found.as_deref().unwrap_or_default(),
                        x.proof.how()
                    ))
                    .collect::<Vec<_>>()
            ),
        );
        slots_path = Some(slots);
    }
    let slots_s = slots_path
        .as_ref()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default();
    let lem_s = tmp.join("goals.lem").to_string_lossy().into_owned();
    let assumed: Vec<&str> = goals[..in_head]
        .iter()
        .filter(|x| !x.proof.proved())
        .map(|x| x.name.as_str())
        .collect();
    if ok && !assumed.is_empty() {
        res.insert("verdict".into(), json!("accept (checker)"));
        res.insert(
            "note".into(),
            json!(format!(
                "the path checker accepts; goals without a Lean proof: {}; fill the slots in {slots_s} and name the proofs in {lem_s} (proof lean FILE THEOREM) for a theorem",
                assumed.join(", ")
            )),
        );
        return Ok(0);
    }
    if !ok && goals.iter().any(|x| x.found.is_some()) {
        res.insert(
            "goal_note".into(),
            json!(format!(
                "the checker could not decide the goals in {lem_s}: pass --lemmas {lem_s} to use them (a goal without a proof is assumed: verdict accept (checker)); the slots of the open ones are in {slots_s}"
            )),
        );
    }
    let cert = rel_cert(&lr.out).ok_or("no certificate printed")?;
    res.insert(
        "verdict".into(),
        json!(if ok { "accept" } else { "reject" }),
    );
    if let Some(p) = rel_line(&lr.out, "paths") {
        let nums: Vec<u64> = p
            .trim_matches(|c| c == '(' || c == ')')
            .split(',')
            .filter_map(|x| x.trim().parse().ok())
            .collect();
        if nums.len() == 2 {
            res.insert("paths_max".into(), json!(nums[0]));
            res.insert("paths".into(), json!(nums[1]));
        }
    }
    if let Some(u) = rel_line(&lr.out, "unis").and_then(|u| u.trim().parse::<u64>().ok()) {
        res.insert("uni_facts".into(), json!(u));
    }
    if let Some(a) = rel_line(&lr.out, "uniask") {
        // how the unary facts came: none needed (plain), asked for the undecided goals (`uniAsk`),
        // or every candidate (eager, also when rejected)
        res.insert("uni_from".into(), json!(a.trim()));
    }
    if let Some(u) = rel_line(&lr.out, "unasked") {
        // the undecided goal the point types gave no unary fact for
        res.insert("uni_unasked".into(), json!(u.trim()));
    }
    if typed && rel_line(&lr.out, "uniok").is_some_and(|u| u.trim() != "true") {
        res.insert("verdict".into(), json!("reject"));
        res.insert(
            "why".into(),
            json!(["the types at the cuts do not entail the unary facts"]),
        );
        return Ok(1);
    }
    let weaker = rel_line(&lr.out, "weaker").is_some_and(|w| w.trim() == "true");
    if typed {
        res.insert("pre_weaker".into(), json!(weaker));
    }
    res.insert(
        "blocks".into(),
        json!(rel_line(&lr.out, "blocks").is_some_and(|b| b.trim() == "true")),
    );
    res.insert("nodes".into(), json!(cert.matches("pcL :=").count()));
    let mut why: Vec<String> = lr
        .out
        .lines()
        .filter_map(|x| x.strip_prefix("REL why "))
        .map(|w| crate::certificate::explain_text(crate::certificate::Target::Riscv64, w))
        .collect();
    crate::equivalence::observe::stage1(
        &lr.out,
        res,
        &mut why,
        crate::certificate::Target::Riscv64,
    );
    res.insert("why".into(), json!(why));
    let cert_lean = tmp.join("cert.lean");
    write(&cert_lean, &format!("{cert}\n"))?;
    // the certificate as text: what to edit when it is rejected (then `--cert cert.txt`)
    match crate::certificate::format_certificate(
        &cert,
        crate::certificate::Target::Riscv64,
        Some(&l.labels),
        Some(&r.labels),
    ) {
        Ok(t) => {
            let p = tmp.join("cert.txt");
            write(&p, &t)?;
            res.insert("cert_text".into(), json!(p.to_string_lossy()));
        }
        Err(e) => {
            res.insert("cert_text_error".into(), json!(e));
        }
    }
    if !ok || !o.proves() {
        if ok {
            res.insert("cert".into(), json!(cert_lean.to_string_lossy()));
        }
        return Ok(if ok { 0 } else { 1 });
    }
    let good = g.prove(&cert, weaker, res)?;
    if !good {
        res.insert("verdict".into(), json!("not-proved"));
    }
    Ok(if good { 0 } else { 1 })
}

/// The ported Lean proposer (`crate::search`) on an untyped pair: the certificate (Lean source)
/// when its own check accepts one. Its precondition is the given entry facts (Lean terms), as
/// the Lean proposer's.
fn ported_search(
    o: &Opts,
    l: &Side,
    r: &Side,
    outs: &[u8],
    zone: u64,
    res: &mut Map<String, Value>,
) -> Option<String> {
    use crate::symbolic::term as tm;
    let mut pre = Vec::new();
    for f in &o.pre {
        let Some(t) = crate::certificate::LeanParser::new(f)
            .value()
            .and_then(|v| crate::certificate::tm_of_lean(&v))
            .ok()
            .and_then(|t| crate::search::of_t(&t))
        else {
            search_only(&format!("skipped (fact {f})"));
            return None;
        };
        pre.push(t);
    }
    // the facts of `--sext` and `--range`, as the Lean text above states them
    for x in o.sext.split(',').filter(|x| !x.trim().is_empty()) {
        let v = crate::search::var(u64::from(reg(x).ok()?));
        pre.push(tm::br(
            tm::BrOp::Beq,
            &v,
            &tm::rwop(tm::RWOp::Addw, &v, &tm::lit(0)),
        ));
    }
    for x in &o.range {
        let p: Vec<&str> = x.split(':').collect();
        let v = crate::search::var(u64::from(reg(p.first()?).ok()?));
        let lo = tm::lit(int0(p.get(1)?).ok()? as u64);
        let hi = tm::lit(int0(p.get(2)?).ok()? as u64);
        pre.push(tm::br(tm::BrOp::Bge, &v, &lo));
        pre.push(tm::br(tm::BrOp::Bge, &hi, &v));
    }
    let start = Instant::now();
    let (sl, sr) = match (
        crate::isa::rv64::search::Rv64::new(l),
        crate::isa::rv64::search::Rv64::new(r),
    ) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(e), _) | (_, Err(e)) => {
            res.insert("search".into(), json!({ "error": e }));
            return None;
        }
    };
    let out = crate::search::run(
        &sl,
        l.entry,
        &sr,
        r.entry,
        outs.iter().map(|&x| x as usize).collect(),
        zone,
        pre,
        false,
    );
    res.insert(
        "search".into(),
        json!({
            "found": out.cert.is_some(),
            "tries": out.stats.tries,
            "solved": out.stats.solved,
            "checks": out.stats.checks,
            "smt_queries": out.queries,
            "seconds": (start.elapsed().as_secs_f64() * 100.0).round() / 100.0,
            "why": out.why,
        }),
    );
    if std::env::var_os("REL_SEARCH_DEBUG").is_some() {
        eprintln!("search: {}", res["search"]);
        eprintln!("search cert: {:?}", out.cert);
        if std::env::var_os("REL_SEARCH_ONLY").is_some() {
            std::process::exit(0);
        }
    }
    out.cert
}

/// `REL_SEARCH_ONLY` (a screen of the ported search without Lean): stop here.
pub(crate) fn search_only(why: &str) {
    if std::env::var_os("REL_SEARCH_ONLY").is_some() {
        eprintln!("search: {{\"skipped\":{why:?}}}");
        std::process::exit(0);
    }
}
