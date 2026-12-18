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
// The shared-graph checker (`ISA.RV64.Rel.Dag`)

pub(crate) fn prove_dag(
    o: &Opts,
    l: &Side,
    r: &Side,
    outs: &str,
    zone: u64,
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<bool, String> {
    let mut regs: Vec<String> = o
        .region
        .iter()
        .map(|x| region(x))
        .collect::<Result<_, _>>()?;
    note_unsafe(l, r, res);
    let mut from_sig = false;
    if o.region.is_empty() {
        if let Some((rg, _)) = sig_regions(l) {
            regs = rg;
            from_sig = true;
            res.insert("regions_from".into(), json!("signature"));
        }
    }
    if zone > 0 {
        regs.push(stack_region(zone));
    }
    let dec = if o.kernel {
        "decide +kernel"
    } else {
        "native_decide"
    };
    // typed pair, regions from the signature: first the theorem under the signatures (both
    // memory safe and equivalent), else the plain one
    let safe_try = typed_pair(l, r) && from_sig && !o.kernel && safe_size_ok(l, r, res);
    for safe in if safe_try {
        vec![true, false]
    } else {
        vec![false]
    } {
        let import = if safe {
            "NoCompiler.ISA.RV64.Rel.Dag.Signature"
        } else {
            "NoCompiler.ISA.RV64.Rel.Dag.Sound"
        };
        let mut body = header(l, r, safe, import)
            + &format!(
                "open NoCompiler.ISA.RV64.Rel.Dag

def C : DagCert := {{ outs := {outs}, zone := {zone}, regions := [{}] }}

theorem dag_ok : dagCheck codeL DL eL codeR DR eR C = true := by {dec}

/-- Any two finished runs from the same entry state, where the regions are disjoint (pairs with
    a writable member), end observably equal (results `outs`, memory outside the stack zone). -/
theorem partial_equiv : PartialEquiv codeL DL eL codeR DR eR (RegionsOk C.regions) ⟨C.outs, C.zone⟩ :=
  dag_sound dag_ok
",
                regs.join(", ")
            );
        if safe {
            body += &safe_thms(false);
        }
        body += "end RelCheck\n";
        let f = tmp.join(if safe { "DagSafe.lean" } else { "Dag.lean" });
        let theorem = if safe { TOTAL_EQUIV } else { PARTIAL_EQUIV };
        let evidence = Evidence {
            theorem,
            policy: relational_policy(o.kernel),
        };
        write(&f, &evidence.module(&body))?;
        let lr = run_lean(&f, !o.kernel, if safe { Some(safe_secs()) } else { None });
        let errs = errors(&lr.out);
        let axs = evidence.report(&lr).filter(|a| !a.is_empty());
        let good = evidence.accepts(&lr, axs.as_deref()) && errs.is_empty();
        res.insert(
            if safe { "safe_seconds" } else { "dag_seconds" }.into(),
            json!(lr.secs),
        );
        if safe && !good {
            // not both type-checked (or the regions are not the signature's): the plain theorem
            res.insert("safe".into(), json!(false));
            if let Some(e) = errs.first() {
                res.insert("safe_error".into(), json!(e));
            }
            continue;
        }
        res.insert("dag".into(), json!(if good { "proved" } else { "failed" }));
        if good {
            res.insert(
                "proof".into(),
                json!(if safe { "total" } else { "partial" }),
            );
            if safe {
                res.insert("safe".into(), json!(true));
            }
            res.insert(
                "mode".into(),
                json!(if o.kernel { "kernel" } else { "native" }),
            );
            res.insert("module".into(), json!(f.to_string_lossy()));
            res.insert(
                "pre".into(),
                json!(if safe {
                    "the left signature (both functions type-checked)".to_string()
                } else {
                    format!("regions disjoint: [{}]", regs.join(", "))
                }),
            );
        } else if let Some(e) = errs.first() {
            res.insert("dag_error".into(), json!(e));
        }
        return Ok(good);
    }
    Ok(false)
}

// ---------------------------------------------------------------------------------------------
// Lemmas: named Lean proofs, else bv_decide / omega, else a sorry slot

pub(crate) const LEMMA_IMPORTS: [&str; 2] = [
    "import NoCompiler.ISA.RV64.Machine",
    "import Std.Tactic.BVDecide",
];
pub(crate) const AUTO_TACTICS: [(&str, &str); 2] = [
    (
        "bv_decide",
        "intros\n  try simp only [NoCompiler.mulhUU] at *\n  bv_decide",
    ),
    ("omega", "intros\n  bv_omega"),
];

pub(crate) struct RuleInfo {
    pub(crate) name: String,
    pub(crate) nvars: usize,
    pub(crate) hyps: Vec<(usize, u128)>,
    pub(crate) term: String,
    pub(crate) prop: String,
    pub(crate) named: bool,
}

pub(crate) fn rule_infos(lemmas: &[rules::Lemma]) -> Result<Vec<RuleInfo>, String> {
    lemmas
        .iter()
        .map(|lm| {
            Ok(RuleInfo {
                name: lm.name.clone(),
                nvars: lm.vars.len(),
                hyps: lm.hyps.iter().map(|(v, n)| (*v, *n)).collect(),
                term: rules::lean_rule(lm).map_err(|e| format!("{}: {e}", lm.name))?,
                prop: rules::lean_prop(lm),
                named: lm.proof.is_some(),
            })
        })
        .collect()
}

/// Try each tactic of AUTO_TACTICS on a lemma (REL_LEMMA_SECS seconds each, default 300): the
/// compiled module import and the tactic, or the reasons.
pub(crate) fn auto_lemma(
    name: &str,
    prop: &str,
    tmp: &Path,
) -> Result<Result<(String, String), Vec<String>>, String> {
    auto_prove(
        &format!("RelLemma.{name}"),
        prop,
        &LEMMA_IMPORTS,
        &AUTO_TACTICS,
        AxiomPolicy::Native(&["bv_decide"]),
        &format!("lemma_{name}"),
        tmp,
        true,
    )
}

/// The tactics tried on a goal of the path checker (`Rel/HandGoal.lean`): `bv_decide` only for
/// native proofs (its axiom is not the kernel's).
pub(crate) const GOAL_TACTICS: [(&str, &str); 2] = [
    (
        "bv_decide",
        "goal_unfold\n  bv_decide (config := { timeout := 240 })",
    ),
    ("omega", "goal_unfold\n  bv_omega"),
];

/// Try each tactic on `theorem : prop` (REL_LEMMA_SECS seconds each, default 300): the
/// compiled module import and the tactic, or the reasons.
#[allow(clippy::too_many_arguments)]
pub(crate) fn auto_prove(
    theorem: &str,
    prop: &str,
    imports: &[&str],
    tactics: &[(&str, &str)],
    policy: AxiomPolicy<'static>,
    stem: &str,
    tmp: &Path,
    compiled: bool,
) -> Result<Result<(String, String), Vec<String>>, String> {
    let secs: u64 = env_or("REL_LEMMA_SECS", "300").parse().unwrap_or(300);
    let mut why = Vec::new();
    // `NoCompiler.ISA.RV64` exists only when an RV64 module is imported (a goal's statement,
    // `HandGoal` over fully qualified terms, imports none)
    let opens = if imports.iter().any(|i| i.contains(".RV64")) {
        "open NoCompiler NoCompiler.ISA.RV64"
    } else {
        "open NoCompiler"
    };
    for (tname, tac) in tactics {
        let evidence = Evidence { theorem, policy };
        let thm = format!("theorem {theorem} : {prop} := by\n  {tac}\n");
        let f = tmp.join(format!("{stem}_{tname}.lean"));
        write(
            &f,
            &evidence.module(&format!("{}\n{opens}\n\n{thm}", imports.join("\n"))),
        )?;
        let lr = if compiled {
            let object = f.with_extension("olean");
            let mut root = std::ffi::OsString::from("--root=");
            root.push(tmp);
            run_lean_with_extra(
                &f,
                false,
                Some(secs),
                false,
                lean_runtime::Extra {
                    lean_args: vec![root, "-o".into(), object.into_os_string()],
                    lean_path: None,
                },
            )
        } else {
            run_lean(&f, false, Some(secs))
        };
        let errs: Vec<&str> = lr
            .out
            .lines()
            .filter(|l| l.starts_with("error") || l.contains(": error"))
            .collect();
        let axs = evidence.report(&lr);
        let bad = axs
            .as_ref()
            .map(|a| evidence.policy.unexpected(a))
            .unwrap_or_default();
        if evidence.accepts(&lr, axs.as_deref()) && errs.is_empty() && !lr.out.contains("sorry") {
            let proof = if compiled {
                format!("import {stem}_{tname}")
            } else {
                thm
            };
            return Ok(Ok((proof, tname.to_string())));
        }
        let reason =
            if lr.completion == Completion::Timeout || lr.rc == 143 && lr.secs >= secs as f64 {
                format!("stopped after {secs} s")
            } else if let Some(e) = errs.first() {
                let e = e.split_once("error: ").map(|x| x.1).unwrap_or(e);
                e.chars().take(160).collect()
            } else if !bad.is_empty() {
                format!("axioms {bad:?}")
            } else {
                lr.diagnostic().chars().take(160).collect()
            };
        why.push(format!("{tname}: {reason}"));
    }
    Ok(Err(why))
}

/// A Lean file with a `sorry` slot per lemma no tactic proved.
pub(crate) fn write_slots(
    lemfile: &str,
    open: &[(String, String, Vec<String>)],
    tmp: &Path,
) -> Result<PathBuf, String> {
    let base = Path::new(lemfile)
        .file_name()
        .unwrap()
        .to_string_lossy()
        .into_owned();
    let stem = Path::new(lemfile)
        .file_stem()
        .unwrap()
        .to_string_lossy()
        .into_owned();
    let f = tmp.join(format!("{stem}.slots.lean"));
    let fname = f.file_name().unwrap().to_string_lossy().into_owned();
    let mut parts = vec![
        LEMMA_IMPORTS.join("\n"),
        String::new(),
        format!("/-! Proof slots for the lemmas of `{base}` that have no Lean proof and"),
        "that `bv_decide` and `omega` did not prove. Replace each `sorry` with a proof, put this"
            .into(),
        format!("file next to `{base}`, and add `(proof lean {fname} NAME)`"),
        "to each lemma; `nocompiler equiv dev lemmas FILE.lem --lean-check` checks the statements. -/"
            .into(),
        String::new(),
        "open NoCompiler NoCompiler.ISA.RV64".into(),
        String::new(),
    ];
    for (name, prop, why) in open {
        parts.push(format!("-- {name}: tried {}", why.join("; ")));
        parts.push(format!("theorem {name} : {prop} := by\n  sorry\n"));
    }
    write(&f, &parts.join("\n"))?;
    Ok(f)
}

/// A Lean proof that each rule is valid, from its lemma's theorem `RelLemma.NAME`.
pub(crate) fn rules_valid(rs: &[RuleInfo]) -> String {
    if rs.is_empty() {
        return "theorem rules_valid : ∀ r ∈ rules, r.Valid := by\n  intro r hr; simp [rules] at hr\n".into();
    }
    let cases: Vec<String> = rs
        .iter()
        .map(|r| {
            let args: Vec<String> = (0..r.nvars).map(|i| format!("(env {i})")).collect();
            let hs: Vec<String> = r
                .hyps
                .iter()
                .map(|(v, n)| format!("(h ({v}, {n}) (by simp))"))
                .collect();
            format!(
                "  · intro env h; exact RelLemma.{} {} {}",
                r.name,
                args.join(" "),
                hs.join(" ")
            )
        })
        .collect();
    format!(
        "theorem rules_valid : ∀ r ∈ rules, r.Valid := by\n  intro r hr\n  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr\n  rcases hr with {}\n{}\n",
        vec!["rfl"; rs.len()].join(" | "),
        cases.join("\n")
    )
}

pub(crate) fn load_lemma_file(f: &str) -> Result<Vec<rules::Lemma>, String> {
    let src = std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?;
    let dir = Path::new(f).parent().unwrap_or(Path::new("."));
    let mut lemmas = rules::parse(&src, dir).map_err(|e| format!("{f}: {e}"))?;
    rules::check_lemmas(&mut lemmas);
    Ok(lemmas)
}

/// The normalizing shared-graph checker (`ISA.RV64.Rel.DagN`) with the rules of `--lemmas`: "proved" (a
/// theorem through `dagN_sound`), "accepted" (the checker accepts; some lemma has no Lean proof),
/// or None.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_dagn(
    o: &Opts,
    l: &Side,
    r: &Side,
    outs: &str,
    zone: u64,
    regs: &[String],
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<Option<&'static str>, String> {
    // DagN evaluates its checker with native_decide. Leave kernel requests to the path checker.
    if o.kernel {
        return Ok(None);
    }
    note_unsafe(l, r, res);
    let ins = sig_inputs(l);
    let lemmas = match &o.lemmas {
        Some(f) => load_lemma_file(f)?,
        None => vec![],
    };
    let rs = rule_infos(&lemmas)?;
    let proofs = if rs.iter().any(|r| r.named) {
        rules::audit_rules(false, &lemmas, &crate::equivalence::lean_dir(), tmp)?;
        (
            vec!["import NcCheck.Proof".to_string()],
            String::new(),
            lemmas
                .iter()
                .filter(|l| l.proof.is_some())
                .map(|l| l.name.clone())
                .collect::<Vec<_>>(),
        )
    } else {
        (vec![], String::new(), vec![])
    };
    let module_root = tmp.join("hand");
    std::fs::create_dir_all(&module_root).map_err(|e| e.to_string())?;
    let mut auto = Vec::new();
    let mut open = Vec::new();
    let mut how = Map::new();
    for ri in &rs {
        if proofs.2.contains(&ri.name) {
            how.insert(ri.name.clone(), json!("named Lean proof"));
            continue;
        }
        match auto_lemma(&ri.name, &ri.prop, &module_root)? {
            Ok((thm, tac)) => {
                auto.push(thm);
                how.insert(ri.name.clone(), json!(tac));
            }
            Err(why) => {
                open.push((ri.name.clone(), ri.prop.clone(), why));
                how.insert(ri.name.clone(), json!("open"));
            }
        }
    }
    if !rs.is_empty() {
        res.insert("lemma_proofs".into(), Value::Object(how));
    }
    let slots = if open.is_empty() {
        None
    } else {
        Some(write_slots(o.lemmas.as_deref().unwrap(), &open, tmp)?)
    };
    if let Some(s) = &slots {
        res.insert("lemma_slots".into(), json!(s.to_string_lossy()));
    }
    let theorem = open.is_empty();
    let mk_head = |typed: bool, import: &str| -> String {
        let mut head = header(l, r, typed, import);
        if theorem && !rs.is_empty() {
            // the lemmas' proofs go before RelCheck's namespace; their imports at the top
            let mut imps: Vec<String> = Vec::new();
            for i in proofs.0.iter().cloned().chain(auto.iter().cloned()) {
                if !imps.contains(&i) && !head.lines().any(|line| line == i) {
                    imps.push(i);
                }
            }
            let text = &proofs.1;
            head = imps.join("\n")
                + "\n"
                + &head.replacen(
                    "namespace RelCheck",
                    &format!("{text}\n\nnamespace RelCheck"),
                    1,
                );
        }
        head
    };
    let terms: Vec<&str> = rs.iter().map(|r| r.term.as_str()).collect();
    let core = format!(
            "open NoCompiler.ISA.RV64.Rel.DagN

def rules : List Rule := [{}]
def C : DagCertN := {{ outs := {outs}, zone := {zone}, regions := [{}], inputs := [{}], rules := rules }}

theorem dagN_ok : dagCheckN codeL DL eL codeR DR eR C = true := by native_decide
",
        terms.join(", "),
        regs.join(", "),
        ins.join(", ")
    );
    let partial = "
/-- Any two finished runs from the same entry state, where the regions are disjoint (pairs with a
    writable member) and the input words are within their bounds, end observably equal (results
    `outs`, memory outside the stack zone). -/
theorem partial_equiv : PartialEquiv codeL DL eL codeR DR eR (PreN C) ⟨C.outs, C.zone⟩ :=
  dagN_sound rules_valid dagN_ok
";
    // typed pair, regions and bounds from the signature: first the theorem under the signatures
    // (both memory safe and equivalent)
    if theorem
        && typed_pair(l, r)
        && o.region.is_empty()
        && sig_regions(l).is_some()
        && safe_size_ok(l, r, res)
    {
        let body = mk_head(true, "NoCompiler.ISA.RV64.Rel.Dag.Signature")
            + &core
            + &rules_valid(&rs)
            + partial
            + &safe_thms(true)
            + "end RelCheck\n";
        let f = tmp.join("DagNSafe.lean");
        let evidence = Evidence {
            theorem: TOTAL_EQUIV,
            policy: AxiomPolicy::Native(&["native_decide", "bv_decide"]),
        };
        write(&f, &evidence.module(&body))?;
        let lr = run_lean_with_extra(
            &f,
            true,
            Some(safe_secs()),
            false,
            lean_runtime::Extra {
                lean_path: Some(module_root.clone()),
                ..Default::default()
            },
        );
        let errs = errors(&lr.out);
        res.insert("safe_seconds".into(), json!(lr.secs));
        let axs = evidence.report(&lr);
        let good = evidence.accepts(&lr, axs.as_deref()) && errs.is_empty();
        if good {
            res.insert("dagn".into(), json!("proved"));
            res.insert("proof".into(), json!("total"));
            res.insert("safe".into(), json!(true));
            res.insert("mode".into(), json!("native"));
            res.insert("module".into(), json!(f.to_string_lossy()));
            res.insert("dagn_inputs".into(), json!(ins.len()));
            res.insert("dagn_rules".into(), json!(rs.len()));
            res.insert(
                "pre".into(),
                json!("the left signature (both functions type-checked)"),
            );
            return Ok(Some("proved"));
        }
        res.insert("safe".into(), json!(false));
        if let Some(e) = errs.first() {
            res.insert("safe_error".into(), json!(e));
        }
    }
    let mut body = mk_head(false, "NoCompiler.ISA.RV64.Rel.Dag.NRun") + &core;
    if theorem {
        body += &rules_valid(&rs);
        body += partial;
    }
    body += "end RelCheck\n";
    let evidence = Evidence {
        theorem: PARTIAL_EQUIV,
        policy: AxiomPolicy::Native(&["native_decide", "bv_decide"]),
    };
    if theorem {
        body = evidence.module(&body);
    }
    let f = tmp.join("DagN.lean");
    write(&f, &body)?;
    let lr = run_lean_with_extra(
        &f,
        true,
        None,
        false,
        lean_runtime::Extra {
            lean_path: Some(module_root.clone()),
            ..Default::default()
        },
    );
    let errs = errors(&lr.out);
    res.insert("dagn_seconds".into(), json!(lr.secs));
    res.insert("dagn_inputs".into(), json!(ins.len()));
    res.insert("dagn_rules".into(), json!(rs.len()));
    res.insert("dagn_module".into(), json!(f.to_string_lossy()));
    if let Some(e) = errs.first() {
        res.insert("dagn_error".into(), json!(e));
    }
    let ok = lr.success() && errs.is_empty();
    if ok && theorem {
        let axs = evidence.report(&lr);
        let bad = axs
            .as_ref()
            .map(|a| evidence.policy.unexpected(a))
            .unwrap_or_default();
        if evidence.accepts(&lr, axs.as_deref()) {
            res.insert("dagn".into(), json!("proved"));
            res.insert("proof".into(), json!("partial"));
            res.insert("mode".into(), json!("native"));
            res.insert("module".into(), json!(f.to_string_lossy()));
            res.insert(
                "pre".into(),
                json!(format!(
                    "regions disjoint: [{}]; input bounds: [{}]",
                    regs.join(", "),
                    ins.join(", ")
                )),
            );
            return Ok(Some("proved"));
        }
        res.insert("dagn".into(), json!("failed"));
        res.insert(
            "dagn_error".into(),
            json!(if bad.is_empty() {
                "missing or invalid axiom report".to_string()
            } else {
                format!("unexpected axioms: {bad:?}")
            }),
        );
        return Ok(None);
    }
    res.insert(
        "dagn".into(),
        json!(if ok { "accepted" } else { "rejected" }),
    );
    if ok {
        let names: Vec<&str> = open.iter().map(|x| x.0.as_str()).collect();
        res.insert(
            "dagn_note".into(),
            json!(format!(
                "dagCheckN accepts; lemmas without a Lean proof: {}; fill the slots in {} for a theorem",
                names.join(", "),
                slots.map(|s| s.to_string_lossy().into_owned()).unwrap_or_default()
            )),
        );
        return Ok(Some("accepted"));
    }
    Ok(None)
}

#[cfg(test)]
mod compiled_lemma_tests {
    use super::*;

    #[test]
    fn successful_auto_lemma_is_importable() {
        if std::env::var_os("NOCOMPILER_LEAN_TESTS").as_deref() != Some("1".as_ref()) {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let (import, _) = auto_lemma("commute", "∀ x y : BitVec 8, x + y = y + x", tmp.path())
            .unwrap()
            .unwrap();
        let named = tmp.path().join("NcCheck/Proof.lean");
        std::fs::create_dir_all(named.parent().unwrap()).unwrap();
        write(&named, "theorem named : True := trivial\n").unwrap();
        let run = run_lean_in(&named, tmp.path(), Some(&named.with_extension("olean")));
        assert!(run.success(), "{}", run.diagnostic());
        let consumer = tmp.path().join("Consumer.lean");
        write(
            &consumer,
            &format!(
                "{import}\nimport NcCheck.Proof\nexample := RelLemma.commute\nexample := named\n"
            ),
        )
        .unwrap();
        let run = run_lean_in(&consumer, tmp.path(), None);
        assert!(run.success(), "{}", run.diagnostic());
    }
}
