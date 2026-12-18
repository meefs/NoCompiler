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
// Lean modules

pub(crate) fn code_def(name: &str, s: &Side, typed: bool) -> String {
    let ws: Vec<String> = s.words.iter().map(|w| format!("0x{w:08x}#32")).collect();
    let dom = if typed {
        format!(
            "def D{name} : Dom := [(fn{name}.entry, 4 * fn{name}.size)]\ndef e{name} : Word := fn{name}.entry\n"
        )
    } else {
        // the function and the functions it calls (run as part of it)
        let mut dom = vec![format!("(0x{:x}, {})", s.entry, s.size)];
        dom.extend(s.callees.iter().map(|c| format!("(0x{:x}, {})", c.0, c.1)));
        format!(
            "def D{name} : Dom := [{}]\ndef e{name} : Word := 0x{:x}\n",
            dom.join(", "),
            s.entry
        )
    };
    format!(
        "def code{name} : Code := ⟨0x{:x}#64, #[{}]⟩\n{dom}",
        s.base,
        ws.join(", ")
    )
}

/// The module header: imports, the typed exports, `codeL DL eL codeR DR eR`.
pub fn header(l: &Side, r: &Side, typed: bool, import: &str) -> String {
    let mut parts = vec![format!("import {import}")];
    if typed {
        parts.push("import NoCompiler.ISA.RV64.Typed.Checker.Soundness".into());
    }
    parts.push("set_option maxRecDepth 200000".into());
    parts.push("set_option maxHeartbeats 0".into());
    if typed {
        for s in [l, r] {
            if let Some((t, _, _)) = &s.export {
                parts.push(t.clone());
            }
        }
    }
    parts.extend([
        "namespace RelCheck".into(),
        "open NoCompiler NoCompiler.ISA.RV64 NoCompiler.Rel NoCompiler.ISA.RV64.Rel".into(),
        String::new(),
    ]);
    if typed {
        let (_, nl, il) = l.export.as_ref().unwrap();
        let (_, nr, ir) = r.export.as_ref().unwrap();
        parts.push(format!("open {nl} in\ndef sigL : Typed.Sig := sig_{il}"));
        parts.push(format!(
            "open {nl} in\ndef fnL : ISA.RV64.Typed.Fn := {{ fn_{il} with entry := 0x{:x}#64, size := {} }}", l.entry,l.size/4
        ));
        parts.push(format!("open {nr} in\ndef sigR : Typed.Sig := sig_{ir}"));
        parts.push(format!(
            "open {nr} in\ndef fnR : ISA.RV64.Typed.Fn := {{ fn_{ir} with entry := 0x{:x}#64, size := {} }}", r.entry,r.size/4
        ));
    }
    parts.push(code_def("L", l, typed));
    parts.push(code_def("R", r, typed));
    parts.join("\n") + "\n"
}

/// Run a relational Lean job with the existing per-path deadlines.
pub(crate) fn run_lean(path: &Path, native: bool, secs: Option<u64>) -> Run {
    run_lean_with_mem(path, native, secs, false)
}

pub(crate) fn run_lean_with_mem(
    path: &Path,
    native: bool,
    secs: Option<u64>,
    replacement: bool,
) -> Run {
    run_lean_with_extra(
        path,
        native,
        secs,
        replacement,
        lean_runtime::Extra {
            lean_args: vec![],
            lean_path: path.parent().and_then(hand_path),
        },
    )
}

pub(crate) fn run_lean_with_extra(
    path: &Path,
    native: bool,
    secs: Option<u64>,
    replacement: bool,
    extra: lean_runtime::Extra,
) -> Run {
    let memory = env_or("REL_MEM", if replacement { "4G" } else { "8G" });
    let wall = secs.map_or_else(
        || env_or("REL_TIMEOUT", "3600").parse().unwrap_or(3600),
        |secs| secs.saturating_add(60),
    );
    lean_runtime::run_with(
        &lean_dir(),
        path,
        if native { Mode::Build } else { Mode::Env },
        Limits {
            wall_secs: (wall != 0).then_some(wall),
            scope_secs: Some(secs.unwrap_or(wall)).filter(|&s| s != 0),
            memory: Some(&memory),
            ..Limits::default()
        },
        &extra,
    )
}

pub(crate) fn replacement_lean_failure(run: &Run) -> Option<&'static str> {
    match run.completion {
        Completion::Timeout | Completion::MemoryLimit | Completion::Stopped => {
            Some("resource-limit")
        }
        Completion::SpawnFailure => Some("tool-error"),
        _ => None,
    }
}

/// Record failure of theorem replay after the relational checker accepted.
pub(crate) fn record_proof_failure(
    res: &mut Map<String, Value>,
    run: &Run,
    audit: Option<&[String]>,
) -> u8 {
    let (reason, code) = match run.completion {
        Completion::Timeout => ("timeout", 5),
        Completion::MemoryLimit => ("memory-limit", 5),
        Completion::Stopped => ("stopped", 5),
        Completion::SpawnFailure => ("spawn-failure", 6),
        Completion::Failed => ("lean-error", 1),
        Completion::Success if audit.is_none() => ("missing-axiom-audit", 1),
        Completion::Success => ("theorem-not-established", 1),
    };
    // Some routes run the checker only inside the audited theorem. A failed
    // or interrupted proof supplies no separate checker verdict in that case.
    if res.get("verdict").and_then(Value::as_str) == Some("accept") {
        res.insert("checker_verdict".into(), json!("accept"));
    }
    res.insert("verdict".into(), json!("not-proved"));
    res.insert(
        "proof_failure".into(),
        json!({ "stage": "theorem", "reason": reason }),
    );
    if !res.contains_key("error") {
        let diagnostic = lean_diagnostic(&run.out).trim();
        if !diagnostic.is_empty() && !run.success() {
            res.insert("error".into(), json!(diagnostic));
        }
    }
    code
}

pub(crate) fn errors(out: &str) -> Vec<String> {
    out.lines()
        .filter(|l| {
            // `FILE:LINE:COL: error`
            l.split(": error").next().is_some_and(|pre| {
                pre != *l && pre.rsplit(':').take(2).all(|n| n.parse::<u64>().is_ok())
            })
        })
        .map(String::from)
        .collect()
}

/// The first Lean error, or a bounded UTF-8 suffix when no error line was printed.
pub(crate) fn lean_diagnostic(out: &str) -> &str {
    out.lines()
        .find(|line| line.contains("error"))
        .unwrap_or_else(|| {
            let mut start = out.len().saturating_sub(2000);
            while !out.is_char_boundary(start) {
                start += 1;
            }
            &out[start..]
        })
}

pub(crate) const PARTIAL_EQUIV: &str = "RelCheck.partial_equiv";
pub(crate) const TOTAL_EQUIV: &str = "RelCheck.total_equiv";
pub(crate) const PLACED_REFINEMENT: &str = "RelCheck.placed_refinement";
pub(crate) const TOTAL_EQUIV_LEFT: &str = "RelCheck.total_equiv_left";

pub(crate) fn path_policy(kernel: bool, hand: bool) -> AxiomPolicy<'static> {
    if hand && !kernel {
        AxiomPolicy::Native(&["native_decide", "bv_decide"])
    } else {
        relational_policy(kernel)
    }
}

pub(crate) fn relational_policy(kernel: bool) -> AxiomPolicy<'static> {
    if kernel {
        AxiomPolicy::Kernel
    } else {
        AxiomPolicy::Native(&["native_decide"])
    }
}

/// A theorem module checked (`prove_module`).
pub(crate) struct Proved {
    /// The theorem checked, with no error and only the policy's axioms.
    pub good: bool,
    pub run: Run,
    /// The axioms the theorem depends on (`None`: no audit printed).
    pub audit: Option<Vec<String>>,
}

/// The theorem stage shared by the relational paths (exact and approximate): `module` with the
/// axiom audit of `theorem` written to `tmp/Stage2.lean` and checked (natively unless
/// `kernel`); the report gets `kernel_seconds`, `mode`, `axioms`, `module` and the first error.
/// On a failure the caller records it with `record_proof_failure`.
pub(crate) fn prove_module(
    module: &str,
    theorem: &str,
    policy: AxiomPolicy<'_>,
    kernel: bool,
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<Proved, String> {
    prove_module_at(module, theorem, policy, kernel, tmp, None, res)
}

/// A native run of the module `path` whose imports are also looked up under `root` (the
/// modules of a split proof), its `.olean` written to `out` if given.
pub(crate) fn run_lean_in(path: &Path, root: &Path, out: Option<&Path>) -> Run {
    compile_module(path, root, out, true, false, Mode::Build)
}

/// Keep compiler output private until the caller accepts the named theorem's audit.
pub(crate) struct PendingProof {
    dir: tempfile::TempDir,
    source: PathBuf,
}

impl PendingProof {
    pub(crate) fn publish(
        self,
        theorem: &str,
        axioms: &[String],
        res: &mut Map<String, Value>,
    ) -> Result<(), String> {
        let object = self.dir.path().join("Stage2.olean");
        let digest = |p: &Path| -> Result<String, String> {
            let mut file = std::fs::File::open(p).map_err(|e| e.to_string())?;
            let mut hash = Sha256::new();
            std::io::copy(&mut file, &mut hash).map_err(|e| e.to_string())?;
            Ok(format!("{:x}", hash.finalize()))
        };
        let module = digest(&object)?;
        let source = std::fs::read_to_string(&self.source).map_err(|e| e.to_string())?;
        let imports = crate::api::reuse::local_imports(&source);
        let root = self.source.parent().ok_or("missing proof directory")?;
        let dependencies = imports
            .iter()
            .map(|name| {
                digest(&crate::api::reuse::dependency_path(root, name))
                    .map(|hash| (name.clone(), hash))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let hand = dependencies
            .iter()
            .find(|(n, _)| n == "NcCheck/Proof.olean")
            .map(|(_, h)| h);
        let bundle = crate::api::reuse::dependency_digest(&module, &dependencies);
        let manifest = self.source.with_extension("imports.json");
        std::fs::write(
            manifest,
            serde_json::to_vec(&imports).map_err(|e| e.to_string())?,
        )
        .map_err(|e| e.to_string())?;
        let receipt = json!({"theorem":theorem, "axioms":axioms,"hand_sha256":hand,"bundle_sha256":bundle,
            "source_sha256":digest(&self.source)?, "olean_sha256":module});
        std::fs::rename(object, self.source.with_extension("olean")).map_err(|e| e.to_string())?;
        res.insert("audited_module".into(), receipt);
        Ok(())
    }
}

pub(crate) fn invalidate_stage2(dir: &Path) -> Result<(), String> {
    for name in [
        "Stage2.olean",
        "Stage2.imports.json",
        "hand/NcCheck/Proof.olean",
        "RelSHead.olean",
    ] {
        if let Err(e) = std::fs::remove_file(dir.join(name))
            && e.kind() != std::io::ErrorKind::NotFound
        {
            return Err(e.to_string());
        }
    }
    Ok(())
}

pub(crate) fn run_stage2(
    path: &Path,
    native: bool,
    replacement: bool,
    imports: Option<&Path>,
) -> Result<(Run, Option<PendingProof>), String> {
    let root = path.parent().ok_or("missing proof workspace")?;
    // Earlier stages just produced the audited imports needed below.
    if let Err(e) = std::fs::remove_file(root.join("Stage2.olean"))
        && e.kind() != std::io::ErrorKind::NotFound
    {
        return Err(e.to_string());
    }
    let dir = tempfile::tempdir_in(root).map_err(|e| e.to_string())?;
    let out = dir.path().join("Stage2.olean");
    let run = compile_module(
        path,
        imports.unwrap_or(root),
        Some(&out),
        imports.is_some(),
        replacement,
        if native { Mode::Build } else { Mode::Env },
    );
    Ok((
        run,
        Some(PendingProof {
            dir,
            source: path.to_owned(),
        }),
    ))
}

fn hand_path(root: &Path) -> Option<PathBuf> {
    let hand = root.join("hand");
    hand.is_dir().then_some(hand)
}

fn compile_module(
    path: &Path,
    root: &Path,
    out: Option<&Path>,
    split: bool,
    replacement: bool,
    mode: Mode,
) -> Run {
    let memory = env_or("REL_MEM", if replacement { "4G" } else { "8G" });
    let wall: u64 = env_or("REL_TIMEOUT", "3600").parse().unwrap_or(3600);
    let mut root_arg = std::ffi::OsString::from("--root=");
    root_arg.push(root);
    let mut lean_args = vec![root_arg];
    if let Some(out) = out {
        lean_args.push("-o".into());
        lean_args.push(out.into());
    }
    lean_runtime::run_with(
        &lean_dir(),
        path,
        mode,
        Limits {
            wall_secs: (wall != 0).then_some(wall),
            scope_secs: Some(wall).filter(|&s| s != 0),
            memory: Some(&memory),
            ..Limits::default()
        },
        &lean_runtime::Extra {
            lean_args,
            lean_path: split.then(|| root.to_owned()).or_else(|| hand_path(root)),
        },
    )
}

/// A native proof in modules under `tmp`, each checked on its own: `head` (the definitions;
/// module `RelSHead`), one module per part theorem (`RelSPart{k}`, `prelude` then the theorem;
/// `REL_SPLIT_JOBS` at once, default 4), and `Stage2` importing them all with `prelude`,
/// `body` and the axiom audit, which covers the parts' proofs transitively. A part that fails
/// is named in the report (`error`), and `Stage2` is not run.
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_split(
    head: &str,
    prelude: &str,
    parts: &[(String, String)],
    body: &str,
    theorem: &str,
    policy: AxiomPolicy<'_>,
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<Proved, String> {
    let started = Instant::now();
    let write = |name: &str, text: &str| -> Result<PathBuf, String> {
        let f = tmp.join(format!("{name}.lean"));
        std::fs::write(&f, text).map_err(|e| e.to_string())?;
        Ok(f)
    };
    let failed = |name: &str, run: Run, res: &mut Map<String, Value>| {
        let diag = errors(&run.out)
            .first()
            .cloned()
            .unwrap_or_else(|| lean_diagnostic(&run.out).to_string());
        res.insert("error".into(), json!(format!("{name}: {diag}")));
        res.insert("failed_part".into(), json!(name));
        Proved {
            good: false,
            run,
            audit: None,
        }
    };
    // the head's imports in every module too: Lake loads the compiled code of the modules it
    // resolves (`RelSHead` it does not), and without it `native_decide` runs the checker in the
    // interpreter
    let lib: String = head
        .lines()
        .filter(|l| l.starts_with("import "))
        .map(|l| format!("{l}\n"))
        .collect();
    // The split proof imports all its parts from the same private root.
    for relative in crate::api::reuse::local_imports(head) {
        let dest = tmp.join(&relative);
        if let Some(parent) = dest.parent() {
            std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
        std::fs::copy(tmp.join("hand").join(&relative), dest).map_err(|e| e.to_string())?;
    }
    let fh = write("RelSHead", head)?;
    let run = run_lean_in(&fh, tmp, Some(&tmp.join("RelSHead.olean")));
    let mut secs = Map::new();
    secs.insert("RelSHead".into(), json!(run.secs));
    if !run.success() {
        res.insert("part_seconds".into(), Value::Object(secs));
        return Ok(failed("RelSHead", run, res));
    }
    let files = parts
        .iter()
        .enumerate()
        .map(|(k, (_, thm))| {
            write(
                &format!("RelSPart{k}"),
                &format!("{lib}import RelSHead\n{prelude}{thm}\nend RelCheck\n"),
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let jobs: usize = env_or("REL_SPLIT_JOBS", "4").parse().unwrap_or(4).max(1);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let runs = std::sync::Mutex::new(Vec::<(usize, Run)>::new());
    std::thread::scope(|sc| {
        for _ in 0..jobs.min(parts.len()) {
            sc.spawn(|| {
                loop {
                    let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(f) = files.get(k) else { break };
                    let out = tmp.join(format!("RelSPart{k}.olean"));
                    let run = run_lean_in(f, tmp, Some(&out));
                    let ok = run.success();
                    runs.lock().unwrap().push((k, run));
                    if !ok {
                        // the rest is not needed: stop handing out parts
                        next.store(files.len(), std::sync::atomic::Ordering::Relaxed);
                    }
                }
            });
        }
    });
    let mut runs = runs.into_inner().unwrap();
    runs.sort_by_key(|(k, _)| *k);
    let mut bad = None;
    for (k, run) in runs {
        secs.insert(parts[k].0.clone(), json!(run.secs));
        if !run.success() && bad.is_none() {
            bad = Some((k, run));
        }
    }
    res.insert("part_seconds".into(), Value::Object(secs));
    if let Some((k, run)) = bad {
        return Ok(failed(&parts[k].0, run, res));
    }
    let imports: String = (0..parts.len())
        .map(|k| format!("import RelSPart{k}\n"))
        .collect();
    let module = format!("{lib}import RelSHead\n{imports}{prelude}{body}\nend RelCheck\n");
    let p = prove_module_at(&module, theorem, policy, false, tmp, Some(tmp), res)?;
    res.insert(
        "kernel_seconds".into(),
        json!(started.elapsed().as_secs_f64()),
    );
    Ok(p)
}

/// `prove_module`, the module's imports also looked up under `root` if given.
pub(crate) fn prove_module_at(
    module: &str,
    theorem: &str,
    policy: AxiomPolicy<'_>,
    kernel: bool,
    tmp: &Path,
    root: Option<&Path>,
    res: &mut Map<String, Value>,
) -> Result<Proved, String> {
    let f2 = tmp.join("Stage2.lean");
    let evidence = Evidence { theorem, policy };
    std::fs::write(&f2, evidence.module(module)).map_err(|e| e.to_string())?;
    let (run, pending) = run_stage2(&f2, !kernel, false, root)?;
    res.insert("kernel_seconds".into(), json!(run.secs));
    let errs = errors(&run.out);
    let audit = evidence.report(&run);
    res.insert(
        "mode".into(),
        json!(if kernel { "kernel" } else { "native" }),
    );
    let mut ax_list = audit.clone().unwrap_or_default();
    ax_list.sort();
    ax_list.dedup();
    res.insert("axioms".into(), json!(ax_list));
    res.insert("module".into(), json!(f2.to_string_lossy()));
    if let Some(e) = errs.first() {
        res.insert("error".into(), json!(e));
    }
    let good = evidence.accepts(&run, audit.as_deref()) && errs.is_empty();
    if good && let Some(proof) = pending {
        proof.publish(evidence.theorem, audit.as_deref().unwrap_or_default(), res)?;
    }
    Ok(Proved { good, run, audit })
}

/// The search stage shared by the relational paths: `text` written to `file` and run; the
/// report gets `seconds_key`. `None` (a `lean-error` verdict recorded) when no `REL verdict`
/// line was printed, else the run and the verdict.
pub(crate) fn search_module(
    file: &Path,
    text: &str,
    seconds_key: &str,
    res: &mut Map<String, Value>,
) -> Result<Option<(Run, bool)>, String> {
    std::fs::write(file, text).map_err(|e| e.to_string())?;
    let run = run_lean(file, true, None);
    res.insert(seconds_key.into(), json!(run.secs));
    let Some(verdict) = rel_line(&run.out, "verdict") else {
        res.insert("verdict".into(), json!("lean-error"));
        res.insert("error".into(), json!(lean_diagnostic(&run.out)));
        return Ok(None);
    };
    let ok = verdict.trim() == "true";
    Ok(Some((run, ok)))
}

pub(crate) fn write(p: &Path, s: &str) -> Result<(), String> {
    std::fs::write(p, s).map_err(|e| format!("{}: {e}", p.display()))
}

// ---------------------------------------------------------------------------------------------
// The precondition from the signature

pub(crate) fn sig_of(s: &Side) -> Option<sigpre::SigPre> {
    if !s.signed {
        return None;
    }
    let text = std::fs::read_to_string(&s.src).ok()?;
    sigpre::from_asm(&text, Some(&s.func)).ok()
}

/// The signature's byte capabilities as DAG regions, with their write permission (two read-only
/// regions may alias), and whether more than one is read-only.
pub(crate) fn sig_regions(s: &Side) -> Option<(Vec<String>, bool)> {
    let p = sig_of(s)?;
    let regs = p
        .regions
        .iter()
        .map(|(r, o, n, w)| format!("({r}, {}, {n}, {w})", *o as i64))
        .collect();
    Some((regs, p.regions.iter().filter(|c| !c.3).count() > 1))
}

/// The stack zone as a DAG region (writable).
pub(crate) fn stack_region(zone: u64) -> String {
    format!("(2, -{zone}, {zone}, true)")
}

/// Both sides have a typed export, so the shared-graph theorems can be stated under the
/// signatures (`Rel.DagSig`): both functions memory safe, terminating, and equivalent.
pub(crate) fn typed_pair(l: &Side, r: &Side) -> bool {
    l.export.is_some() && r.export.is_some()
}

/// The typed exports are small enough for the Lean type checks within the budget (the export of
/// a few-hundred-instruction function runs to megabytes, and its check takes too long).
pub(crate) const SAFE_EXPORT_MAX: usize = 1_000_000;

pub(crate) fn safe_size_ok(l: &Side, r: &Side, res: &mut Map<String, Value>) -> bool {
    let n: usize = [l, r]
        .iter()
        .filter_map(|s| s.export.as_ref().map(|e| e.0.len()))
        .sum();
    if n > SAFE_EXPORT_MAX {
        res.insert(
            "safe_note".into(),
            json!(format!(
                "typed exports of {n} bytes: the Lean type checks are skipped (limit {SAFE_EXPORT_MAX}); the theorem shows equivalence only"
            )),
        );
        return false;
    }
    true
}

/// Seconds for the attempt at the theorem under the signatures (`REL_SAFE_SECS`, default 180).
pub(crate) fn safe_secs() -> u64 {
    env_or("REL_SAFE_SECS", "180").parse().unwrap_or(180)
}

/// Both sides carry a signature, but the memory-safety checker rejected one of them (no typed
/// export): say so, since the theorem then shows equivalence only.
pub(crate) fn note_unsafe(l: &Side, r: &Side, res: &mut Map<String, Value>) {
    if typed_pair(l, r) || sig_of(l).is_none() || sig_of(r).is_none() {
        return;
    }
    let who: Vec<&str> = [("left", l), ("right", r)]
        .iter()
        .filter(|(_, s)| s.export.is_none())
        .map(|(w, _)| *w)
        .collect();
    res.insert("safe".into(), json!(false));
    res.insert(
        "safe_error".into(),
        json!(format!(
            "the memory-safety checker rejects the {} function; the theorem shows equivalence only",
            who.join(" and ")
        )),
    );
}

/// The theorems that turn a shared-graph check into total equivalence under the signatures.
/// `n`: the normalizing checker (with rules and input bounds).
pub(crate) fn safe_thms(n: bool) -> String {
    let (extra, call) = if n {
        (
            "theorem inputs_ok : C.inputs.all (NoCompiler.ISA.RV64.Rel.DagSig.sigInputOk fnL.sig) = true := by native_decide\n",
            "NoCompiler.ISA.RV64.Rel.DagSig.dagN_equiv_of_typed chkL chkR rfl rfl (by decide) (by decide) rules_valid dagN_ok reg_ok inputs_ok",
        )
    } else {
        (
            "",
            "NoCompiler.ISA.RV64.Rel.DagSig.dag_equiv_of_typed chkL chkR rfl rfl (by decide) (by decide) dag_ok reg_ok",
        )
    };
    format!(
        "
theorem chkL : fnL.check codeL = true := by native_decide
theorem chkR : fnR.check codeR = true := by native_decide
theorem reg_ok : NoCompiler.ISA.RV64.Rel.DagSig.sigRegionsOk fnL.sig C.regions = true := by native_decide
{extra}
/-- Both functions finish, meet their signatures (so both are memory safe), and agree on what
    the caller observes. -/
theorem total_equiv (T : Typed.TokEnv) (s : State) (a b : Logic.Val × Typed.TokFp)
    (heL : Entry DL eL s) (hpL : fnL.sig.Pre T a.1 a.2 s)
    (heR : Entry DR eR (s.setPc eR)) (hpR : fnR.sig.Pre T b.1 b.2 (s.setPc eR)) :
    (∃ sL sR, Run codeL DL s sL ∧ Run codeR DR (s.setPc eR) sR) ∧
    (∀ sL, Run codeL DL s sL → (fnL.sig.spec T).Done a s sL) ∧
    (∀ sR, Run codeR DR (s.setPc eR) sR → (fnR.sig.spec T).Done b (s.setPc eR) sR) ∧
    (∀ sL sR, Run codeL DL s sL → Run codeR DR (s.setPc eR) sR → (⟨C.outs, C.zone⟩ : Obs).Eq s sL sR) :=
  {call} s a b heL hpL heR hpR
"
    )
}

/// The signature's input ranges as DagN `Inputs` entries.
pub(crate) fn sig_inputs(s: &Side) -> Vec<String> {
    let Some(p) = sig_of(s) else { return vec![] };
    let mut b: Vec<_> = p.bounds.iter().collect();
    b.sort();
    b.iter()
        .map(|((r, o), m)| format!("({r}, {o}#64, {m})"))
        .collect()
}

/// Audit both artifact checks together with the original typed theorem.
pub(crate) const BOUND_TYPED: &str = "RelCheck.bound_typed";
pub(crate) const BIND_IMPORTS: &str =
    "import NoCompiler.Deployment.ELF.FilePath\nimport NoCompiler.Deployment.Binding.ObjectCode\n";

pub(crate) fn bind_typed(opts: &Opts, thms: &mut String, theorem: &str) {
    thms.push_str(&opts.artifact_checks);
    thms.push_str(&format!("\ntheorem bound_typed : bindsL = true ∧ bindsR = true ∧ (type_of% {theorem}) := ⟨by nocompiler_kernel, by nocompiler_kernel, {theorem}⟩\n"));
}

pub(crate) fn typed_placement<'a>(
    opts: &Opts,
    isa: nocompiler_format::relocatable::Isa,
    head: &'a str,
    thms: &mut String,
    theorem: &'static str,
) -> Result<(std::borrow::Cow<'a, str>, &'static str), String> {
    use nocompiler_format::relocatable::Isa;
    if opts.typed_images.is_none() {
        return Ok((head.into(), theorem));
    }
    if theorem != TOTAL_EQUIV_LEFT {
        return Err("typed image binding requires an original-signature proof".into());
    }
    if !opts.require_refinement {
        bind_typed(opts, thms, theorem);
        return Ok((format!("{BIND_IMPORTS}{head}").into(), BOUND_TYPED));
    }
    let (module, proof) = match isa {
        Isa::Rv64 => (
            "RV64Canonical",
            include_str!("../isa/rv64/placement.lean.in"),
        ),
        Isa::AArch64 => (
            "AArch64Canonical",
            include_str!("../isa/aarch64/placement.lean.in"),
        ),
        Isa::Thumb => (
            "ThumbFramed",
            include_str!("../isa/armv7em/placement.lean.in"),
        ),
    };
    thms.push_str(&opts.artifact_checks);
    thms.push_str(proof);
    Ok((
        format!("import NoCompiler.Deployment.ELF.FilePath\nimport NoCompiler.Deployment.Binding.ObjectCode\nimport NoCompiler.Deployment.Binding.{module}\n{head}").into(),
        PLACED_REFINEMENT,
    ))
}

#[cfg(test)]
mod stage2_tests {
    use super::*;

    #[test]
    fn kernel_stage2_publishes_a_compiled_module() {
        if std::env::var_os("NOCOMPILER_LEAN_TESTS").as_deref() != Some("1".as_ref()) {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let mut report = Map::new();
        let result = prove_module(
            "import Lean\ntheorem verified : True := trivial\n",
            "verified",
            AxiomPolicy::Kernel,
            true,
            tmp.path(),
            &mut report,
        )
        .unwrap();
        assert!(result.good, "{}", result.run.diagnostic());
        assert!(tmp.path().join("Stage2.olean").is_file());
        assert!(report["audited_module"]["bundle_sha256"].is_string());
    }
}
