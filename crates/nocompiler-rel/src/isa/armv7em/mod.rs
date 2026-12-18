//! ARMv7E-M / Thumb-2 pairs for `nocompiler equiv prove` / `nocompiler-rel prove`:
//! the same Stage 1 / Stage 2 pipeline as AArch64 (`isa::aarch64`), backed by the Lean Thumb-2
//! relational checker (`NoCompiler.ISA.Armv7EM.Rel`) and certificate inference
//! (`NoCompiler.ISA.Armv7EM.Rel.Infer`).
//!
//! * The target comes from the linked ELF32 (`e_machine = 40`, `EM_ARM`) of both sides,
//!   `--target thumb`, or assembly detection.
//! * Stage 1 (compiled Lean): the certificate (given with `--cert`, or proposed by
//!   `ISA.Armv7EM.Rel.infer`), its check, and rejection explanations (`ISA.Armv7EM.Rel.explain`).
//! * Stage 2: the theorem `ISA.Armv7EM.Rel.PartialEquiv prof codeL DL eL codeR DR eR
//!   (ISA.Armv7EM.Rel.Pre prof cert) (ISA.Armv7EM.Rel.obsOf cert)`, by the library tactics
//!   (`NoCompiler.Tactic`: `nocompiler_table`, one kernel check per entry of the refutation table,
//!   and `nocompiler_kernel`), each part in the kernel (`--kernel`) or by `native_decide`
//!   (`set_option nocompiler.native true`).
//!
//! Nothing here is trusted: the verdict is a Lean theorem whose axioms are checked.

pub mod inference;
pub(crate) mod search;

use nocompiler_proof::axioms::Evidence;
use serde_json::{Map, Value, json};
use std::path::Path;

use crate::checker::general::{GoalItem, auto_goal, goals_head, load_goals, write_goal_files};
use crate::equivalence::{Opts, Side};

/// `EM_ARM`.
pub const EM_ARM: u16 = 40;

/// Is this linked side a Thumb-2 (`EM_ARM` ELF32) image?
pub fn is_thumb(s: &Side) -> bool {
    crate::isa::aarch64::machine(s) == Some(EM_ARM)
}

/// The result registers: `--outs` in AAPCS32 names (`r0,r1`, `sp`, `lr`, `ip`, `fp`);
/// RISC-V's default `a0` is `r0`.
pub fn outs(o: &Opts) -> Result<Vec<u8>, String> {
    let text = o.outs.as_deref().unwrap_or("r0");
    text.split(',')
        .filter(|x| !x.trim().is_empty())
        .map(|x| {
            let trimmed = x.trim();
            nocompiler_typed::target::Target::Thumb
                .parse_reg(trimmed)
                .map(|r| r.0)
                .ok_or_else(|| format!("--outs: unknown Thumb register {trimmed}"))
        })
        .collect()
}

/// Conservative stack frame bytes from Thumb `push` / `sub sp, #imm` instructions, rounded up to
/// 8 (AAPCS32 public stack alignment).
pub fn frame_bytes(s: &Side) -> u64 {
    let lo = ((s.entry.saturating_sub(s.base)) / 2) as usize;
    let hi = (lo + (s.size / 2) as usize).min(s.halfwords.len());
    let mut n = 0u64;
    let mut i = lo.min(hi);
    while i < hi {
        let hw = s.halfwords[i];
        if hw >= 0xE800 {
            if i + 1 < hi {
                let hw2 = s.halfwords[i + 1];
                // STMDB sp!, {reglist} (0xE92D <reglist>)
                if hw == 0xE92D {
                    n += 4 * u64::from(hw2.count_ones());
                }
            }
            i += 2;
        } else {
            // SUB (SP minus immediate) T1: 1011 0000 1 imm7 (0xB080..=0xB0FF)
            if (hw & 0xFF80) == 0xB080 {
                n += 4 * u64::from(hw & 0x7F);
            } else if (hw & 0xFE00) == 0xB400 {
                // PUSH {reglist[, lr]} T1: 1011 010 M reglist[7:0]
                n += 4 * u64::from((hw & 0x01FF).count_ones());
            }
            i += 1;
        }
    }
    n.div_ceil(8) * 8
}

fn profile_expr(l: &Side, r: &Side) -> &'static str {
    if l.thumb_dsp || r.thumb_dsp {
        "ISA.Armv7EM.Profile.withDsp"
    } else {
        "ISA.Armv7EM.Profile.base"
    }
}

fn code_def(name: &str, s: &Side) -> String {
    let hws: Vec<String> = s
        .halfwords
        .iter()
        .map(|h| format!("0x{h:04x}#16"))
        .collect();
    // the function and the functions it calls (run as part of it)
    let dom: Vec<String> = std::iter::once((s.entry, s.size))
        .chain(s.callees.iter().map(|c| (c.0, c.1)))
        .map(|(a, n)| format!("(0x{a:x}#32, {n})"))
        .collect();
    format!(
        "def code{name} : ISA.Armv7EM.Code := ⟨0x{:x}#32, #[{}]⟩\n\
         def D{name} : ISA.Armv7EM.Dom32 := [{}]\n\
         def e{name} : ISA.Armv7EM.Addr32 := 0x{:x}#32\n",
        s.base,
        hws.join(", "),
        dom.join(", "),
        s.entry
    )
}

fn header(l: &Side, r: &Side) -> String {
    format!(
        "import NoCompiler.ISA.Armv7EM.Rel.Infer\n\
         import NoCompiler.Rel.Checker.Gen.Observe\n\
         import NoCompiler.ISA.Armv7EM.Rel.Frame\n\
         import NoCompiler.Tactic\n\
         set_option maxRecDepth 200000\n\
         set_option maxHeartbeats 0\n\
         namespace RelCheck\n\
         open NoCompiler NoCompiler.Rel\n\n\
         def prof : ISA.Armv7EM.Profile := {}\n\n\
         {}\n{}\n",
        profile_expr(l, r),
        code_def("L", l),
        code_def("R", r)
    )
}

/// Use the existing Thumb type checker to produce indexed proof records.
pub(crate) fn export(s: &mut Side, tag: &str, tmp: &Path) -> Result<(), String> {
    let file = tmp.join(format!("{tag}.export.lean"));
    if file.exists() {
        std::fs::remove_file(&file).map_err(|e| e.to_string())?;
    }
    let result = crate::equivalence::typed_command()?
        .arg("check")
        .arg(&s.src)
        .arg("--image")
        .arg(&s.elf)
        .arg("--export-lean")
        .arg(&file)
        .output()
        .map_err(|e| e.to_string())?;
    if !result.status.success() {
        let reason = if result.stderr.is_empty() {
            &result.stdout
        } else {
            &result.stderr
        };
        return Err(format!(
            "{tag} Thumb typed export failed ({}): {}",
            result.status,
            String::from_utf8_lossy(reason).trim()
        ));
    }
    let text = std::fs::read_to_string(file).map_err(|e| e.to_string())?;
    let ns = text
        .lines()
        .find_map(|l| l.strip_prefix("namespace "))
        .ok_or("invalid Thumb export")?;
    let body = text
        .lines()
        .filter(|l| !l.starts_with("import "))
        .collect::<Vec<_>>()
        .join("\n");
    s.export = Some((body, ns.to_owned(), s.func.clone()));
    s.signed = true;
    Ok(())
}

fn typed_header(name: &str, s: &Side) -> Result<String, String> {
    let (_, ns, id) = s.export.as_ref().ok_or("missing Thumb typed record")?;
    let namespace = format!("{ns}_{name}");

    Ok(format!(
        "\nopen {namespace} in\ndef fn{name} : ISA.Armv7EM.Typed.Fn := {{ fn_{id} with entry := e{name} }}\n"
    ))
}

/// Stage 2: prove `RelCheck.partial_equiv` by the library tactics, in the kernel (`--kernel`) or
/// by `native_decide`.
fn prove_cert(
    o: &Opts,
    l: &Side,
    r: &Side,
    cert: &str,
    // `frame F`; the header with the goals proved by hand
    (frame, hand): (Option<u64>, Option<&str>),
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<u8, String> {
    let typed = o.typed_images.is_some();
    let mut thms = if o.kernel {
        String::new()
    } else {
        "set_option nocompiler.native true\n".to_string()
    };
    if !o.kernel && frame.is_none() {
        thms += &format!("@[irreducible] def cert : Cert := {cert}\n\n");
        thms += &crate::equivalence::path::Path::linked(
            crate::certificate::Target::Thumb,
            hand.is_some(),
        );
    } else if o.kernel {
        let (main, ents) = crate::equivalence::split_table(cert)?;
        for (k, e) in ents.iter().enumerate() {
            thms += &format!("def ref_{k} : List (Tm × Bool) × List Logic.Cert := {e}\n");
        }
        thms += &format!("\ndef cert : Cert := {main}\n\n");
        thms += "theorem tab_ok : TableOk cert.table := by nocompiler_table\n\
             theorem rel_ok : ISA.Armv7EM.Rel.checkV prof codeL DL eL codeR DR eR cert = true := by nocompiler_kernel\n\
             theorem partial_equiv : ISA.Armv7EM.Rel.PartialEquiv prof codeL DL eL codeR DR eR (ISA.Armv7EM.Rel.Pre prof cert)\n    \
             (ISA.Armv7EM.Rel.obsOf cert) := ISA.Armv7EM.Rel.checkV_sound rel_ok tab_ok\n";
    } else if let Some(f) = frame {
        let name = if typed {
            "framed_equiv"
        } else {
            "partial_equiv"
        };
        let (chk, snd, harg) = if hand.is_some() {
            ("checkHF", "checkHF_sound rel_ok hand_ok", " hand")
        } else {
            ("checkF", "checkF_sound rel_ok", "")
        };
        thms += &format!(
            "@[irreducible] def cert : Cert := {cert}\n\n\
             theorem rel_ok : ISA.Armv7EM.Rel.{chk} prof {f} codeL DL eL codeR DR eR cert{harg} = true := by nocompiler_kernel\n\
             theorem {name} : ISA.Armv7EM.Rel.PartialEquivF prof {f} codeL DL eL codeR DR eR (ISA.Armv7EM.Rel.Pre prof cert)\n    \
             (ISA.Armv7EM.Rel.obsOf cert) := ISA.Armv7EM.Rel.{snd}\n"
        );
    }
    let mut head = hand.map_or_else(|| header(l, r), str::to_string);
    if typed {
        let mut prefix = String::new();
        for (name, side) in [("L", l), ("R", r)] {
            let (body, ns, _) = side.export.as_ref().ok_or("missing Thumb export")?;
            prefix += &body.replace(ns, &format!("{ns}_{name}"));
            prefix.push('\n');
            head += &typed_header(name, side)?;
        }
        head = head.replacen(
            "namespace RelCheck",
            &format!("{prefix}\nnamespace RelCheck"),
            1,
        );
        head = format!("import NoCompiler.ISA.Armv7EM.Rel.Memory\n{head}");
        let coverage = if frame.is_some() {
            head = format!("import NoCompiler.ISA.Armv7EM.Rel.BorrowFrame\n{head}");
            "framed_equiv
    (coversBorrowedFrame typedLeft rfl (by nocompiler_kernel))
    (coversBorrowedFrame typedRight rfl (by nocompiler_kernel))"
        } else {
            "partial_equiv (fun _ _ _ _ _ _ _ run => run) (fun _ _ _ _ _ _ _ run => run)"
        };
        thms += &include_str!("typed.lean.in").replace("@COVERAGE@", coverage);
    }
    let base = if typed {
        crate::equivalence::TOTAL_EQUIV_LEFT
    } else {
        crate::equivalence::PARTIAL_EQUIV
    };
    let (head, theorem) = crate::equivalence::typed_placement(
        o,
        nocompiler_format::relocatable::Isa::Thumb,
        &head,
        &mut thms,
        base,
    )?;
    let module = format!("{head}{thms}\nend RelCheck\n");
    let f2 = tmp.join("Stage2.lean");
    let evidence = Evidence {
        theorem,
        policy: crate::equivalence::path_policy(o.kernel, hand.is_some()),
    };
    std::fs::write(&f2, evidence.module(&module)).map_err(|e| e.to_string())?;
    let (lr, pending) = crate::equivalence::run_stage2(&f2, !o.kernel, false, None)?;
    res.insert("kernel_seconds".into(), json!(lr.secs));
    let errs = crate::equivalence::errors(&lr.out);
    let axs = evidence.report(&lr);
    res.insert(
        "mode".into(),
        json!(if o.kernel { "kernel" } else { "native" }),
    );
    let mut ax_list = axs.clone().unwrap_or_default();
    ax_list.sort();
    ax_list.dedup();
    res.insert("axioms".into(), json!(ax_list));
    let good = evidence.accepts(&lr, axs.as_deref()) && errs.is_empty();
    if good && let Some(proof) = pending {
        proof.publish(evidence.theorem, axs.as_deref().unwrap_or_default(), res)?;
    }
    res.insert(
        "proof".into(),
        json!(if !good {
            "failed"
        } else if typed {
            "total-left"
        } else {
            "partial"
        }),
    );
    if good && typed && frame.is_some() {
        res.remove("assumptions");
        res.insert("frame_condition_verified".into(), json!(true));
    }
    res.insert("theorem".into(), json!(evidence.theorem));
    res.insert("module".into(), json!(f2.to_string_lossy()));
    if let Some(e) = errs.first() {
        res.insert("error".into(), json!(e));
    }
    Ok(if good {
        0
    } else {
        crate::equivalence::record_proof_failure(res, &lr, axs.as_deref())
    })
}

/// The Thumb-2 relational checker: returns exit code (0 accept/proved, 1 reject, 2 error).
pub fn general(
    o: &Opts,
    l: &Side,
    r: &Side,
    outs: &[u8],
    zone: u64,
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<u8, String> {
    let zone = if o.zone.is_some() || zone > 0 {
        zone
    } else {
        frame_bytes(l).max(frame_bytes(r))
    };
    res.insert("zone".into(), json!(zone));
    if o.require_typed && o.typed_images.is_none() {
        return Err("Thumb typed proof requires binary annotations".into());
    }
    if o.approx.is_some() {
        return Err("Thumb does not support approximate proofs".into());
    }
    res.insert("typed".into(), json!(o.typed_images.is_some()));
    res.insert(
        "profile".into(),
        json!(if l.thumb_dsp || r.thumb_dsp {
            "armv7e-m+dsp"
        } else {
            "armv7-m"
        }),
    );

    let outs_lean = format!(
        "[{}]",
        outs.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    );
    let given_pre = o
        .pre
        .iter()
        .map(|p| crate::certificate::pre_term(p, crate::certificate::Target::Thumb))
        .collect::<Result<Vec<_>, _>>()?;
    let pre = format!("([{}] : List Tm)", given_pre.join(", "));
    let outs64: Vec<u64> = outs.iter().map(|&x| u64::from(x)).collect();
    let prepare = format!(
        "fun (X : Cert) => {{ X with outs := (X.outs ++ ({outs_lean} : List Reg)).eraseDups, pre := X.pre ++ {pre}{cut_pre} }}",
        // the given entry facts at every cut too (entry values are fixed; the checker
        // re-establishes them at each cut from the entry's)
        cut_pre = if given_pre.is_empty() {
            String::new()
        } else {
            format!(", cuts := X.cuts.map fun (C : Cut) => {{ C with facts := {pre} ++ C.facts }}")
        }
    );
    // `frame F` in a given certificate: `checkF`, the theorem `PartialEquivF F`, its assumption
    // listed in the report
    let mut frame: Option<u64> = None;
    let make = if let Some(cf) = &o.cert {
        let text = std::fs::read_to_string(cf)
            .map_err(|e| format!("{cf}: {e}"))?
            .trim()
            .to_string();
        let gv = if text.starts_with('{') {
            text
        } else {
            match crate::certificate::parse_certificate(
                &text,
                crate::certificate::Target::Thumb,
                Some(outs64),
                Some(zone),
                Some(&l.labels),
                Some(&r.labels),
            ) {
                Ok(c) => {
                    if c.frame.is_some() && o.kernel {
                        res.insert("verdict".into(), json!("cert-error"));
                        res.insert(
                            "error".into(),
                            json!("Thumb-2: `frame` needs native mode (not --kernel)"),
                        );
                        return Ok(2);
                    }
                    frame = c.frame;
                    c.cert
                }
                Err(e) => {
                    res.insert("verdict".into(), json!("cert-error"));
                    res.insert("error".into(), json!(e));
                    return Ok(2);
                }
            }
        };
        // a cut at an address that is not an instruction: never reached (fast `cert-error`)
        let bad = crate::search::misplaced_cuts(search::Thumb::new, l, r, &gv);
        if !bad.is_empty() {
            res.insert("verdict".into(), json!("cert-error"));
            res.insert("error".into(), json!(bad.join("; ")));
            return Ok(2);
        }
        crate::isa::aarch64::search::FRAME
            .store(frame.unwrap_or(0), std::sync::atomic::Ordering::Relaxed);
        // `REL_CERT_EXPLAIN=1`: the Rust port's check of the given certificate, with its reasons
        // (the frame's facts and, framed, the entry facts `withEntry` adds)
        if std::env::var_os("REL_CERT_EXPLAIN").is_some() {
            use crate::symbolic::term::{BrOp, Tm, bnot, br, lit, mk};
            let ule = |a: &crate::symbolic::term::P, b: &crate::symbolic::term::P| {
                bnot(&br(BrOp::Bltu, b, a))
            };
            let pre_p: Vec<_> = if frame.is_some() {
                (0..15u64)
                    .map(|r| ule(&mk(Tm::Var(r)), &lit(0xffff_ffff)))
                    .chain(std::iter::once(ule(&lit(zone), &mk(Tm::Var(13)))))
                    .collect()
            } else {
                vec![]
            };
            let e = crate::search::explain_given(search::Thumb::new, l, r, &gv, &[], &pre_p);
            eprintln!("rust explain: {e}");
            if std::env::var_os("REL_SEARCH_ONLY").is_some() {
                std::process::exit(0);
            }
            res.insert("rust_explain".into(), e);
        }
        if let Some(f) = frame {
            res.insert(
                "assumptions".into(),
                json!([format!(
                    "frame {f}: a str/strh/strb/strd through a base other than sp misses [sp, sp + {f}) (the function's own frame after its prologue)"
                )]),
            );
        }
        // `REL_STAGE1_NOCHECK=1` (native mode): stage 1 only prepares and prints the given
        // certificate; stage 2's `native_decide` (compiled) is the check (stage 1 runs the checker
        // in the interpreter, slow on a loop with many paths)
        // native mode: the check with the goals proved by hand (`hand`, `--lemmas`), each
        // decision logged (the goal a rejection leaves open, those undecided after `--goal-secs`)
        let chk = if !o.kernel && std::env::var_os("REL_STAGE1_NOCHECK").is_some() {
            "true".to_string()
        } else if o.kernel {
            "ISA.Armv7EM.Rel.check prof codeL DL eL codeR DR eR X0".into()
        } else if frame.is_some() {
            "(decide (X0.zone < 2 ^ 32) && why0.isNone)".to_string()
        } else {
            "why0.isNone".to_string()
        };
        // native mode: `logged`'s check as one timed traversal (`Obs.checkStatsR`), its numbers
        // and its first failure printed (`REL stats`, `REL fail`)
        let observe = if o.kernel || std::env::var_os("REL_STAGE1_NOCHECK").is_some() {
            "let why0 : Option NoCompiler.Rel.Gen.Fail := none".to_string()
        } else {
            let (isa, x) = match frame {
                Some(f) => (
                    format!("((ISA.Armv7EM.Rel.isa prof).framed ISA.Armv7EM.Rel.frameWrT {f})"),
                    "(ISA.Armv7EM.Rel.withEntry X0)",
                ),
                None => ("(ISA.Armv7EM.Rel.isa prof)".to_string(), "X0"),
            };
            format!(
                "let S ← NoCompiler.Rel.Gen.Obs.Stats.new\n  \
                 let t0 ← IO.monoNanosNow\n  \
                 let (segs, why0) ← NoCompiler.Rel.Gen.Obs.checkStatsR {isa} (NoCompiler.Rel.Gen.Obs.statDec S (NoCompiler.ISA.RV64.Rel.logDec log (decH hand (NoCompiler.Rel.Gen.Obs.statRef S (refutesT ({x}).table ({x}).search))))) S ISA.Armv7EM.Rel.keepRegs codeL DL (eL.zeroExtend 64) codeR DR (eR.zeroExtend 64) {x}\n  \
                 NoCompiler.Rel.Gen.Obs.report S segs why0 ((← IO.monoNanosNow) - t0)"
            )
        };
        format!(
            "let X0 : Cert := {gv}\n  let X0 := ({prepare}) X0\n  \
             {observe}\n  \
             let ok0 := {chk}\n  \
             let X := if ok0 && {k} then ISA.Armv7EM.Rel.withTable prof codeL DL eL codeR DR eR X0 else X0\n  \
             let ok := ok0",
            k = o.kernel
        )
    } else if let Some(cert) = if o.infer != "lean" {
        // the given facts as search terms (none given as Lean source)
        let pre: Option<Vec<crate::symbolic::term::P>> = o
            .pre
            .iter()
            .map(|p| {
                if p.trim_start().starts_with('(') {
                    return None;
                }
                crate::certificate::parse_expr(
                    p,
                    &std::collections::BTreeMap::new(),
                    crate::certificate::Target::Thumb,
                )
                .ok()
                .and_then(|t| crate::search::of_t(&t))
            })
            .collect();
        crate::search::ported_search(search::Thumb::new, o.kernel, l, r, outs, zone, &pre, res)
    } else {
        None
    } {
        // the ported Lean search found a certificate its own check accepts: Lean checks it once
        res.insert("inference".into(), json!("rust"));
        res.insert("candidates".into(), json!(1));
        format!(
            "let X0 : Cert := {cert}\n  let X0 := ({prepare}) X0\n  \
             let ok0 := ISA.Armv7EM.Rel.check prof codeL DL eL codeR DR eR X0\n  \
             let X := if ok0 && {k} then ISA.Armv7EM.Rel.withTable prof codeL DL eL codeR DR eR X0 else X0\n  \
             let ok := ok0",
            k = o.kernel
        )
    } else if o.infer != "lean" {
        // the Rust proposer (samples of the lifted code) by default; the Lean check decides (the
        // Lean proposer only with `--infer lean`)
        let start = std::time::Instant::now();
        let proposed = crate::isa::armv7em::inference::propose(l, r, outs, zone);
        res.insert(
            "propose_seconds".into(),
            json!(start.elapsed().as_secs_f64()),
        );
        match proposed {
            Err(reason) => {
                res.insert(
                    "inference_failure".into(),
                    json!({"code": reason.code, "message": reason.message}),
                );
                res.insert("inference".into(), json!("rust"));
                res.insert("candidates".into(), json!(0));
                res.insert("verdict".into(), json!("reject"));
                res.insert(
                    "why".into(),
                    json!([format!("no Rust certificate proposed: {}", reason.message)]),
                );
                return Ok(1);
            }
            Ok(candidates) => {
                res.insert("inference".into(), json!("rust"));
                let candidates = candidates
                    .iter()
                    .map(|text| {
                        crate::certificate::parse_certificate_lean(
                            crate::certificate::Target::Thumb,
                            text,
                            Some(outs64.clone()),
                            Some(zone),
                            Some(&l.labels),
                            Some(&r.labels),
                        )
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                res.insert("candidates".into(), json!(candidates.len()));
                // (every candidate: their checks take seconds, the Lean search can take far longer)
                format!(
                    "let candidates : List Cert := [{}]
  let prepare : Cert → Cert := {prepare}
  let (XR, okR) := candidates.foldl (fun acc cand =>
    if acc.2 then acc else
    let Y := ISA.Armv7EM.Rel.houdini prof (prepare cand) codeL DL eL codeR DR eR 8
    (Y, ISA.Armv7EM.Rel.check prof codeL DL eL codeR DR eR Y))
    (prepare {{ outs := [], zone := {zone} }}, false)
  IO.println s!\"REL inference rust\"
  let (X, ok) := if okR then
      ((if {} then ISA.Armv7EM.Rel.withTable prof codeL DL eL codeR DR eR XR else XR), true)
    else (XR, false)",
                    candidates.join(", "),
                    o.kernel,
                )
            }
        }
    } else {
        res.insert("inference".into(), json!("lean"));
        format!(
            "let (X, ok) := ISA.Armv7EM.Rel.infer prof codeL DL eL codeR DR eR {outs_lean} {zone} {pre} {}",
            o.kernel
        )
    };
    // goals proved by hand (`--lemmas` `(goal …)` items), the goal a rejection leaves open and
    // those undecided after `--goal-secs` (docs/implementation/relational-checker.md §9): a given
    // certificate in native mode. Stage 1 stops after `REL_STAGE1_SECS` (default 840 s) there,
    // its goals kept.
    let goal_mode = o.cert.is_some() && !o.kernel;
    if o.lemmas.is_some() && !goal_mode {
        return Err("--lemmas on Thumb-2: goals need a given certificate in native mode".into());
    }
    let mut goals = if goal_mode {
        load_goals(o, tmp)?
    } else {
        vec![]
    };
    let mk_head = |goals: &[GoalItem]| -> Result<String, String> {
        let base = format!(
            "import NoCompiler.ISA.RV64.Rel.Certificate.Infer\n{}",
            header(l, r)
        );
        if goals.is_empty() {
            Ok(base + "def hand : HandRefs := []\n")
        } else {
            goals_head(&base, goals)
        }
    };
    let goal_secs = o.goal_secs.unwrap_or(60);
    let (watch, logged_end) = if goal_mode {
        (
            format!(
                "let log ← NoCompiler.ISA.RV64.Rel.GoalLog.new\n  \
                 let stop ← IO.mkRef false\n  {}",
                if goal_secs == 0 {
                    String::new()
                } else {
                    format!("let _ ← IO.asTask (NoCompiler.ISA.RV64.Rel.watchGoals log {goal_secs} stop) .dedicated")
                }
            ),
            "stop.set true\n  \
             if !ok then\n    \
               if let some e ← log.last.get then IO.println s!\"REL goal {NoCompiler.ISA.RV64.Rel.litsLean e}\""
                .to_string(),
        )
    } else {
        ("pure ()".to_string(), "pure ()".to_string())
    };
    let stage1_secs = goal_mode.then(|| {
        std::env::var("REL_STAGE1_SECS")
            .ok()
            .and_then(|x| x.parse().ok())
            .unwrap_or(840u64)
    });
    let mut head = mk_head(&goals)?;
    let mut in_head = goals.len();
    let mut round = 0u32;
    let (lr, ok) = loop {
        let stage1 = format!(
            "{head}\n\
             #eval show IO Unit from do\n  \
               let start ← IO.monoNanosNow\n  \
               {watch}\n  \
               {make}\n  \
               {logged_end}\n  \
               let elapsed := (← IO.monoNanosNow) - start\n  \
               IO.println s!\"REL search_ns {{elapsed}}\"\n  \
               IO.println s!\"REL verdict {{ok && {}}}\"\n  \
               IO.println s!\"REL cert {{X.toLean}}\"\n  \
               IO.println \"REL end\"\n  \
               if !ok && {explain_on} then\n    \
                 for l in {explain} do IO.println s!\"REL why {{l}}\"\n\
             end RelCheck\n",
            if o.kernel {
                "ISA.Armv7EM.Rel.checkV prof codeL DL eL codeR DR eR X"
            } else {
                "true"
            },
            // the full re-exploration of the reasons: only without the first failure as data (a
            // given certificate in native mode prints it), or on request (`REL_EXPLAIN_FULL=1`)
            explain_on =
                o.kernel || o.cert.is_none() || std::env::var_os("REL_EXPLAIN_FULL").is_some(),
            // the reasons on the checker's ISA (with the frame's facts and the entry facts)
            explain = match frame {
                Some(f) => format!(
                    "ISA.Armv7EM.Rel.explainWith ((ISA.Armv7EM.Rel.isa prof).framed ISA.Armv7EM.Rel.frameWrT {f}) codeL DL eL codeR DR eR (ISA.Armv7EM.Rel.withEntry X)"
                ),
                None => "ISA.Armv7EM.Rel.explain prof codeL DL eL codeR DR eR X".into(),
            },
        );
        let f1 = tmp.join("Stage1.lean");
        std::fs::write(&f1, &stage1).map_err(|e| e.to_string())?;
        let lr = crate::equivalence::run_lean(&f1, true, stage1_secs);
        res.insert("infer_seconds".into(), json!(lr.secs));
        if let Some(ns) =
            crate::equivalence::rel_line(&lr.out, "search_ns").and_then(|s| s.parse::<u64>().ok())
        {
            res.insert("lean_search_seconds".into(), json!(ns as f64 / 1e9));
        }
        let verdict = crate::equivalence::rel_line(&lr.out, "verdict").map(|v| v.trim() == "true");
        // a named proof that does not state its goal (or does not check) is an error
        if in_head > 0 {
            let errs = crate::equivalence::errors(&lr.out);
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
        // the goals found: each one undecided after `goal_secs` s, and the one a rejection left
        // open; each tried with the tactics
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
        if verdict == Some(false) {
            if let Some(lits) = crate::equivalence::rel_line(&lr.out, "goal") {
                found.push((
                    "goal".into(),
                    lits.to_string(),
                    format!("the goal the rejection left open (round {})", round + 1),
                ));
            }
        }
        let mut again = false;
        for (kind, lits, why) in found {
            if goals.iter().any(|x| x.lits == lits) {
                continue;
            }
            let name = format!("{kind}_{}", goals.len() + 1);
            let proof = auto_goal(&name, &lits, o.kernel, tmp)?;
            // checked again with the goal while `--goal-rounds` allows, or (a few times) when
            // a tactic proved it
            again |= round < o.goal_rounds || proof.proved() && round < o.goal_rounds + 8;
            goals.push(GoalItem {
                name,
                lits,
                proof,
                found: Some(why),
            });
        }
        if verdict != Some(true) && again {
            round += 1;
            in_head = goals.len();
            head = mk_head(&goals)?;
            continue;
        }
        break (lr, verdict);
    };
    res.insert("goal_rounds".into(), json!(round));
    // the report: how each goal is proved, the goal files (`goals.lem`, the `sorry` slots)
    if !goals.is_empty() {
        let how: Map<String, Value> = goals
            .iter()
            .map(|x| (x.name.clone(), json!(x.proof.how())))
            .collect();
        res.insert("lemma_proofs".into(), Value::Object(how));
    }
    if goals.iter().any(|x| x.found.is_some() || !x.proof.proved()) {
        let (lem, slots) = write_goal_files(o.lemmas.as_deref(), &goals, tmp)?;
        res.insert("goals_file".into(), json!(lem.to_string_lossy()));
        res.insert("lemma_slots".into(), json!(slots.to_string_lossy()));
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
                            nocompiler_typed::target::Target::Thumb,
                            &x.lits
                        ),
                        x.found.as_deref().unwrap_or_default(),
                        x.proof.how()
                    ))
                    .collect::<Vec<_>>()
            ),
        );
    }
    let Some(ok) = ok else {
        if matches!(
            lr.completion,
            nocompiler_proof::lean_runtime::Completion::Timeout
        ) {
            res.insert("verdict".into(), json!("timeout"));
            crate::equivalence::observe::stage1_partial(&lr.out, res);
            res.insert(
                "error".into(),
                json!(format!(
                    "stage 1 stopped after {} s; the goals undecided by then are in goals_file",
                    stage1_secs.unwrap_or_default()
                )),
            );
            return Ok(5);
        }
        let err = crate::equivalence::lean_diagnostic(&lr.out);
        res.insert("verdict".into(), json!("lean-error"));
        res.insert("error".into(), json!(err));
        return Ok(2);
    };
    // Stage 2 with `hand` when goals are used (all proved), else none
    let hand = if goals.is_empty() {
        None
    } else if goals.iter().all(|x| x.proof.proved()) {
        Some(head.clone())
    } else {
        if ok {
            res.insert("verdict".into(), json!("accept"));
            res.insert("proof".into(), json!("open-goals"));
        }
        None
    };
    let open = !goals.is_empty() && hand.is_none();
    if let Some(inf) = crate::equivalence::rel_line(&lr.out, "inference") {
        res.insert("inference".into(), json!(inf.trim()));
    }
    let cert = crate::equivalence::rel_cert(&lr.out).ok_or("no certificate printed")?;
    res.insert(
        "verdict".into(),
        json!(if ok { "accept" } else { "reject" }),
    );
    res.insert("nodes".into(), json!(cert.matches("pcL :=").count()));
    let mut why: Vec<String> = lr
        .out
        .lines()
        .filter_map(|x| x.strip_prefix("REL why "))
        .map(|w| crate::certificate::explain_text(nocompiler_typed::target::Target::Thumb, w))
        .collect();
    crate::equivalence::observe::stage1(
        &lr.out,
        res,
        &mut why,
        nocompiler_typed::target::Target::Thumb,
    );
    res.insert("why".into(), json!(why));
    let cert_lean = tmp.join("cert.lean");
    std::fs::write(&cert_lean, format!("{cert}\n")).map_err(|e| e.to_string())?;
    match crate::certificate::format_certificate(
        &cert,
        crate::certificate::Target::Thumb,
        Some(&l.labels),
        Some(&r.labels),
    ) {
        Ok(t) => {
            let p = tmp.join("cert.txt");
            std::fs::write(&p, &t).map_err(|e| e.to_string())?;
            res.insert("cert_text".into(), json!(p.to_string_lossy()));
        }
        Err(e) => {
            res.insert("cert_text_error".into(), json!(e));
        }
    }
    if !ok || !o.proves() || open {
        if ok {
            res.insert("cert".into(), json!(cert_lean.to_string_lossy()));
        }
        if open {
            res.insert("verdict".into(), json!("accept-assuming-goals"));
            return Ok(1);
        }
        return Ok(if ok { 0 } else { 1 });
    }
    prove_cert(o, l, r, &cert, (frame, hand.as_deref()), tmp, res)
}
