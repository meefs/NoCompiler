//! AArch64 pairs for `nocompiler equiv prove` (docs/specification/equivalence.md, "AArch64"): the same pipeline as RISC-V's
//! general checker, with the AArch64 relational checker in Lean (`NoCompiler.ISA.AArch64.Rel`).
//!
//! * The target comes from the linked ELF (`e_machine` 183) of both sides, or `--target aarch64`.
//! * Stage 1 (compiled Lean): the certificate (given with `--cert`, or proposed by
//!   `ISA.AArch64.Rel.infer`: loop-head cuts, symbolic samples, affine invariants, Houdini), its check, the
//!   reasons of a rejection (`ISA.AArch64.Rel.explain`).
//! * Stage 2: the theorem `ISA.AArch64.Rel.PartialEquiv codeL DL eL codeR DR eR (ISA.AArch64.Rel.Pre cert) …`,
//!   by the library tactics (`NoCompiler.Tactic`: `nocompiler_table`, one kernel check per entry of
//!   the table of refutation certificates, `nocompiler_kernel`, `nocompiler_check`), each part in
//!   the kernel (`--kernel`) or by `native_decide` (`set_option nocompiler.native true`).
//!
//! Nothing here is trusted: the verdict is a Lean theorem whose axioms are checked.

pub mod approx;
pub mod approx_shape;
pub mod inference;
pub(crate) mod search;
pub(crate) mod tables;

use crate::certificate::CertRegisters;
use serde_json::{Map, Value, json};
use std::path::Path;

use crate::checker::general::{GoalItem, auto_goal, goals_head, load_goals, write_goal_files};
use crate::equivalence::{Opts, Side, Strategy};

/// `EM_AARCH64`.
pub const EM_AARCH64: u16 = 183;

/// The ELF machine of a linked side.
pub fn machine(s: &Side) -> Option<u16> {
    let b = std::fs::read(&s.elf).ok()?;
    (b.len() > 20 && b[..4] == *b"\x7fELF").then(|| u16::from_le_bytes([b[18], b[19]]))
}

pub fn is_a64(s: &Side) -> bool {
    machine(s) == Some(EM_AARCH64)
}

/// The result registers: `--outs` in AArch64 names (`x0,x1`); RISC-V's default `a0` is `x0`.
pub fn outs(o: &Opts) -> Result<Vec<u8>, String> {
    let text = o.outs.as_deref().unwrap_or("x0");
    text.split(',')
        .filter(|x| !x.trim().is_empty())
        .map(|x| {
            nocompiler_typed::target::Target::Aarch64
                .regidx(x.trim())
                .map(|r| r as u8)
                .ok_or(format!("--outs: unknown AArch64 register {x}"))
        })
        .collect()
}

/// The stack bytes a function's frame takes: the sum of its `sub sp, sp, #imm` (either shift)
/// and pre-indexed `stp …, [sp, #-k]!`/`str …, [sp, #-k]!` adjustments, rounded up to 16. The
/// zone of the observation when `--zone` is not given (each side's frame is dead after the
/// return; the checker still compares everything above it).
pub fn frame_bytes(s: &Side) -> u64 {
    // a callee's frame lies below its caller's: the zone covers the deepest chain (bounded
    // by the sum of the callees' frames)
    frame_of(s, s.entry, s.size) + s.callees.iter().map(|c| frame_of(s, c.0, c.1)).sum::<u64>()
}

fn frame_of(s: &Side, entry: u64, size: u64) -> u64 {
    let lo = ((entry - s.base) / 4) as usize;
    let hi = (lo + (size / 4) as usize).min(s.words.len());
    let mut n = 0u64;
    for &w in &s.words[lo.min(hi)..hi] {
        if w & 0xff80_03ff == 0xd100_03ff {
            // SUB (immediate), 64-bit, Rd = Rn = sp
            let imm = ((w >> 10) & 0xfff) as u64;
            n += if (w >> 22) & 1 == 1 { imm << 12 } else { imm };
        } else if w & 0x7fc0_03e0 == 0x2980_03e0 || w & 0xffe0_0fe0 == 0xf800_0fe0 {
            // STP pre-index (32/64-bit) or STR (64-bit) pre-index, base sp, negative offset
            let off = if w & 0x7fc0_03e0 == 0x2980_03e0 {
                let imm7 = ((w >> 15) & 0x7f) as i64;
                let imm7 = if imm7 & 0x40 != 0 { imm7 - 0x80 } else { imm7 };
                imm7 * if w >> 31 == 1 { 8 } else { 4 }
            } else {
                let imm9 = ((w >> 12) & 0x1ff) as i64;
                if imm9 & 0x100 != 0 {
                    imm9 - 0x200
                } else {
                    imm9
                }
            };
            if off < 0 {
                n += (-off) as u64;
            }
        }
    }
    n.div_ceil(16) * 16
}

/// Both sides have a signature the type checker accepted (its export).
pub fn typed(l: &Side, r: &Side) -> bool {
    l.export.is_some() && r.export.is_some()
}

/// The namespace a side's export is put in: the export's, made unique by the side's tag.
fn side_ns(s: &Side, ns: &str) -> String {
    let tag = Path::new(&s.elf)
        .file_stem()
        .map(|t| t.to_string_lossy().into_owned())
        .unwrap_or_default();
    format!("{ns}_{tag}")
}

/// The image and region of one side; for a typed side the region is the record's
/// (`[(fn.entry, 4 * fn.size)]`, what `ISA.AArch64.Typed.Fn.check_sound` speaks of).
fn code_def(name: &str, s: &Side) -> String {
    match &s.export {
        Some((_, ns, id)) => {
            let ns = side_ns(s, ns);
            let ws: Vec<String> = s.words.iter().map(|w| format!("0x{w:08x}#32")).collect();
            format!(
                "open {ns} in\ndef sig{name} : Typed.Sig := sig_{id}\nopen {ns} in\ndef fn{name} : ISA.AArch64.Typed.Fn := {{ fn_{id} with entry := 0x{entry:x}#64, size := {count} }}\n\
                 def code{name} : Code := ⟨0x{:x}#64, #[{}]⟩\n\
                 def D{name} : Dom := [(fn{name}.entry, 4 * fn{name}.size)]\ndef e{name} : Word := fn{name}.entry\n",
                s.base,
                ws.join(", "),
                entry = s.entry,
                count = s.size / 4
            )
        }
        None => {
            let ws: Vec<String> = s.words.iter().map(|w| format!("0x{w:08x}#32")).collect();
            // the function and the functions it calls (run as part of it)
            let mut dom = vec![format!("(0x{:x}, {})", s.entry, s.size)];
            dom.extend(s.callees.iter().map(|c| format!("(0x{:x}, {})", c.0, c.1)));
            format!(
                "def code{name} : Code := ⟨0x{:x}#64, #[{}]⟩\ndef D{name} : Dom := [{}]\ndef e{name} : Word := 0x{:x}\n",
                s.base,
                ws.join(", "),
                dom.join(", "),
                s.entry
            )
        }
    }
}

fn header(l: &Side, r: &Side) -> String {
    let mut h = String::from(
        "import NoCompiler.ISA.AArch64.Rel.Infer\nimport NoCompiler.ISA.AArch64.Rel.Hand\nimport NoCompiler.ISA.AArch64.Rel.Frame\nimport NoCompiler.ISA.AArch64.Rel.SigPre\nimport NoCompiler.ISA.AArch64.Rel.DagRun\nimport NoCompiler.ISA.AArch64.Rel.SameCall\nimport NoCompiler.ISA.AArch64.Rel.SelfCall\nimport NoCompiler.ISA.AArch64.Rel.SelfExplain\nimport NoCompiler.ISA.AArch64.Typed.Checker.Soundness\nimport NoCompiler.Tactic\n",
    );
    h += "set_option maxRecDepth 200000\nset_option maxHeartbeats 0\n";
    if typed(l, r) {
        for s in [l, r] {
            if let Some((t, ns, _)) = &s.export {
                // one namespace per side (the two exports may come from files with the same stem)
                h += &t.replace(ns.as_str(), &side_ns(s, ns));
                h.push('\n');
            }
        }
    }
    h + &format!(
        "namespace RelCheck\nopen NoCompiler NoCompiler.Rel\n\n{}\n{}\n",
        code_def("L", l),
        code_def("R", r)
    )
}

/// The named call sites of a certificate's `frames := [(RET, K), ...]`, if any.
fn frame_sites(cert: &str) -> Vec<(u64, u64)> {
    let Some(i) = cert.find("frames := [") else {
        return Vec::new();
    };
    let rest = &cert[i + "frames := [".len()..];
    let end = rest.find(']').unwrap_or(rest.len());
    rest[..end]
        .split('(')
        .filter_map(|t| {
            let (a, k) = t.split_once(',')?;
            let a = a.trim().trim_end_matches("#64").trim_start_matches("0x");
            let k = k.trim().trim_end_matches([')', ',', ' ']);
            Some((u64::from_str_radix(a, 16).ok()?, k.parse().ok()?))
        })
        .collect()
}

/// The hypotheses of a same-callee / self-call theorem (`CallT cert.same cert.frames T`,
/// `SelfABI`), for the report.
fn same_hypotheses(cert: &str) -> Vec<Value> {
    let same = same_addrs(cert);
    let selfs = self_addrs(cert);
    if same.is_empty() && selfs.is_empty() {
        return Vec::new();
    }
    let es: Vec<String> = same.iter().map(|a| format!("{a:#x}")).collect();
    let ss: Vec<String> = selfs.iter().map(|a| format!("{a:#x}")).collect();
    let mut hs = Vec::new();
    if !selfs.is_empty() {
        hs.push(json!({
            "name": "selfCall",
            "category": "environment",
            "what": format!(
                "a call of {} enters the function itself (each file's own definition: the PLT entry \
                 resolves to it) and returns to x30; the theorem holds for self calls nested to any \
                 depth n (SelfB n), by induction on n{}",
                ss.join(", "),
                match cert.find("selfReads := [") {
                    Some(i) => {
                        let l = &cert[i + 14..];
                        let l = &l[..l.find(']').unwrap_or(0)];
                        let rs: Vec<String> = l
                            .split(", ")
                            .filter(|t| !t.is_empty())
                            .map(|t| format!("x{t}"))
                            .collect();
                        format!(
                            "; the induction relates runs from entries that agree on sp, x19-x29 \
                             and {} only (the function reads no other register before writing it: \
                             checked, not assumed)",
                            rs.join(", ")
                        )
                    }
                    None => String::new(),
                }
            ),
        }));
        if cert.contains("pre := [(") {
            hs.push(json!({
                "name": "readOnly",
                "category": "environment",
                "what": "the bytes the entry facts (pre) name keep their values in every state of                          both runs and of the self calls' runs (read-only data: a write to its page                          faults)",
            }));
        }
    }
    let callees: Vec<String> = es.iter().chain(ss.iter()).cloned().collect();
    if same.is_empty() {
        for (a, k) in frame_sites(cert) {
            hs.push(json!({
                "name": format!("frame@{a:#x}"),
                "category": "environment",
                "what": format!(
                    "SelfABI: a call of {} returning to {a:#x} keeps x19-x29, sp and the caller's \
                     frame [sp, sp + {k})",
                    callees.join(", ")
                ),
            }));
        }
        return hs;
    }
    hs.push(json!({
        "name": "sameCallee",
        "category": "environment",
        "what": format!(
            "CallT: a call of {} (unchanged, the same bytes in both files) is one step that returns to \
             x30 and whose registers other than x30 and memory afterwards are a function of the \
             registers other than x30 and the memory before it (the same function on both sides)",
            es.join(", ")
        ),
    }));
    for (a, rd, rs) in abi_entries(cert) {
        hs.push(json!({
            "name": format!("abi@{a:#x}"),
            "category": "environment",
            "what": format!(
                "CallT.det: a call of {a:#x} reads only sp, the memory and the registers {rd}, \
                 and determines only the registers {rs} (with the memory); its other registers \
                 are unknown afterwards"
            ),
        }));
    }
    for (a, k) in frame_sites(cert) {
        hs.push(json!({
            "name": format!("frame@{a:#x}"),
            "category": "environment",
            "what": format!(
                "CallT.frame{}: a call of {} returning to {a:#x} keeps x19-x29, sp and the \
                 caller's frame [sp, sp + {k})",
                if selfs.is_empty() { "" } else { " / SelfABI" },
                callees.join(", ")
            ),
        }));
    }
    hs
}

/// A certificate's `abi := [(entry, reads, results), ...]` (`Cert.abi`), the register lists as
/// written (`[0, 1]`).
fn abi_entries(cert: &str) -> Vec<(u64, String, String)> {
    let Some(i) = cert.find("abi := [") else {
        return Vec::new();
    };
    let mut out = Vec::new();
    let mut rest = &cert[i + "abi := [".len()..];
    while let Some(r) = rest.strip_prefix('(') {
        let Some(e) = r.find(')') else { break };
        let body = &r[..e];
        let mut parts = body.splitn(2, ", ");
        let a = parts.next().unwrap_or("");
        let lists = parts.next().unwrap_or("");
        let a = u64::from_str_radix(a.trim_start_matches("0x").trim_end_matches("#64"), 16)
            .unwrap_or(0);
        let (rd, rs) = match lists.find("], [") {
            Some(k) => (&lists[..=k], &lists[k + 3..]),
            None => (lists, ""),
        };
        let x = |l: &str| {
            let v: Vec<String> = l
                .trim_matches(|c| c == '[' || c == ']')
                .split(", ")
                .filter(|t| !t.is_empty())
                .map(|t| format!("x{t}"))
                .collect();
            if v.is_empty() {
                "none".to_string()
            } else {
                v.join(", ")
            }
        };
        out.push((a, x(rd), x(rs)));
        rest = r[e + 1..].trim_start_matches(", ");
    }
    out
}

/// The entries of a certificate's `same := [...]` (same-callee calls), if any.
fn same_addrs(cert: &str) -> Vec<u64> {
    cert_addrs(cert, "same := [")
}

/// The entries of a certificate's `self := [...]` (the function's own stub), if any.
fn self_addrs(cert: &str) -> Vec<u64> {
    cert_addrs(cert, "self := [")
}

pub(crate) fn cert_addrs(cert: &str, key: &str) -> Vec<u64> {
    let Some(i) = cert.find(key) else {
        return Vec::new();
    };
    let rest = &cert[i + key.len()..];
    let end = rest.find(']').unwrap_or(rest.len());
    rest[..end]
        .split(',')
        .filter_map(|t| {
            let t = t.trim().trim_end_matches("#64").trim_start_matches("0x");
            u64::from_str_radix(t, 16).ok()
        })
        .collect()
}

/// The header with each same-callee entry in both domains (one word: the call is one step).
fn with_same_dom(head: &str, same: &[u64]) -> String {
    if same.is_empty() {
        return head.to_string();
    }
    let extra: String = same.iter().map(|e| format!("(0x{e:x}, 4), ")).collect();
    let mut out = head.to_string();
    for name in ["L", "R"] {
        let key = format!("def D{name} : Dom := [");
        out = out.replacen(&key, &format!("{key}{extra}"), 1);
    }
    out
}

// The type checker supplies the same permission-bounded execution evidence
// for exact and approximate observations.
fn typed_total(obs: &str, right: &str) -> String {
    format!(
        "Core.TotalRefine
      (ISA.AArch64.Step codeL ((ISA.AArch64.Typed.Sig.spec sigL T).perm a s))
      (ISA.AArch64.Step codeR ((ISA.AArch64.Typed.Sig.spec sigR T).perm {right} (s.setPC eR)))
      (ISA.AArch64.InD DL) (ISA.AArch64.InD DR)
      ({obs}) s (s.setPC eR)"
    )
}

fn typed_finish(right: &str, pre: &str) -> String {
    format!(
        "have xl := ISA.AArch64.Typed.Fn.check_sound fnL codeL T chkL rfl rfl a s heL hpL hmL hkL
  have xr := ISA.AArch64.Typed.Fn.check_sound fnR codeR T chkR rfl rfl {right} (s.setPC eR) heR
    {pre} hmR hkR
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ISA.AArch64.Rel.typedRefinement xl xr h.2.2.2⟩"
    )
}

/// Stage 2: the theorem. `Ok(true)` when proved with acceptable axioms.
#[allow(clippy::too_many_arguments)]
fn prove_cert(
    o: &Opts,
    l: &Side,
    r: &Side,
    cert: &str,
    weaker: bool,
    uni: bool,
    head: &str,
    hand: bool,
    frame: Option<u64>,
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<u8, String> {
    // with goals proved by hand (`--lemmas`, untyped, native): `checkH`, whose soundness takes
    // `hand_ok : HandOk hand`
    let (harg, hok) = if hand {
        (" hand", " hand_ok")
    } else {
        ("", "")
    };
    // the library tactics check each part in the kernel, or by `native_decide` in native mode
    let mut thms = if o.kernel {
        String::new()
    } else {
        "set_option nocompiler.native true\n".to_string()
    };
    // with unary facts at the cuts (typed leaf pairs): `checkU`, whose entry condition `PreU`
    // the typed checkers discharge (`equiv_of_sigU`)
    // a private frame (`frame F`): `checkF` / `checkHF`, the theorem `PartialEquivF F`
    let (chk_f, snd_f, equiv);
    // the certificate and the part theorems of a proof in modules (`prove_split`)
    let mut split: Option<(String, Vec<(String, String)>)> = None;
    let (chk, chk_v, pre_t, snd, snd_v) = if let Some(f) = frame {
        (chk_f, snd_f) = if hand {
            (
                format!("ISA.AArch64.Rel.checkHF {f}"),
                "ISA.AArch64.Rel.checkHF_sound",
            )
        } else {
            (
                format!("ISA.AArch64.Rel.checkF {f}"),
                "ISA.AArch64.Rel.checkF_sound",
            )
        };
        (chk_f.as_str(), "", "(ISA.AArch64.Rel.Pre cert)", snd_f, "")
    } else if uni {
        (
            "ISA.AArch64.Rel.checkU",
            "ISA.AArch64.Rel.checkUV",
            "(ISA.AArch64.Rel.PreU codeL DL codeR DR eR cert)",
            "ISA.AArch64.Rel.checkU_sound",
            "ISA.AArch64.Rel.checkUV_sound",
        )
    } else if hand {
        (
            "ISA.AArch64.Rel.checkH",
            "ISA.AArch64.Rel.checkVH",
            "(ISA.AArch64.Rel.Pre cert)",
            "ISA.AArch64.Rel.checkH_sound",
            "ISA.AArch64.Rel.checkVH_sound",
        )
    } else {
        (
            "ISA.AArch64.Rel.check",
            "ISA.AArch64.Rel.checkV",
            "(ISA.AArch64.Rel.Pre cert)",
            "ISA.AArch64.Rel.check_sound",
            "ISA.AArch64.Rel.checkV_sound",
        )
    };
    equiv = match frame {
        Some(f) => format!("ISA.AArch64.Rel.PartialEquivF {f}"),
        None => "ISA.AArch64.Rel.PartialEquiv".to_string(),
    };
    if o.kernel {
        let (main, ents) = crate::equivalence::split_table(cert)?;
        for (k, e) in ents.iter().enumerate() {
            thms += &format!("def ref_{k} : List (Tm × Bool) × List Logic.Cert := {e}\n");
        }
        thms += &format!("\ndef cert : Cert := {main}\n\n");
        thms += &format!(
            "theorem tab_ok : TableOk cert.table := by nocompiler_table\n\
             theorem rel_ok : {chk_v} codeL DL eL codeR DR eR cert{harg} = true := by nocompiler_kernel\n\
             theorem partial_equiv : ISA.AArch64.Rel.PartialEquiv codeL DL eL codeR DR eR {pre_t}\n    \
             (ISA.AArch64.Rel.obsOf cert) := {snd_v} rel_ok tab_ok{hok}\n"
        );
    } else if !self_addrs(cert).is_empty() {
        // self calls: for every callee transformer `T` of the class `CallT`, every entry and
        // domain of a self call's own run, and every nesting depth `n` (by induction on `n`);
        // a private frame `F` restricts the runs (`frameOk`)
        let fr = frame.map_or("none".to_string(), |f| format!("(some {f})"));
        // one theorem per cut's segment and one for the rest (`checkS_parts`): each is checked on
        // its own and a rejection names its segment; native and untyped, each in its own module,
        // in parallel (`prove_split`)
        let n = cert.matches("{ pcL := ").count();
        let mut each = vec![(
            "rest_ok".to_string(),
            format!(
                "theorem rest_ok : ISA.AArch64.Rel.checkSRest {fr} codeL DL eL codeR DR eR cert{harg} = true := by nocompiler_kernel\n"
            ),
        )];
        let mut arms = String::new();
        for k in 0..n {
            each.push((
                format!("cut_ok_{k}"),
                format!("theorem cut_ok_{k} : ISA.AArch64.Rel.checkSCut {fr} codeL DL codeR DR cert {k}{harg} = true := by nocompiler_kernel\n"),
            ));
            arms += &format!("\n  | {k} => cut_ok_{k}");
        }
        let cert_def = format!("@[irreducible] def cert : Cert := {cert}\n\n");
        let parts = if !typed(l, r) && std::env::var("REL_SPLIT").map_or(true, |v| v != "0") {
            split = Some((cert_def, each));
            String::new()
        } else {
            cert_def + &each.into_iter().map(|(_, t)| t).collect::<String>()
        };
        thms += &format!(
            "{parts}theorem cuts_len : decide (cert.cuts.length ≤ {n}) = true := by nocompiler_kernel\n\
             theorem rel_ok : ISA.AArch64.Rel.checkS {fr} codeL DL eL codeR DR eR cert{harg} = true :=\n  \
             ISA.AArch64.Rel.checkS_parts rest_ok fun i => match i with{arms}\n  \
             | _ + {n} => ISA.AArch64.Rel.checkSCut_past (by have := of_decide_eq_true cuts_len; omega)\n\
             theorem partial_equiv : ∀ {{T : Arm64.State → Arm64.State}} {{ent : Code → Word}} {{dom : Code → Dom}},\n    \
             ISA.AArch64.Rel.CallT cert.same cert.frames cert.abi T → ent codeL = eL → ent codeR = eR →\n    \
             dom codeL = DL → dom codeR = DR →\n    \
             (∀ n, ISA.AArch64.Rel.SelfABI (ISA.AArch64.Rel.SelfB cert.same T cert.self cert.pre {fr} ent dom n) cert.self cert.frames) →\n    \
             ∀ n, ISA.AArch64.Rel.PartialEquivS cert.same T cert.self cert.pre {fr}\n    \
             (ISA.AArch64.Rel.SelfB cert.same T cert.self cert.pre {fr} ent dom n)\n    \
             codeL DL eL codeR DR eR (ISA.AArch64.Rel.Pre cert) (ISA.AArch64.Rel.obsOf cert) :=\n  \
             fun hT hL hR hdL hdR habi n => ISA.AArch64.Rel.checkS_sound rel_ok hT hL hR hdL hdR habi n{hok}\n"
        );
    } else if !same_addrs(cert).is_empty() {
        // same-callee calls: for every callee transformer `T` of the class `CallT`
        thms += &format!(
            "@[irreducible] def cert : Cert := {cert}\n\n\
             theorem rel_ok : ISA.AArch64.Rel.checkC codeL DL eL codeR DR eR cert = true := by nocompiler_kernel\n\
             theorem partial_equiv : ∀ {{T : Arm64.State → Arm64.State}},\n    \
             ISA.AArch64.Rel.CallT cert.same cert.frames cert.abi T →\n    \
             ISA.AArch64.Rel.PartialEquivC cert.same T codeL DL eL codeR DR eR (ISA.AArch64.Rel.Pre cert)\n    \
             (ISA.AArch64.Rel.obsOf cert) := fun hT => ISA.AArch64.Rel.checkC_sound rel_ok hT\n"
        );
    } else if head.contains("\ndef blocks : ") {
        // reorder blocks (untyped, native): `checkB`, its links empty
        thms += &format!(
            "@[irreducible] def cert : Cert := {cert}\n\n\
             theorem rel_ok : ISA.AArch64.Rel.checkB codeL DL eL codeR DR eR cert blocks = true := by nocompiler_kernel\n\
             theorem links_ok : blocks.all (·.R.links.isEmpty) = true := by nocompiler_kernel\n\
             theorem partial_equiv : ISA.AArch64.Rel.PartialEquiv codeL DL eL codeR DR eR {pre_t}\n    \
             (ISA.AArch64.Rel.obsOf cert) := ISA.AArch64.Rel.checkB_sound_nolinks rel_ok links_ok\n"
        );
    } else if frame.is_none() && !uni {
        thms += &format!("@[irreducible] def cert : Cert := {cert}\n\n");
        thms += &crate::equivalence::path::Path::linked(crate::certificate::Target::Aarch64, hand);
    } else {
        thms += &format!(
            "@[irreducible] def cert : Cert := {cert}\n\n\
             theorem rel_ok : {chk} codeL DL eL codeR DR eR cert{harg} = true := by nocompiler_kernel\n\
             theorem partial_equiv : {equiv} codeL DL eL codeR DR eR {pre_t}\n    \
             (ISA.AArch64.Rel.obsOf cert) := {snd} rel_ok{hok}\n"
        );
    }
    if typed(l, r) {
        let dec = "nocompiler_kernel";
        let exact = "(ISA.AArch64.Rel.obsOf cert).Eq s";
        let both = typed_total(exact, "b");
        let left = typed_total(exact, "a");
        let finish = typed_finish("b", "hpR");
        let (uni_thms, total) = if uni {
            (
                format!(
                    "theorem uni_ok : ISA.AArch64.Rel.uniOkWith fnL fnR cert = true := by {dec}
theorem leafL : ISA.AArch64.Rel.typedLeafOk fnL codeL = true := by {dec}
theorem leafR : ISA.AArch64.Rel.typedLeafOk fnR codeR = true := by {dec}
"
                ),
                "ISA.AArch64.Rel.equiv_of_sigU leafL leafR rfl rfl partial_equiv uni_ok pre_ok outs_ok s a b heL hpL
    hmL heR hpR hmR hkL hkR",

            )
        } else {
            (
                String::new(),
                "ISA.AArch64.Rel.equiv_of_sig (ISA.AArch64.Typed.Fn.check_sound fnL codeL T chkL) (ISA.AArch64.Typed.Fn.check_sound fnR codeR T chkR)
    partial_equiv pre_ok outs_ok s a b heL hpL hmL heR hpR hmR hkL hkR",

            )
        };
        thms += &format!(
            "
theorem chkL : fnL.check codeL = true := by nocompiler_check
theorem chkR : fnR.check codeR = true := by nocompiler_check
theorem pre_ok : ISA.AArch64.Rel.sigPreOk2 sigL sigR cert.pre = true := by {dec}
theorem outs_ok : ISA.AArch64.Rel.outsOk sigL sigR cert = true := by {dec}
{uni_thms}
/-- Both functions finish, meet their signatures, and agree on what the caller observes. -/
theorem total_equiv (T : Typed.TokEnv) (s : Arm64.State) (a b : Logic.Val × Typed.TokFp)
    (heL : ISA.AArch64.Entry DL eL s) (hpL : (ISA.AArch64.Typed.Sig.spec sigL T).pre a s)
    (hmL : ISA.AArch64.Mapped ((ISA.AArch64.Typed.Sig.spec sigL T).perm a s) s.mem)
    (heR : ISA.AArch64.Entry DR eR (s.setPC eR)) (hpR : (ISA.AArch64.Typed.Sig.spec sigR T).pre b (s.setPC eR))
    (hmR : ISA.AArch64.Mapped ((ISA.AArch64.Typed.Sig.spec sigR T).perm b (s.setPC eR)) (s.setPC eR).mem)
    (hkL : ISA.AArch64.Protected codeL ((ISA.AArch64.Typed.Sig.spec sigL T).perm a s))
    (hkR : ISA.AArch64.Protected codeR ((ISA.AArch64.Typed.Sig.spec sigR T).perm b (s.setPC eR))) :
    (∃ sL sR, ISA.AArch64.Rel.Run codeL DL s sL ∧ ISA.AArch64.Rel.Run codeR DR (s.setPC eR) sR) ∧
    (∀ sL, ISA.AArch64.Rel.Run codeL DL s sL → (ISA.AArch64.Typed.Sig.spec sigL T).Done a s sL) ∧
    (∀ sR, ISA.AArch64.Rel.Run codeR DR (s.setPC eR) sR → (ISA.AArch64.Typed.Sig.spec sigR T).Done b (s.setPC eR) sR) ∧
    (∀ sL sR, ISA.AArch64.Rel.Run codeL DL s sL → ISA.AArch64.Rel.Run codeR DR (s.setPC eR) sR →
      (ISA.AArch64.Rel.obsOf cert).Eq s sL sR) ∧
    {both} := by
  have h := {total}
  {finish}
"
        );
        if weaker {
            thms += &format!(
                "
theorem weaker_ok : ISA.AArch64.Rel.sigWeaker sigL sigR = true := by {dec}

/-- On every input of the left function: the right one asks no more. -/
theorem total_equiv_left (T : Typed.TokEnv) (s : Arm64.State) (a : Logic.Val × Typed.TokFp)
    (heL : ISA.AArch64.Entry DL eL s) (hpL : (ISA.AArch64.Typed.Sig.spec sigL T).pre a s)
    (hmL : ISA.AArch64.Mapped ((ISA.AArch64.Typed.Sig.spec sigL T).perm a s) s.mem) (heR : ISA.AArch64.Entry DR eR (s.setPC eR))
    (hkL : ISA.AArch64.Protected codeL ((ISA.AArch64.Typed.Sig.spec sigL T).perm a s))
    (hkR : ISA.AArch64.Protected codeR ((ISA.AArch64.Typed.Sig.spec sigL T).perm a s)) :
    (∃ sL sR, ISA.AArch64.Rel.Run codeL DL s sL ∧ ISA.AArch64.Rel.Run codeR DR (s.setPC eR) sR) ∧
    (∀ sL, ISA.AArch64.Rel.Run codeL DL s sL → (ISA.AArch64.Typed.Sig.spec sigL T).Done a s sL) ∧
    (∀ sR, ISA.AArch64.Rel.Run codeR DR (s.setPC eR) sR → (ISA.AArch64.Typed.Sig.spec sigR T).Done a (s.setPC eR) sR) ∧
    (∀ sL sR, ISA.AArch64.Rel.Run codeL DL s sL → ISA.AArch64.Rel.Run codeR DR (s.setPC eR) sR →
      (ISA.AArch64.Rel.obsOf cert).Eq s sL sR) ∧
    {left} :=
  total_equiv T s a a heL hpL hmL heR (ISA.AArch64.Rel.sigWeaker_sound weaker_ok hpL eR)
    (ISA.AArch64.Rel.mapped_weaker weaker_ok hpL eR hmL) hkL
    (ISA.AArch64.Rel.protected_weaker weaker_ok hpL eR hkR)
"
            );
        }
    }
    let theorem = if !typed(l, r) {
        crate::equivalence::PARTIAL_EQUIV
    } else if weaker {
        crate::equivalence::TOTAL_EQUIV_LEFT
    } else {
        crate::equivalence::TOTAL_EQUIV
    };
    let (head, theorem) = crate::equivalence::typed_placement(
        o,
        nocompiler_format::relocatable::Isa::AArch64,
        head,
        &mut thms,
        theorem,
    )?;
    let policy = crate::equivalence::path_policy(o.kernel, hand);
    let p = match split {
        Some((cert_def, each)) if !o.kernel => {
            // the head module: the definitions and the certificate; the others reopen `RelCheck`
            let prelude = "set_option maxRecDepth 200000\nset_option maxHeartbeats 0\n\
                           set_option nocompiler.native true\nnamespace RelCheck\n\
                           open NoCompiler NoCompiler.Rel\n";
            crate::equivalence::prove_split(
                &format!("{head}{cert_def}\nend RelCheck\n"),
                prelude,
                &each,
                &thms,
                theorem,
                policy,
                tmp,
                res,
            )?
        }
        _ => {
            let module = format!("{head}{thms}\nend RelCheck\n");
            crate::equivalence::prove_module(&module, theorem, policy, o.kernel, tmp, res)?
        }
    };
    let good = p.good;
    if good && o.typed_images.is_some() {
        res.insert("theorem".into(), json!(theorem));
    }
    let hyps = same_hypotheses(cert);
    if !hyps.is_empty() {
        res.insert("hypotheses".into(), json!(hyps));
    }
    res.insert(
        "proof".into(),
        json!(if !good {
            "failed"
        } else if typed(l, r) && weaker {
            "total-left"
        } else if typed(l, r) {
            "total"
        } else {
            "partial"
        }),
    );
    Ok(if good {
        0
    } else {
        crate::equivalence::record_proof_failure(res, &p.run, p.audit.as_deref())
    })
}

/// The AArch64 general checker: the exit code (0 accept, 1 reject, 2 error).
/// A region `REG:OFF:LEN[:ro]` in AArch64 names (`x0:0:40`), writable unless `:ro`.
fn region_a64(text: &str) -> Result<String, String> {
    let p: Vec<&str> = text.split(':').collect();
    if p.len() != 3 && !(p.len() == 4 && p[3] == "ro") {
        return Err(format!("{text}: REG:OFF:LEN[:ro] expected"));
    }
    let r = nocompiler_typed::target::Target::Aarch64
        .regidx(p[0])
        .ok_or(format!("{text}: unknown AArch64 register"))?;
    let num = |t: &str| -> Result<i64, String> {
        let (neg, t) = t.strip_prefix('-').map_or((false, t), |r| (true, r));
        let v = if let Some(h) = t.strip_prefix("0x") {
            i64::from_str_radix(h, 16)
        } else {
            t.parse::<i64>()
        }
        .map_err(|e| format!("{text}: {e}"))?;
        Ok(if neg { -v } else { v })
    };
    Ok(format!(
        "({r}, {}, {}, {})",
        num(p[1])?,
        num(p[2])?,
        p.len() == 3
    ))
}

/// The shared-graph checker (`ISA.AArch64.Rel.Dag`, straight-line code with calls into the image):
/// stage 1 finds the hints and checks natively, stage 2 proves `dagA_sound`. `Ok(None)` when
/// the checker does not accept the pair (the general checker is tried next).
pub fn dag(
    o: &Opts,
    l: &Side,
    r: &Side,
    outs: &[u8],
    zone: u64,
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<Option<u8>, String> {
    let mut regs: Vec<String> = o
        .region
        .iter()
        .map(|x| region_a64(x))
        .collect::<Result<_, _>>()?;
    if zone > 0 {
        regs.push(format!("(31, -{zone}, {zone}, true)"));
    }
    let outs_l = format!(
        "[{}]",
        outs.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    );
    let c0 = format!(
        "def C0 : ISA.AArch64.Rel.Dag.DAGCert := {{ outs := {outs_l}, zone := {zone}, regions := [{}] }}\n",
        regs.join(", ")
    );
    let stage1 = format!(
        "{}{c0}
#eval show IO Unit from do
  let hs := ISA.AArch64.Rel.Dag.hintsOf codeL DL eL codeR DR eR C0
  IO.println s!\"REL dag {{ISA.AArch64.Rel.Dag.dagCheckA codeL DL eL codeR DR eR {{ C0 with hints := hs }}}}\"
  IO.println s!\"REL hints {{hs}}\"
end RelCheck
",
        header(l, r)
    );
    let f1 = tmp.join("Dag1.lean");
    std::fs::write(&f1, stage1).map_err(|e| e.to_string())?;
    let r1 = crate::equivalence::run_lean(&f1, true, None);
    res.insert("dag_seconds".into(), json!(r1.secs));
    if crate::equivalence::rel_line(&r1.out, "dag") != Some("true") {
        if let Some(e) = crate::equivalence::errors(&r1.out).first() {
            res.insert("dag_error".into(), json!(e));
        }
        return Ok(None);
    }
    let hints = crate::equivalence::rel_line(&r1.out, "hints")
        .unwrap_or("[]")
        .to_string();
    let native = if o.kernel {
        ""
    } else {
        "set_option nocompiler.native true\n"
    };
    let stage2 = format!(
        "{}{native}{c0}
def C : ISA.AArch64.Rel.Dag.DAGCert := {{ C0 with hints := {hints} }}

theorem dag_ok : ISA.AArch64.Rel.Dag.dagCheckA codeL DL eL codeR DR eR C = true := by nocompiler_kernel

/-- Any two finished runs from the same entry state where the regions are disjoint end at the
    same place with the same results, callee-saved registers and memory outside the zone. -/
theorem partial_equiv : ISA.AArch64.Rel.PartialEquiv codeL DL eL codeR DR eR (ISA.AArch64.Rel.Dag.RegionsOk C.regions)
    ⟨C.outs, C.zone⟩ := ISA.AArch64.Rel.Dag.dagA_sound dag_ok
end RelCheck
",
        header(l, r)
    );
    let p = crate::equivalence::prove_module(
        &stage2,
        crate::equivalence::PARTIAL_EQUIV,
        crate::equivalence::relational_policy(o.kernel),
        o.kernel,
        tmp,
        res,
    )?;
    let good = p.good;
    res.insert("checker".into(), json!("dag"));
    res.insert("regions".into(), json!(regs));
    res.insert("zone".into(), json!(zone));
    res.insert(
        "proof".into(),
        json!(if good { "partial" } else { "failed" }),
    );
    if good {
        res.insert("verdict".into(), json!("accept"));
        Ok(Some(0))
    } else {
        Ok(Some(crate::equivalence::record_proof_failure(
            res,
            &p.run,
            p.audit.as_deref(),
        )))
    }
}

fn check_elf_hashes(l: &Side, r: &Side) -> Result<(), String> {
    use sha2::{Digest, Sha256};

    for side in [l, r] {
        let bytes = std::fs::read(&side.elf).map_err(|e| format!("{}: {e}", side.elf))?;
        if format!("{:x}", Sha256::digest(bytes)) != side.elf_sha256 {
            return Err(format!(
                "{} changed during fixed-contract verification",
                side.elf
            ));
        }
    }
    Ok(())
}

fn image_bindings(l: &Side, r: &Side, tactic: &str) -> Result<String, String> {
    let mut binding = String::new();
    for (side, input) in [("L", l), ("R", r)] {
        let path = std::path::absolute(&input.elf).map_err(|e| e.to_string())?;
        let path = json!(path.to_str().ok_or("ELF path must be UTF-8")?);
        let base = input.base;
        binding += &format!(
                "def bytes{side} : ByteArray := elf_file {path}
def img{side} : ELF.Image.Image := (ELF.Image.parse bytes{side}).getD (ELF.Image.decode ByteArray.empty)
theorem parsed{side} : ELF.Image.parse bytes{side} = some img{side} :=
  Replacement.InPlace.parse_getD (by {tactic})
theorem bound{side} : Binding.rvBind img{side} {base} code{side} = true := by {tactic}
"
            );
    }
    Ok(binding)
}

/// Use the same placement theorem as an imported object proof. The ordinary
/// fixed checker works at the original virtual addresses, so its labels and
/// certificate do not need any rebasing.
fn linked_refinement(
    l: &Side,
    r: &Side,
    tactic: &str,
    claim: &str,
    proof: &str,
    window: bool,
) -> Result<String, String> {
    let binding = image_bindings(l, r, tactic)?;
    let (a, b) = (l.base, r.base);
    let fact = if window { "checked.1" } else { "checked" };
    Ok(format!(
        "open NoCompiler.Deployment NoCompiler.Deployment.Binding.AArch64Canonical
{binding}
theorem checked : {claim} := {proof}
theorem contextual_refinement (lbL lbR : Nat) (mL mR : Arm64.Memory)
    (hL : Binding.Holds imgL lbL (ISA.AArch64.Rel.view mL)) (xL : Binding.HoldsExec imgL lbL mL)
    (hR : Binding.Holds imgR lbR (ISA.AArch64.Rel.view mR)) (xR : Binding.HoldsExec imgR lbR mR)
    (aL : aligned (BitVec.ofNat 64 (lbL + {a})) 4)
    (aR : aligned (BitVec.ofNat 64 (lbR + {b})) 4) :
    ELF.Image.parse bytesL = some imgL ∧ ELF.Image.parse bytesR = some imgR ∧
    ({claim}) ∧
    Code.LoadedA ⟨BitVec.ofNat 64 (lbL + {a}), codeL.words⟩ mL ∧
    Code.LoadedA ⟨BitVec.ofNat 64 (lbR + {b}), codeR.words⟩ mR ∧
    LoadedRefinement codeL.words codeR.words (BitVec.ofNat 64 (lbL + {a}))
      (BitVec.ofNat 64 (lbR + {b})) mL mR eL eR :=
  ⟨parsedL, parsedR, checked,
    linkRefinement (wl := codeL.words) (wr := codeR.words) (srcL := eL) (srcR := eR)
      (by {tactic}) (by {tactic}) (by decide) (by decide) {fact}
      (vaL := {a}) (vaR := {b}) (Bool.and_eq_true_iff.mp boundL).2
      (Bool.and_eq_true_iff.mp boundR).2 hL xL hR xR aL aR⟩
"
    ))
}

fn bound_statement(
    l: &Side,
    r: &Side,
    tactic: &str,
    name: &str,
    claim: &str,
    proof: &str,
) -> Result<String, String> {
    let binding = image_bindings(l, r, tactic)?;
    Ok(format!(
        "open NoCompiler.Deployment\n{binding}
theorem {name} (mL mR : Arm64.Memory)
    (hL : Binding.Holds imgL 0 (ISA.AArch64.Rel.view mL)) (xL : Binding.HoldsExec imgL 0 mL)
    (hR : Binding.Holds imgR 0 (ISA.AArch64.Rel.view mR)) (xR : Binding.HoldsExec imgR 0 mR) :
    ELF.Image.parse bytesL = some imgL ∧ ELF.Image.parse bytesR = some imgR ∧
    codeL.LoadedA mL ∧ codeR.LoadedA mR ∧
      {claim} :=
  ⟨parsedL, parsedR, Binding.a64Bind_loaded boundL hL xL (by decide),
    Binding.a64Bind_loaded boundR hR xR (by decide),
    {proof}⟩
"
    ))
}

fn prove_full_observations(
    o: &Opts,
    l: &Side,
    r: &Side,
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<u8, String> {
    if typed(l, r) {
        res.insert("verdict".into(), json!("cert-error"));
        res.insert(
            "error".into(),
            json!("--full-observations currently proves partial equivalence of untyped code"),
        );
        return Ok(2);
    }
    // Replay the entire function, not a second slice theorem. This checks
    // the actual prefix and all continuations under one fixed entry predicate.
    let context = if o.contextual_region {
        let resolve = || {
            if o.bind_window && (l.entry != r.entry || l.size != r.size || l.size == 0) {
                return Err("in-place windows must have identical nonempty bounds".to_owned());
            }
            let left = crate::deployment::image::enclosing_function(l)?;
            let right = crate::deployment::image::enclosing_function(r)?;
            if o.bind_window
                && (left.func != right.func || left.entry != right.entry || left.size != right.size)
            {
                return Err("enclosing function symbols or bounds differ".to_owned());
            }
            Ok((left, right))
        };
        match resolve() {
            Ok(pair) => Some(pair),
            Err(error) => {
                res.insert("verdict".into(), json!("cert-error"));
                res.insert("error".into(), json!(error));
                return Ok(2);
            }
        }
    } else {
        None
    };
    let window = (l.entry, l.entry + l.size);
    let (l, r) = context.as_ref().map_or((l, r), |(a, b)| (a, b));
    let given = o
        .cert
        .as_ref()
        .map(std::fs::read_to_string)
        .transpose()
        .map_err(|e| e.to_string())?;
    let certificate = match crate::equivalence::path::certificate(
        given.as_deref().unwrap_or_default(),
        crate::certificate::Target::Aarch64,
        true,
        Some((&l.labels, &r.labels)),
    ) {
        Ok(cert) => cert,
        Err(error) => {
            res.insert("verdict".into(), json!("cert-error"));
            res.insert("error".into(), json!(error));
            return Ok(2);
        }
    };
    let goals = crate::checker::general::load_goals(o, tmp)?;
    if goals.iter().any(|g| !g.proof.proved()) {
        res.insert("verdict".into(), json!("reject"));
        res.insert(
            "why".into(),
            json!("unproved HandGoal for the fixed contract"),
        );
        return Ok(1);
    }
    let header = format!(
        "import NoCompiler.Deployment.Binding.AArch64Canonical\nimport NoCompiler.Deployment.ELF.ImageZones\nimport NoCompiler.Deployment.Replacement.InPlace.L2\n{}",
        header(l, r)
    );
    let header = if goals.is_empty() {
        header
    } else {
        crate::checker::general::goals_head(&header, &goals)?
    };
    let tactic = if o.kernel {
        "decide +kernel"
    } else {
        "native_decide"
    };
    let linked = crate::deployment::image::is_elf_pair(&o.left, &o.right);
    let crate::equivalence::fixed::FixedProof {
        declarations,
        claim: relation,
        term: checked,
    } = crate::equivalence::fixed::prove(
        "codeL DL eL codeR DR eR",
        "cert",
        !goals.is_empty(),
        o.require_refinement,
        tactic,
    );
    let proof_statement = if o.contextual_region {
        if !linked {
            return Err("contextual proof requires two ELF images".into());
        }
        let (lo, hi) = window;
        let name = if o.require_refinement {
            "contextual_refinement"
        } else {
            "contextual_equiv"
        };
        let (claim, derivation) = if o.bind_window {
            (
                format!(
                    "{relation} ∧
      imgL.entry = imgR.entry ∧ imgL.phdrs = imgR.phdrs ∧
      ∀ a, ELF.Image.inZ [({lo}, {hi})] a = false →
        imgL.byte a = imgR.byte a ∧ imgL.readable a = imgR.readable a ∧
        imgL.writable a = imgR.writable a ∧ imgL.executable a = imgR.executable a"
                ),
                format!(
                    "⟨{checked},
      ELF.Image.Image.sameOutsideZ_inPlace (Z := [({lo}, {hi})]) (by {tactic})⟩"
                ),
            )
        } else {
            (relation, checked)
        };
        if o.require_refinement {
            linked_refinement(l, r, tactic, &claim, &derivation, o.bind_window)?
        } else {
            bound_statement(l, r, tactic, name, &claim, &derivation)?
        }
    } else if linked {
        bound_statement(l, r, tactic, "full_observations", &relation, &checked)?
    } else {
        format!("theorem full_observations : {relation} := {checked}\n")
    };
    let module = format!(
        "{header}
open NoCompiler.Deployment
def cert : Cert := {certificate}
{declarations}
{proof_statement}
end RelCheck\n"
    );
    let theorem = if o.require_refinement {
        "RelCheck.contextual_refinement"
    } else if o.contextual_region {
        "RelCheck.contextual_equiv"
    } else {
        "RelCheck.full_observations"
    };
    let policy = if goals.is_empty() {
        crate::equivalence::relational_policy(o.kernel)
    } else if o.kernel {
        nocompiler_proof::axioms::AxiomPolicy::Kernel
    } else {
        nocompiler_proof::axioms::AxiomPolicy::Native(&nocompiler_proof::axioms::NATIVE_KINDS)
    };
    let proof = crate::equivalence::prove_module(&module, theorem, policy, o.kernel, tmp, res)?;
    if proof.good {
        check_elf_hashes(l, r)?;
        res.insert("theorem".into(), json!(theorem));
        if linked {
            res.insert(
                "elf_binding".into(),
                json!({"left": l.elf_sha256, "right": r.elf_sha256}),
            );
        }
        if o.contextual_region {
            res.insert(
                "context".into(),
                json!({
                    "independent_load_biases":o.require_refinement,
                    "separate_loaded_memories":o.require_refinement,
                    "method":"whole-function-replay", "symbol":l.func,
                    "function":[l.entry,l.entry+l.size], "window":[window.0,window.1],
                    "candidate_symbol":r.func,"candidate_function":[r.entry,r.entry+r.size],
                    "outside_window":if o.bind_window {"elf-image-agreement"} else {"unconstrained"}, "termination_verified":o.require_refinement,
                    "symbol_bounds":"elf-symbol-table",
                    "observation_point":"function-exit"
                }),
            );
        }
        let code_changed = l.words != r.words;
        res.insert("code_changed".into(), json!(code_changed));
        res.insert("fixed_contract_verified".into(), json!(linked));
        res.insert(
            "proof".into(),
            json!(if o.require_refinement {
                "total"
            } else {
                "partial"
            }),
        );
        res.insert("termination_verified".into(), json!(o.require_refinement));
        res.insert("verdict".into(), json!("accept"));
        res.insert(
            "observations".into(),
            json!({
                "general_registers": "all", "simd_register_bits": "all", "nzcv": "all", "memory_bytes": "all",
                "fpsr": if o.require_refinement { "all" } else { "unobserved" },
            }),
        );
        res.insert("input_contract".into(), json!("common-entry"));
        res.insert("redistribution_verified".into(), json!(false));
        Ok(0)
    } else {
        Ok(crate::equivalence::record_proof_failure(
            res,
            &proof.run,
            proof.audit.as_deref(),
        ))
    }
}

pub fn general(
    o: &Opts,
    l: &Side,
    r: &Side,
    outs: &[u8],
    zone: u64,
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<u8, String> {
    res.insert("target".into(), json!("aarch64"));
    if o.full_observations {
        return prove_full_observations(o, l, r, tmp, res);
    }
    if o.approx.is_none() {
        res.insert("simd_observations".into(), json!("unconstrained"));
    }
    // a typed pair's zone is the larger `stack` of the signatures (the theorem requires
    // `zone ≤ max stack`, `outsOk`); an untyped pair's, without `--zone`, the larger frame
    let zone = if o.zone.is_some() || zone > 0 || typed(l, r) {
        zone
    } else {
        frame_bytes(l).max(frame_bytes(r))
    };
    res.insert("zone".into(), json!(zone));
    // error-bounded equivalence of floating-point code: an explicit opt-in
    if let Some(a) = &o.approx {
        return approx::run(o, a, l, r, outs, zone, tmp, res);
    }
    // straight-line untyped pairs (calls into the image followed): the shared-graph checker
    // first; it fails fast on a branch it cannot follow
    // the Rust proposers by default (the ported search, then the sampling candidates); the Lean
    // proposer only with `--infer lean`
    let rust = o.infer != "lean" && o.cert.is_none();
    if matches!(o.strategy, Strategy::Auto | Strategy::Dag) && o.cert.is_none() && !typed(l, r) {
        if let Some(code) = dag(o, l, r, outs, zone, tmp, res)? {
            return Ok(code);
        }
    }
    if o.strategy == Strategy::Dag {
        return Ok(crate::equivalence::dag_only_rejects(res));
    }
    let given_outs = format!(
        "[{}]",
        outs.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    );
    // a typed pair compares at least every output register of both signatures (`outsOk`): a
    // narrower `--outs` (even `''`) cannot leave out an output a signature promises
    let outs_lean = if typed(l, r) {
        format!(
            "(({given_outs} : List Reg) ++ sigL.outRegs.map Prod.fst ++ sigR.outRegs.map Prod.fst).eraseDups"
        )
    } else {
        given_outs
    };
    // the signatures' entry facts (each entailed by one of them, re-checked in stage 2)
    let auto = if typed(l, r) {
        let rel = if o.no_sty {
            String::new()
        } else {
            crate::checker::general::sig_entry_facts(
                l,
                r,
                crate::certificate::Target::Aarch64,
                "ISA.AArch64.Rel.sigEntails",
            )
        };
        format!("(ISA.AArch64.Rel.sigBounds sigL ++ ISA.AArch64.Rel.sigBounds sigR{rel}).eraseDups")
    } else {
        "[]".to_string()
    };
    res.insert("typed".into(), json!(typed(l, r)));
    // `--pre`: a Lean term, or the certificate notation (`x0 <=u x0 + 8*x1`)
    let given_pre = o
        .pre
        .iter()
        .map(|p| crate::certificate::pre_term(p, crate::certificate::Target::Aarch64))
        .collect::<Result<Vec<_>, _>>()?;
    // the Lean proposer: the buffers' entry facts from sample runs (no wrap, no overlap with the
    // stack zone or a written buffer), as the Rust proposers put in their certificates
    let mut lean_pre = given_pre.clone();
    // the same facts as search terms (None: a fact given as Lean source)
    let mut lean_pre_t: Option<Vec<crate::symbolic::term::P>> = Some(Vec::new());
    for p in &o.pre {
        let t = if p.trim_start().starts_with('(') {
            None
        } else {
            crate::certificate::parse_expr(
                p,
                &std::collections::BTreeMap::new(),
                nocompiler_typed::target::Target::Aarch64,
            )
            .ok()
            .and_then(|t| crate::search::of_t(&t))
        };
        match (t, lean_pre_t.as_mut()) {
            (Some(t), Some(v)) => v.push(t),
            _ => lean_pre_t = None,
        }
    }
    // the sample runs, drawn at most once for the buffer facts and the Rust proposer
    let samples = crate::isa::aarch64::inference::Samples::default();
    if o.cert.is_none() {
        // the jump tables' entries (`tables`), then the buffers sampled runs touch
        let mut facts = crate::isa::aarch64::tables::table_pre(l);
        facts.extend(crate::isa::aarch64::tables::table_pre(r));
        facts.dedup();
        let tables = facts.len();
        let start = std::time::Instant::now();
        facts.extend(crate::isa::aarch64::inference::buffer_pre(
            l, r, outs, zone, &samples,
        ));
        res.insert(
            "buffer_pre_seconds".into(),
            json!(start.elapsed().as_secs_f64()),
        );
        for (i, f) in facts.into_iter().enumerate() {
            let t = crate::certificate::parse_expr(
                &f,
                &std::collections::BTreeMap::new(),
                nocompiler_typed::target::Target::Aarch64,
            )
            .map_err(|e| format!("buffer fact {f}: {e}"))?;
            // (a typed pair's Lean proposer: the signatures' bounds, not the sampled buffers,
            // whose facts the signatures do not entail: `sigPreOk2`)
            if o.infer != "rust" && (i < tables || !typed(l, r) || o.no_sty) {
                lean_pre.push(crate::certificate::lean(&t));
            }
            if let Some(v) = lean_pre_t.as_mut() {
                match crate::search::of_t(&t) {
                    Some(t) => v.push(t),
                    None => lean_pre_t = None,
                }
            }
        }
    }
    let pre = format!("(([{}] : List Tm) ++ {auto})", given_pre.join(", "));
    let pre_lean = format!("(([{}] : List Tm) ++ {auto})", lean_pre.join(", "));
    // the Lean proposer (`--infer lean`): a typed pair gets the types' unary facts at the cuts when `infer`
    // finds no certificate
    let lean_infer = format!(
        "{} codeL DL eL codeR DR eR {outs_lean} {zone} {pre_lean} {}",
        if typed(l, r) && !o.no_sty {
            "ISA.AArch64.Rel.inferT fnL fnR"
        } else {
            "ISA.AArch64.Rel.infer"
        },
        o.kernel
    );
    // the facts every cut gets: the signatures' (typed), else the given entry facts (entry values
    // are fixed, so the checker re-establishes them at each cut from the entry's). A self-call
    // certificate's entry facts are read-only bytes (`checkS` requires it), which its ISA gives
    // every memory (`isaS`: `memFacts := roFacts pre`): no copies, which would lengthen every
    // decision's path
    let self_given = o.cert.as_ref().is_some_and(|cf| {
        std::fs::read_to_string(cf).is_ok_and(|t| {
            t.lines().any(|x| x.trim_start().starts_with("self ")) || !self_addrs(&t).is_empty()
        })
    });
    let cut_facts = if typed(l, r) || given_pre.is_empty() || self_given {
        auto.to_string()
    } else {
        pre.clone()
    };
    let outs64: Vec<u64> = outs.iter().map(|&x| x as u64).collect();
    let prepare = format!(
        "fun (X : Cert) => {{ X with outs := (X.outs ++ {outs_lean}).eraseDups, pre := X.pre ++ {pre}, cuts := X.cuts.map fun (C : Cut) => {{ C with facts := {cut_facts} ++ C.facts }} }}"
    );
    // the `reorder … block` blocks of a given certificate (Lean `Reorder.Block` terms): the
    // checker with blocks (`checkB`) in both stages
    let mut blocks: Vec<String> = Vec::new();
    // the ported search's certificate has the given facts already: no copies (each disjunction
    // doubles the checker's case splits)
    let prepare_once = format!(
        "fun (X : Cert) => {{ X with outs := (X.outs ++ {outs_lean}).eraseDups, pre := (X.pre ++ {pre}).eraseDups, cuts := X.cuts.map fun (C : Cut) => {{ C with facts := ({cut_facts} ++ C.facts).eraseDups }} }}"
    );
    // `frame F` in a given certificate: the theorem `PartialEquivF F` (`checkF`), its assumption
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
                nocompiler_typed::target::Target::Aarch64,
                Some(outs64.clone()),
                Some(zone),
                Some(&l.labels),
                Some(&r.labels),
            ) {
                Ok(c) => {
                    if c.raw.reorders.iter().any(|ro| !ro.block) {
                        res.insert("verdict".into(), json!("cert-error"));
                        res.insert(
                            "error".into(),
                            json!("AArch64: a reorder block needs `block` (the general checker's cut step)"),
                        );
                        return Ok(2);
                    }
                    if !c.reorders.is_empty() && (o.kernel || typed(l, r)) {
                        res.insert("verdict".into(), json!("cert-error"));
                        res.insert(
                            "error".into(),
                            json!("AArch64: reorder blocks need an untyped pair in native mode"),
                        );
                        return Ok(2);
                    }
                    if c.frame.is_some() && (o.kernel || typed(l, r) || !c.reorders.is_empty()) {
                        res.insert("verdict".into(), json!("cert-error"));
                        res.insert(
                            "error".into(),
                            json!("AArch64: `frame` needs an untyped pair in native mode, no reorder blocks"),
                        );
                        return Ok(2);
                    }
                    frame = c.frame;
                    blocks = c.reorders;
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
        let bad = crate::search::misplaced_cuts(search::A64::new, l, r, &gv);
        if !bad.is_empty() {
            res.insert("verdict".into(), json!("cert-error"));
            res.insert("error".into(), json!(bad.join("; ")));
            return Ok(2);
        }
        search::FRAME.store(frame.unwrap_or(0), std::sync::atomic::Ordering::Relaxed);
        crate::search::check::RO.store(
            !self_addrs(&gv).is_empty(),
            std::sync::atomic::Ordering::Relaxed,
        );
        OBS_SELF.store(
            !self_addrs(&gv).is_empty(),
            std::sync::atomic::Ordering::Relaxed,
        );
        OBS_PLAIN.store(
            self_addrs(&gv).is_empty() && same_addrs(&gv).is_empty(),
            std::sync::atomic::Ordering::Relaxed,
        );
        if let Some(f) = frame {
            res.insert(
                "assumptions".into(),
                json!([format!(
                    "frame {f}: a load or store (ldr/str/ldp/stp, general or SIMD) through a base other than sp misses [sp, sp + {f}) (the function's own frame after its prologue)"
                )]),
            );
        }
        if std::env::var_os("REL_CERT_EXPLAIN").is_some() {
            let pre_p = lean_pre_t.clone().unwrap_or_default();
            let e = crate::search::explain_given(search::A64::new, l, r, &gv, &blocks, &pre_p);
            eprintln!("rust explain: {e}");
            if std::env::var_os("REL_SEARCH_ONLY").is_some() {
                std::process::exit(0);
            }
            res.insert("rust_explain".into(), e);
        }
        // `REL_STAGE1_NOCHECK=1` (native mode): stage 1 only prepares and prints the given
        // certificate; stage 2's `native_decide` (compiled) is the check. Stage 1 runs the checker in
        // the interpreter, which a large certificate (reorder blocks, `decBytes`) makes slow.
        let fr = frame.map_or("none".to_string(), |f| format!("(some {f})"));
        let chk = if stage1_nocheck(o) {
            "true".to_string()
        } else if std::env::var_os("REL_STAGE1_EXPLAIN").is_some() {
            // `REL_STAGE1_EXPLAIN=1`: no check, straight to the explanation (which stops at the
            // first failing segment)
            "false".to_string()
        } else if !self_addrs(&gv).is_empty() {
            // self calls: `checkS`'s parts (`checkS_parts`), each segment timed (`selfObs`)
            "selfOk".to_string()
        } else if !same_addrs(&gv).is_empty() {
            "ISA.AArch64.Rel.checkC codeL DL eL codeR DR eR X0".to_string()
        } else if observed(o, l, r, &blocks) {
            // one timed traversal (`Obs.checkStatsR`: `checkWithR`'s, with the goal mode's
            // decider; framed: `checkF`'s ISA and registers), its numbers and its first failure
            // printed (`REL stats`, `REL fail`)
            "why0.isNone".to_string()
        } else if (!typed(l, r) || o.lemmas.is_some()) && !o.kernel && blocks.is_empty() {
            // goal mode: the logged check (`--goal-secs` watches it)
            format!(
                "NoCompiler.Rel.Gen.checkWith ({isa}) (NoCompiler.ISA.RV64.Rel.logDec log (decH hand (refutesT X0.table X0.search))) ISA.AArch64.Rel.keep codeL DL eL codeR DR eR X0",
                isa = frame.map_or("ISA.AArch64.Rel.isa".to_string(), |f| format!(
                    "ISA.AArch64.Rel.isa.framed ISA.AArch64.Rel.frameWrT {f}"
                ))
            )
        } else if let Some(f) = frame {
            format!("ISA.AArch64.Rel.checkF {f} codeL DL eL codeR DR eR X0")
        } else if blocks.is_empty() {
            "ISA.AArch64.Rel.check codeL DL eL codeR DR eR X0".to_string()
        } else {
            "ISA.AArch64.Rel.checkB codeL DL eL codeR DR eR X0 blocks".to_string()
        };
        let explain_seg = std::env::var("REL_EXPLAIN_SEG").ok();
        let observe = if let (Some(segs), false) = (&explain_seg, self_addrs(&gv).is_empty()) {
            // `REL_EXPLAIN_SEG=I[,J..]`: only those cuts' segments, explained (`explainSCut`)
            format!(
                "for i in [{segs}] do
    for l in ISA.AArch64.Rel.explainSCut {fr} codeL DL codeR DR X0 i do
      IO.println s!\"REL why {{l}}\"
  let selfOk := false
  let why0 : Option NoCompiler.Rel.Gen.Fail := none"
            )
        } else if !self_addrs(&gv).is_empty() && !stage1_nocheck(o) {
            // one compiled pass over `checkS`'s parts: the rest, then each cut's segment with its
            // verdict and time (`REL seg I PC OK MS`); no explanation pass. `REL_STAGE1_SEGS=I,J`:
            // only those segments, observed, and the verdict false (no Stage 2)
            let (range, only) = match std::env::var("REL_STAGE1_SEGS") {
                Ok(v) => (format!("[{v}]"), "\n  selfOk := false"),
                Err(_) => ("List.range X0.cuts.length".to_string(), ""),
            };
            format!(
                "let t0 ← IO.monoNanosNow
  let restOk ← IO.lazyPure fun _ => ISA.AArch64.Rel.checkSRest {fr} codeL DL eL codeR DR eR X0
  let t1 ← IO.monoNanosNow
  IO.println s!\"REL seg rest - {{restOk}} {{(t1 - t0) / 1000000}}\"
  let mut selfOk := restOk
  for i in {range} do
    let s0 ← IO.monoNanosNow
    -- `checkSCut i` with its decider counted and timed (`Obs.statDec`: every decision, the
    -- table loads' included): `REL segstats`
    let S ← NoCompiler.Rel.Gen.Obs.Stats.new
    let b ← IO.lazyPure fun _ => X0.cuts[i]?.all (NoCompiler.Rel.Gen.checkCutC (ISA.AArch64.Rel.isaS X0.same X0.self X0.pre {fr}) (NoCompiler.Rel.Gen.Obs.statDec S (NoCompiler.Rel.decLem X0.lemmas (ISA.AArch64.Rel.decS X0 []))) ISA.AArch64.preservedRegs codeL DL codeR DR X0)
    let s1 ← IO.monoNanosNow
    let pc := (X0.cuts[i]?.map (·.pcL)).getD 0
    IO.println s!\"REL seg {{i}} {{pc.toNat}} {{b}} {{(s1 - s0) / 1000000}}\"
    IO.println s!\"REL segstats {{i}} {{← S.json 400}}\"
    selfOk := selfOk && b{only}
  let why0 : Option NoCompiler.Rel.Gen.Fail := none"
            )
        } else if observed(o, l, r, &blocks) && !stage1_nocheck(o) {
            let isa = frame.map_or("ISA.AArch64.Rel.isa".to_string(), |f| {
                format!("(ISA.AArch64.Rel.isa.framed ISA.AArch64.Rel.frameWrT {f})")
            });
            format!(
                "let S ← NoCompiler.Rel.Gen.Obs.Stats.new
  let t0 ← IO.monoNanosNow
  let (segs, why0) ← NoCompiler.Rel.Gen.Obs.checkStatsR {isa} (NoCompiler.Rel.Gen.Obs.statDec S (NoCompiler.ISA.RV64.Rel.logDec log (decH hand (NoCompiler.Rel.Gen.Obs.statRef S (refutesT X0.table X0.search))))) S ISA.AArch64.Rel.keep codeL DL eL codeR DR eR X0
  NoCompiler.Rel.Gen.Obs.report S segs why0 ((← IO.monoNanosNow) - t0)"
            )
        } else {
            "let why0 : Option NoCompiler.Rel.Gen.Fail := none".to_string()
        };
        format!(
            "let X0 : Cert := {gv}\n  let X0 := ({prepare}) X0\n  \
             {watch}\n  \
             {observe}\n  \
             let ok0 := {chk}\n  \
             let X := if ok0 && {k} then ISA.AArch64.Rel.withTable codeL DL eL codeR DR eR X0 else X0\n  \
             let ok := ok0",
            k = o.kernel,
            watch = goal_watch(o, l, r)
        )
    } else if let Some(cert) = if rust && !typed(l, r) {
        crate::search::ported_search(
            search::A64::new,
            o.kernel,
            l,
            r,
            outs,
            zone,
            &lean_pre_t,
            res,
        )
    } else {
        crate::checker::general::search_only("skipped (typed or Lean proposer)");
        None
    } {
        // the ported Lean search found a certificate its own check accepts: Lean checks it once
        res.insert("inference".into(), json!("rust"));
        res.insert("candidates".into(), json!(1));
        format!(
            "let X0 : Cert := {cert}\n  let X0 := ({prepare_once}) X0\n  \
             let ok0 := ISA.AArch64.Rel.check codeL DL eL codeR DR eR X0\n  \
             let X := if ok0 && {k} then ISA.AArch64.Rel.withTable codeL DL eL codeR DR eR X0 else X0\n  \
             let ok := ok0",
            k = o.kernel
        )
    } else if rust {
        let start = std::time::Instant::now();
        let proposed = crate::isa::aarch64::inference::propose(l, r, outs, zone, &samples);
        res.insert(
            "propose_seconds".into(),
            json!(start.elapsed().as_secs_f64()),
        );
        // a typed pair whose Rust candidates fail (or which gets none): the typed Lean proposer
        // (`inferT`: the point types' unary facts at the cuts, `equiv_of_sigU`)
        let typed_fallback = typed(l, r) && !o.no_sty && o.infer.is_empty();
        match proposed {
            Err(reason) if typed_fallback => {
                res.insert(
                    "inference_failure".into(),
                    json!({"code": reason.code, "message": reason.message}),
                );
                res.insert("inference".into(), json!("lean (no rust candidate)"));
                res.insert("candidates".into(), json!(0));
                format!("let (X, ok) := {lean_infer}")
            }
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
                            nocompiler_typed::target::Target::Aarch64,
                            text,
                            Some(outs64.clone()),
                            Some(zone),
                            Some(&l.labels),
                            Some(&r.labels),
                        )
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                res.insert("candidates".into(), json!(candidates.len()));
                format!(
                    "let candidates : List Cert := [{}]
  let prepare : Cert → Cert := {prepare}
  let (XR, okR) := candidates.foldl (fun acc cand =>
    if acc.2 then acc else
    let Y := ISA.AArch64.Rel.houdini (prepare cand) codeL DL eL codeR DR eR 8
    (Y, ISA.AArch64.Rel.check codeL DL eL codeR DR eR Y))
    (prepare {{ outs := [], zone := {zone} }}, false)
  IO.println s!\"REL inference rust\"
  let (X, ok) := if okR then
      ((if {} then ISA.AArch64.Rel.withTable codeL DL eL codeR DR eR XR else XR), true)
    else if {typed_fallback} then {lean_infer}
    else (XR, false)
  IO.println s!\"REL fallback {{!okR && {typed_fallback}}}\"",
                    candidates.join(", "),
                    o.kernel,
                )
            }
        }
    } else {
        res.insert("inference".into(), json!("lean"));
        format!("let (X, ok) := {lean_infer}")
    };
    // native mode keeps the sampled certificate (`minimize` runs only for the kernel's table); a
    // typed pair's theorem needs the signatures to imply its entry facts (`pre_ok`, `sigPreOk2`),
    // so when they do not, the certificate is minimized (cut facts, then entry facts) as in
    // kernel mode, and kept only if it still checks
    let fit = if !o.kernel && typed(l, r) && o.cert.is_none() {
        "let X := if ok && ISA.AArch64.Rel.uniCount X == 0 && !ISA.AArch64.Rel.sigPreOk2 sigL sigR X.pre then
      let Xm := ISA.AArch64.Rel.minimize X codeL DL eL codeR DR eR
      if ISA.AArch64.Rel.check codeL DL eL codeR DR eR Xm then Xm else X
    else X"
    } else {
        "pure ()"
    };
    // goals proved by hand (`--lemmas` `(goal …)` items) and the goal a rejection leaves open
    // (docs/implementation/relational-checker.md §9): untyped pairs in native mode
    // same-callee calls (`same` lines, Gen/SameCall.lean): the checker `checkC`, the listed
    // entries in both domains (native mode)
    // self calls (`self` lines, ISA/AArch64/Rel/SelfCall.lean): the checker `checkS`
    let selfs = self_addrs(&make);
    let mut same = same_addrs(&make);
    if !(same.is_empty() && selfs.is_empty()) && o.kernel {
        return Err("same-callee and self calls (`same`, `self`): native mode only for now".into());
    }
    let make = if !selfs.is_empty() {
        make.replace(
            "ISA.AArch64.Rel.check codeL",
            &format!(
                "ISA.AArch64.Rel.checkS {} codeL",
                frame.map_or("none".to_string(), |f| format!("(some {f})"))
            ),
        )
    } else if same.is_empty() {
        make
    } else {
        make.replace(
            "ISA.AArch64.Rel.check codeL",
            "ISA.AArch64.Rel.checkC codeL",
        )
    };
    same.extend(selfs.iter().copied());
    // (with same-callee calls Stage 1 decides with `checkC` alone: the goal-log run is the plain
    // checker, which would run the listed callees' code instead)
    let goal_mode =
        (!typed(l, r) || o.lemmas.is_some()) && !o.kernel && same.is_empty() && blocks.is_empty();
    let mut goals = load_goals_a64(o, goal_mode, tmp)?;
    let mk_head = |goals: &[GoalItem]| -> Result<String, String> {
        let mut base = with_same_dom(&header(l, r), &same);
        if !blocks.is_empty() {
            base = format!(
                "import NoCompiler.ISA.AArch64.Rel.Blocks\n{base}def blocks : List NoCompiler.Rel.Reorder.Block := [{}]\n",
                blocks.join(",\n  ")
            );
        }
        if goals.is_empty() {
            Ok(base + "def hand : HandRefs := []\n")
        } else {
            goals_head(&base, goals)
        }
    };
    let isa_t = frame.map_or("ISA.AArch64.Rel.isa".to_string(), |f| {
        format!("(ISA.AArch64.Rel.isa.framed ISA.AArch64.Rel.frameWrT {f})")
    });
    let logged = o.cert.is_some() && !stage1_nocheck(o) && blocks.is_empty();
    let goal_check = if observed(o, l, r, &blocks) && o.cert.is_some() {
        "stop.set true
  if !ok then
    if let some e ← log.last.get then IO.println s!\"REL goal {NoCompiler.ISA.RV64.Rel.litsLean e}\""
            .to_string()
    } else if goal_mode {
        format!(
            "stop.set true
  let ok := ok || (!{logged} && NoCompiler.Rel.Gen.checkWith {isa_t} (NoCompiler.ISA.RV64.Rel.logDec log (decH hand (refutesT X.table X.search))) ISA.AArch64.Rel.keep codeL DL eL codeR DR eR X)
  if !ok then
    if let some e ← log.last.get then IO.println s!\"REL goal {{NoCompiler.ISA.RV64.Rel.litsLean e}}\""
        )
    } else if o.cert.is_some() {
        // the certificate's preparation started the watcher (`goal_watch`)
        "stop.set true".to_string()
    } else {
        "pure ()".to_string()
    };
    // the log and the watcher (`goal_watch`); with a certificate its preparation declares them
    let goal_log = if !goal_mode || o.cert.is_some() {
        "pure ()".to_string()
    } else {
        goal_watch(o, l, r)
    };
    // the private frame for `explainS`
    let fr = frame.map_or("none".to_string(), |f| format!("(some {f})"));
    let mut head = mk_head(&goals)?;
    let mut in_head = goals.len();
    let mut round = 0u32;
    let (lr, ok) = loop {
        let stage1 = format!(
            "import NoCompiler.ISA.RV64.Rel.Certificate.Infer\nimport NoCompiler.Rel.Checker.Gen.Observe\n{}
#eval show IO Unit from do
  let start ← IO.monoNanosNow
  {goal_log}
  {make}
  {fit}
  {goal_check}
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!\"REL search_ns {{elapsed}}\"
  IO.println s!\"REL verdict {{ok && {}}}\"
  {paths}
  {weaker}
  IO.println s!\"REL cert {{X.toLean}}\"
  IO.println \"REL end\"
  -- the reasons, with the full decider; under `nosearch` with the check's own (no search, the
  -- goals assumed)
  if !ok && {explain} then
    let ex := if !X.self.isEmpty then ISA.AArch64.Rel.explainS {fr} codeL DL eL codeR DR eR X
      else if X.search then ISA.AArch64.Rel.explain codeL DL eL codeR DR eR X
      else ISA.AArch64.Rel.explainWith (decH hand (refutesT X.table X.search)) codeL DL eL codeR DR eR X
    for l in ex do IO.println s!\"REL why {{l}}\"
end RelCheck
",
            head,
            if o.kernel && typed(l, r) {
                "(if ISA.AArch64.Rel.uniCount X > 0 then ISA.AArch64.Rel.checkUV codeL DL eL codeR DR eR X else ISA.AArch64.Rel.checkV codeL DL eL codeR DR eR X)"
            } else if o.kernel {
                "ISA.AArch64.Rel.checkV codeL DL eL codeR DR eR X"
            } else {
                "true"
            },
            // the full re-exploration of the reasons (`explain`): only without the first
            // failure as data, or on request (`REL_EXPLAIN_FULL=1`)
            explain = !(observed(o, l, r, &blocks) && o.cert.is_some()
                || o.cert.is_some() && OBS_SELF.load(std::sync::atomic::Ordering::Relaxed))
                || std::env::var_os("REL_EXPLAIN_FULL").is_some(),
            paths = if typed(l, r) {
                "IO.println s!\"REL paths {ISA.AArch64.Rel.pathCountU X codeL DL eL codeR DR eR}\"\n  \
             IO.println s!\"REL uni {ISA.AArch64.Rel.uniCount X}\""
            } else {
                if stage1_nocheck(o) || observed(o, l, r, &blocks) && o.cert.is_some() {
                    // (observed: the segments' path counts are in `REL stats`)
                    "pure ()"
                } else {
                    "IO.println s!\"REL paths {ISA.AArch64.Rel.pathCount X codeL DL eL codeR DR eR}\""
                }
            },
            weaker = if typed(l, r) {
                "IO.println s!\"REL weaker {ISA.AArch64.Rel.sigWeaker sigL sigR}\""
            } else {
                "pure ()"
            },
        );
        let f1 = tmp.join("Stage1.lean");
        std::fs::write(&f1, &stage1).map_err(|e| e.to_string())?;
        let lr = crate::equivalence::run_lean(&f1, true, None);
        res.insert("infer_seconds".into(), json!(lr.secs));
        let Some(verdict) = crate::equivalence::rel_line(&lr.out, "verdict") else {
            res.insert("verdict".into(), json!("lean-error"));
            res.insert(
                "error".into(),
                json!(crate::equivalence::lean_diagnostic(&lr.out)),
            );
            // a run stopped (time or memory) still leaves the goals it reported as slow
            let mut slow = Vec::new();
            for line in lr.out.lines() {
                if let Some((secs, lits)) = line
                    .strip_prefix("REL slow ")
                    .and_then(|x| x.split_once(' '))
                {
                    if goals.iter().chain(&slow).any(|x: &GoalItem| x.lits == lits) {
                        continue;
                    }
                    let name = format!("slow_{}", goals.len() + slow.len() + 1);
                    let proof = if goals.len() + slow.len() >= SLOW_TRY {
                        crate::checker::general::GoalProof::Open(vec![format!(
                            "tactics not tried (past the first {SLOW_TRY} goals)"
                        )])
                    } else {
                        auto_goal(&name, lits, o.kernel, tmp)?
                    };
                    slow.push(GoalItem {
                        name,
                        lits: lits.to_string(),
                        proof,
                        found: Some(format!("undecided after {secs} s")),
                    });
                }
            }
            if !slow.is_empty() {
                goals.extend(slow);
                let (lem, slots) = write_goal_files(o.lemmas.as_deref(), &goals, tmp)?;
                res.insert("goals_file".into(), json!(lem.to_string_lossy()));
                res.insert("lemma_slots".into(), json!(slots.to_string_lossy()));
            }
            return Ok(2);
        };
        let ok = verdict.trim() == "true";
        if let Some(ns) =
            crate::equivalence::rel_line(&lr.out, "search_ns").and_then(|s| s.parse::<u64>().ok())
        {
            res.insert("lean_search_seconds".into(), json!(ns as f64 / 1e9));
        }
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
        // each goal undecided after `--goal-secs` (`REL slow SECS LITS`)
        for line in lr.out.lines() {
            if let Some((secs, lits)) = line
                .strip_prefix("REL slow ")
                .and_then(|x| x.split_once(' '))
            {
                if goals.iter().any(|x| x.lits == lits) {
                    continue;
                }
                let name = format!("slow_{}", goals.len() + 1);
                let proof = if goals.len() >= SLOW_TRY {
                    crate::checker::general::GoalProof::Open(vec![format!(
                        "tactics not tried (past the first {SLOW_TRY} goals)"
                    )])
                } else {
                    auto_goal(&name, lits, o.kernel, tmp)?
                };
                goals.push(GoalItem {
                    name,
                    lits: lits.to_string(),
                    proof,
                    found: Some(format!("undecided after {secs} s")),
                });
            }
        }
        // the goal the rejection left open, tried with the tactics; checked again with it while
        // `--goal-rounds` allows, or (a few times) when a tactic proved it
        if !ok {
            if let Some(lits) = crate::equivalence::rel_line(&lr.out, "goal") {
                let lits = lits.to_string();
                if !goals.iter().any(|x| x.lits == lits) {
                    let name = format!("goal_{}", goals.len() + 1);
                    let proof = auto_goal(&name, &lits, o.kernel, tmp)?;
                    let auto = proof.proved();
                    goals.push(GoalItem {
                        name,
                        lits,
                        proof,
                        found: Some(format!(
                            "the goal the rejection left open (round {})",
                            round + 1
                        )),
                    });
                    if round < o.goal_rounds || auto && round < o.goal_rounds + 8 {
                        round += 1;
                        in_head = goals.len();
                        head = mk_head(&goals)?;
                        continue;
                    }
                }
            }
        }
        break (lr, ok);
    };
    res.insert("goal_rounds".into(), json!(round));
    if let Some(inf) = crate::equivalence::rel_line(&lr.out, "inference") {
        res.insert("inference".into(), json!(inf.trim()));
    }
    let cert = crate::equivalence::rel_cert(&lr.out).ok_or("no certificate printed")?;
    res.insert(
        "verdict".into(),
        json!(if ok { "accept" } else { "reject" }),
    );
    if let Some(p) = crate::equivalence::rel_line(&lr.out, "paths") {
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
    res.insert("nodes".into(), json!(cert.matches("pcL :=").count()));
    if crate::equivalence::rel_line(&lr.out, "fallback").is_some_and(|f| f.trim() == "true") {
        // the Rust candidates failed: the typed Lean proposer's certificate
        res.insert("inference".into(), json!("lean (rust candidates failed)"));
    }
    let uni = crate::equivalence::rel_line(&lr.out, "uni")
        .and_then(|u| u.trim().parse::<u64>().ok())
        .unwrap_or(0);
    if typed(l, r) {
        res.insert("uni_facts".into(), json!(uni));
    }
    let mut why: Vec<String> = lr
        .out
        .lines()
        .filter_map(|x| x.strip_prefix("REL why "))
        .map(|w| crate::certificate::explain_text(nocompiler_typed::target::Target::Aarch64, w))
        .collect();
    // the observed Stage 1: its numbers and its first failure, as data
    crate::equivalence::observe::stage1(
        &lr.out,
        res,
        &mut why,
        nocompiler_typed::target::Target::Aarch64,
    );
    res.insert("why".into(), json!(why));
    let cert_lean = tmp.join("cert.lean");
    std::fs::write(&cert_lean, format!("{cert}\n")).map_err(|e| e.to_string())?;
    match crate::certificate::format_certificate(
        &cert,
        nocompiler_typed::target::Target::Aarch64,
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
    // the goals: how each is proved, the goal file and the slots of the open ones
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
                            nocompiler_typed::target::Target::Aarch64,
                            &x.lits
                        ),
                        x.found.as_deref().unwrap_or_default(),
                        x.proof.how()
                    ))
                    .collect::<Vec<_>>()
            ),
        );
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
                    "the path checker accepts; goals without a Lean proof: {}; fill the slots in {} and name the proofs in {} (proof lean FILE THEOREM) for a theorem",
                    assumed.join(", "),
                    slots.to_string_lossy(),
                    lem.to_string_lossy()
                )),
            );
            return Ok(0);
        }
    }
    if !ok || !o.proves() {
        if ok {
            res.insert("cert".into(), json!(cert_lean.to_string_lossy()));
        }
        return Ok(if ok { 0 } else { 1 });
    }
    let weaker =
        crate::equivalence::rel_line(&lr.out, "weaker").is_some_and(|w| w.trim() == "true");
    if typed(l, r) {
        res.insert("pre_weaker".into(), json!(weaker));
    }
    prove_cert(
        o,
        l,
        r,
        &cert,
        weaker,
        uni > 0,
        &head,
        in_head > 0,
        frame,
        tmp,
        res,
    )
}

/// The `(goal …)` items of `--lemmas` for an AArch64 pair: goals only (rewrite lemmas are the
/// RV64 shared graph's), for path proofs in native mode.
fn load_goals_a64(o: &Opts, goal_mode: bool, tmp: &Path) -> Result<Vec<GoalItem>, String> {
    let Some(f) = &o.lemmas else {
        return Ok(vec![]);
    };
    let src = std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?;
    if src.lines().any(|x| x.trim_start().starts_with("(lemma")) {
        return Err(format!(
            "{f}: AArch64 takes goals ((goal …) items) only; rewrite lemmas ((lemma …)) are RV64's"
        ));
    }
    if !goal_mode {
        return Err(
            "--lemmas on AArch64: goals need a native path proof without calls or reorder blocks"
                .into(),
        );
    }
    load_goals(o, tmp)
}

/// The slow goals (`--goal-secs`) the tactics are tried on; the others are left open for hand
/// proofs (a low `--goal-secs` finds many).
const SLOW_TRY: usize = 20;

/// The goal log and its stop flag, and (`--goal-secs`, default 60; 0: off) the watcher printing
/// each goal still undecided after that many seconds (`REL slow`); the watcher only where the
/// goals are logged (untyped, native), whose check sets the flag.
fn goal_watch(o: &Opts, l: &Side, r: &Side) -> String {
    let secs = o.goal_secs.unwrap_or(60);
    if typed(l, r) || o.kernel || secs == 0 {
        "let log ← NoCompiler.ISA.RV64.Rel.GoalLog.new\n  let stop ← IO.mkRef false".to_string()
    } else {
        format!(
            "let log ← NoCompiler.ISA.RV64.Rel.GoalLog.new\n  let stop ← IO.mkRef false\n  \
             let _ ← IO.asTask (NoCompiler.ISA.RV64.Rel.watchGoals log {secs} stop) .dedicated"
        )
    }
}

/// A given certificate on an untyped pair in native mode, without reorder blocks: Stage 1 runs
/// one timed traversal (`Obs.checkStatsR`) that prints its numbers and its first failure.
fn observed(o: &Opts, l: &Side, r: &Side, blocks: &[String]) -> bool {
    o.cert.is_some()
        && !o.kernel
        && !typed(l, r)
        && blocks.is_empty()
        && OBS_PLAIN.load(std::sync::atomic::Ordering::Relaxed)
}

/// The given certificate is checked by `checkWith` or, with a private frame, `checkF` (no
/// same-callee or self calls), which `Obs.checkStatsR` observes.
static OBS_PLAIN: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);

/// The given certificate has self calls: Stage 1 times its parts (`REL seg`) instead of explaining.
static OBS_SELF: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// `REL_STAGE1_NOCHECK=1` with a given certificate in native mode: stage 1 does not check it.
fn stage1_nocheck(o: &Opts) -> bool {
    o.cert.is_some() && !o.kernel && std::env::var_os("REL_STAGE1_NOCHECK").is_some()
}
