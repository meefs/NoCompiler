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

/// What a relational theorem covers, from the narrowest to the widest (the report's `scope`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, clap::ValueEnum)]
pub enum Scope {
    /// Two functions, from sources or bound to the bytes of linked ELF files.
    Function,
    /// A replaced region in its unchanged context: the replacement theorem (for two sources,
    /// two typed RV64 functions; for two linked ELF files, their bytes bound).
    Region,
    /// The run of the whole linked program.
    Program,
    /// From launch or reset to exit, under the start-up model.
    Deployment,
}

impl Scope {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Function => "function",
            Self::Region => "region",
            Self::Program => "program",
            Self::Deployment => "deployment",
        }
    }
}

/// The relation a theorem states (the report's `property`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, clap::ValueEnum)]
pub enum Property {
    /// Both sides compute the same results.
    Equivalence,
    /// Every outcome of the candidate is an outcome of the original.
    Refinement,
}

impl Property {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Equivalence => "equivalence",
            Self::Refinement => "refinement",
        }
    }
}

/// How the theorem is reached (the report's `route`), and the scope and property it gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Route {
    /// Several regions of one RV64 ELF (`l4multi`).
    MultiRegion,
    /// A built certificate module bound to two ELF files (AArch64, Thumb-2).
    Certificate,
    /// One RV64 region replaced in place (`l4gen`).
    RegionReplacement,
    /// Two functions bound to the bytes of two linked ELF files (L2).
    ElfBinding,
    /// As `ElfBinding`, and the files agree outside the replaced code.
    InPlace,
    /// Several functions of one ELF file replaced in place: `ElfBinding` per function, and the
    /// files agree outside the union of the replaced regions.
    InPlaceFunctions,
    /// An AArch64 shared library with a candidate placed by the tool (in place, unused text or a
    /// new segment), bound to the patched file (L2).
    Placed,
    /// Two typed RV64 functions (`RelCheck.verified_replacement`).
    TypedReplacement,
}

impl Route {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Self::MultiRegion => "multi-region",
            Self::Certificate => "certificate",
            Self::RegionReplacement => "region-replacement",
            Self::ElfBinding => "elf-binding",
            Self::InPlace => "in-place",
            Self::InPlaceFunctions => "in-place-functions",
            Self::Placed => "placed",
            Self::TypedReplacement => "typed-replacement",
        }
    }

    /// The scope and property of the theorem this route proves.
    pub(crate) fn gives(self) -> (Scope, Property) {
        match self {
            Self::MultiRegion | Self::Certificate | Self::RegionReplacement => {
                (Scope::Deployment, Property::Refinement)
            }
            Self::ElfBinding
            | Self::InPlace
            | Self::InPlaceFunctions
            | Self::Placed
            | Self::TypedReplacement => (Scope::Function, Property::Equivalence),
        }
    }
}

/// The replacement route's options (`equiv prove ORIG.elf CAND --function F`, `proof export`).
#[derive(clap::Args, Clone, Default)]
pub struct ReplacementOptions {
    /// Two ELF files: also prove that they are equal outside the replaced region (both
    /// ET_EXEC, the functions at the same address).
    #[arg(long)]
    pub in_place: bool,
    /// A Lean module exporting `MODULE.certificate`, the proof to bind to the two ELF files
    /// (AArch64, Thumb-2; a Thumb pair without it uses the certified firmware pair).
    #[arg(long, value_name = "MODULE", conflicts_with = "in_place")]
    pub certificate: Option<String>,
    /// A hand-written region equivalence `FUNC=Module.theorem` used for FUNC in place of the
    /// checks (repeatable; docs/specification/replacement.md). For one RV64 function,
    /// `FUNC=MODULE:THEOREM` proves the statement `proof export ORIG:FUNC CAND --name NAME` wrote
    /// (`<ROOT>.NAME.Region`, the observed registers only).
    #[arg(long, value_name = "FUNC=THEOREM")]
    pub region_proof: Vec<String>,
    /// The Lean module name of the generated instance (`<ROOT>.<NAME>`).
    #[arg(long, value_name = "NAME")]
    pub name: Option<String>,
    /// The module root of the generated modules: a dotted Lean module prefix that a `lean_lib`
    /// of the Lean project covers (default: `Generated`).
    #[arg(long, value_name = "ROOT")]
    pub module_root: Option<String>,
    /// The Lean project that receives the generated modules (default: lean).
    #[arg(long, value_name = "DIR")]
    pub lean_dir: Option<String>,
    /// Replace existing generated modules.
    #[arg(long)]
    pub overwrite: bool,
    /// Opt-in: also generate per-binary Lean scan modules under `<ROOT>.<NAME>*.Scan`.
    #[arg(long)]
    pub kernel_scans: bool,
    /// Out-of-place placement address inside `.text` (`HEX`, or `FUNC=HEX` repeatable for
    /// several functions).
    #[arg(long, value_name = "HEX | FUNC=HEX")]
    pub place: Vec<String>,
    /// A new segment, when no unused text holds the candidate, goes just below the lowest
    /// `PT_LOAD` and at or above `HEX`, the deployment's `vm.mmap_min_addr`. The program break
    /// stays, so heap addresses agree. Without it the segment goes above the break.
    #[arg(long, value_name = "HEX")]
    pub low_segment: Option<String>,
    /// AArch64 shared library (`ORIG.so:FUNCTION CAND.s[:FN]`): write the patched library to
    /// FILE, the candidate in place, in unused text (`--place HEX` to choose) or in a new segment
    /// (`--new-segment`, or when nothing else holds it), and prove it (docs/deployment.md).
    #[arg(long, value_name = "FILE")]
    pub patched: Option<String>,
    /// With `--patched`: place the candidate in a new segment even if unused text holds it.
    #[arg(long, requires = "patched")]
    pub new_segment: bool,
    /// The region's stack zone: bytes below the entry `sp` the candidate may leave different,
    /// followed after the region by the stack map.
    #[arg(long)]
    pub stack_zone: Option<u64>,
    /// One function: annotated assembly for the original region, with the same function name as
    /// the candidate (its linked words must match the ELF region).
    #[arg(long, hide = true, value_name = "FILE.s")]
    pub original_asm: Option<std::path::PathBuf>,
    /// One function: the candidate independently linked at the original region address, with
    /// the shared ELF context.
    #[arg(long, hide = true, value_name = "FILE.elf")]
    pub linked_candidate: Option<std::path::PathBuf>,
    /// One function: write the modules even if a precheck of a kernel scan fails.
    #[arg(long, hide = true)]
    pub force: bool,
    /// One function: the registers that may differ after the region (ABI names), for the dead
    /// maps' walks.
    #[arg(long, hide = true, value_name = "REGS")]
    pub dead_regs: Option<String>,
    /// One function: a candidate indirect call edge SOURCE:ENTRY (hex), whose coverage the
    /// caller proves in Lean.
    #[arg(long = "indirect-call", hide = true, value_parser = crate::deployment::analysis::continuations::parse_edge)]
    pub indirect_calls: Vec<(u64, u64)>,
}

impl ReplacementOptions {
    /// The first option given that only the replacement route takes.
    pub fn first_given(&self) -> Option<&'static str> {
        self.given().next()
    }

    pub(crate) fn given(&self) -> impl Iterator<Item = &'static str> {
        [
            ("--in-place", self.in_place),
            ("--certificate", self.certificate.is_some()),
            ("--region-proof", !self.region_proof.is_empty()),
            ("--name", self.name.is_some()),
            ("--module-root", self.module_root.is_some()),
            ("--lean-dir", self.lean_dir.is_some()),
            ("--overwrite", self.overwrite),
            ("--kernel-scans", self.kernel_scans),
            ("--place", !self.place.is_empty()),
            ("--low-segment", self.low_segment.is_some()),
            ("--patched", self.patched.is_some()),
            ("--new-segment", self.new_segment),
            ("--stack-zone", self.stack_zone.is_some()),
            ("--original-asm", self.original_asm.is_some()),
            ("--linked-candidate", self.linked_candidate.is_some()),
            ("--force", self.force),
            ("--dead-regs", self.dead_regs.is_some()),
            ("--indirect-call", !self.indirect_calls.is_empty()),
        ]
        .into_iter()
        .filter_map(|(n, on)| on.then_some(n))
    }

    /// The Lean project (`--lean-dir`, default `lean`).
    pub fn lean(&self) -> String {
        self.lean_dir.clone().unwrap_or_else(|| "lean".into())
    }
}

/// Prove that the candidate replaces the original: the strongest theorem available for the
/// inputs (ISA from the ELF), reported with the scope it covers and the assumptions left.
pub struct VerifyArgs {
    /// The original: a linked ELF file with `:FUNCTION[,FUNCTION…]` or `:START:END`, or RV64
    /// assembly `FILE.s[:FUNCTION]`.
    pub left: String,
    /// The candidate: assembly `FILE.s[:FUNCTION]` (one per function, comma-separated), or a
    /// linked ELF file.
    pub right: String,
    /// Store proof artifacts under this directory.
    pub keep: Option<String>,
    /// `Prove`: build and audit; `Export`: write the modules only.
    pub mode: VerificationMode,
    /// What the theorem must cover at least (default: what the inputs give).
    pub scope: Option<Scope>,
    /// The relation required.
    pub property: Option<Property>,
    /// The region certificate's proposer (`lean` or `rust`; default lean).
    pub infer: Option<String>,
    /// A supplied region certificate.
    pub cert: Option<String>,
    /// Two ELF files: hand-proved goals of the path checker (`--lemmas`) for the level-1 proof.
    pub lemmas: Option<String>,
    /// Two ELF files: the level-1 checker (`--strategy`: `STRATEGY`, or `F=STRATEGY[,G=…]` per
    /// function with several functions in place).
    pub strategy: Option<String>,
    /// Two ELF files: `--goal-secs` and `--goal-rounds` for the level-1 proof.
    pub goal_secs: Option<u64>,
    pub goal_rounds: u32,
    pub opts: ReplacementOptions,
}

/// The Lean name of a generated instance: the ELF's stem (and the function), alphanumeric,
/// starting with a capital.
pub(crate) fn l4_name(elf: &str, func: Option<&str>) -> String {
    let stem = std::path::Path::new(elf)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("Multi");
    let mut out = String::new();
    for part in std::iter::once(stem).chain(func) {
        let mut cs: Vec<char> = part.chars().filter(|c| c.is_ascii_alphanumeric()).collect();
        if let Some(c) = cs.first_mut() {
            *c = c.to_ascii_uppercase();
        }
        out.extend(cs);
    }
    if out.starts_with(|c: char| c.is_ascii_uppercase()) {
        out
    } else {
        format!("M{out}")
    }
}

/// The ELF machine of a file (`e_machine`), if it is an ELF file.
pub(crate) fn elf_machine(path: &str) -> Option<u16> {
    use std::io::Read;
    let mut head = [0u8; 20];
    std::fs::File::open(path).ok()?.read_exact(&mut head).ok()?;
    (head[..4] == *b"\x7fELF").then(|| u16::from_le_bytes([head[18], head[19]]))
}

pub(crate) const EM_ARM: u16 = 40;
pub(crate) const EM_AARCH64: u16 = 183;
pub(crate) const EM_RISCV: u16 = 243;

/// `ORIG.elf:F1,F2,…`: the ELF and the function names, when more than one (or one, with a
/// hand-written region proof, which the multi-region instance takes).
pub(crate) fn multi_functions(left: &str, region_proof: bool) -> Option<(&str, Vec<&str>)> {
    let (elf, fs) = left.rsplit_once(':')?;
    if !fs.contains(',')
        && !(region_proof && matches!(elf_machine(elf), Some(EM_RISCV | EM_AARCH64)))
    {
        return None;
    }
    Some((elf, fs.split(',').collect()))
}

use crate::deployment::inplace_multi::plain_strategy;

impl VerifyArgs {
    /// `ORIG:F,G PATCHED:F,G --in-place`: several functions replaced in place
    /// (`inplace_multi::verify`), each with its own `--cert`, `--lemmas` and `--strategy`.
    fn run_in_place_functions(
        &self,
        orig: &str,
        lefts: &[&str],
        patched: &str,
        rights: &[&str],
        outs: Option<&str>,
    ) -> (serde_json::Map<String, Value>, u8) {
        use crate::deployment::inplace_multi as m;
        let invalid = |error: String| {
            let res = serde_json::Map::from_iter([
                ("status".into(), json!("invalid-input")),
                ("error".into(), json!(error)),
            ]);
            (res, 3u8)
        };
        let per = |flag: &str, v: Option<&str>| m::per_function(flag, v, lefts);
        let (certs, lemmas, strategies) = match (
            per("--cert", self.cert.as_deref()),
            per("--lemmas", self.lemmas.as_deref()),
            per("--strategy", self.strategy.as_deref()),
        ) {
            (Ok(a), Ok(b), Ok(c)) => (a, b, c),
            (Err(e), _, _) | (_, Err(e), _) | (_, _, Err(e)) => return invalid(e),
        };
        if outs.is_some_and(|value| {
            value.split(',').any(|item| {
                !item
                    .split_once('=')
                    .is_some_and(|(range, _)| lefts.contains(&range))
            })
        }) {
            return invalid("--outs for several Thumb regions needs RANGE=REG[ REG…]".into());
        }
        let outs = match per("--outs", outs) {
            Ok(outs) => outs,
            Err(e) => return invalid(e),
        };
        let mut items = Vec::new();
        for (k, name) in lefts.iter().enumerate() {
            let strategy = match strategies[k].as_deref().map(m::parse_strategy) {
                None => Default::default(),
                Some(Ok(s)) => s,
                Some(Err(e)) => return invalid(e),
            };
            items.push(m::Item {
                name: name.to_string(),
                right: rights[k].to_string(),
                outs: outs[k]
                    .as_ref()
                    .map(|s| s.split_whitespace().collect::<Vec<_>>().join(",")),
                cert: certs[k].clone(),
                lemmas: lemmas[k].clone(),
                strategy,
            });
        }
        m::verify(
            orig,
            patched,
            &items,
            self.infer.as_deref().unwrap_or_default(),
            self.keep.as_deref(),
        )
    }

    /// `--patched FILE`: place the candidate in the AArch64 shared library, write the patched file,
    /// prove it (`image::verify` with the placement).
    fn run_placed(&self) -> (serde_json::Map<String, Value>, u8) {
        let fail = |status: &str, error: String, code: u8| {
            let res = serde_json::Map::from_iter([
                ("status".into(), json!(status)),
                ("error".into(), json!(error)),
            ]);
            (res, code)
        };
        let explicit = match self.opts.place.as_slice() {
            [] => None,
            [h] => match u64::from_str_radix(h.trim_start_matches("0x"), 16) {
                Ok(a) => Some(a),
                Err(e) => return fail("invalid-input", format!("--place {h}: {e}"), 3),
            },
            _ => {
                return fail(
                    "invalid-input",
                    "--place: one address with --patched".into(),
                    3,
                );
            }
        };
        let dir = match &self.keep {
            Some(k) => std::path::PathBuf::from(k),
            None => match nocompiler_proof::lean_runtime::workspace("place-", None) {
                Ok(w) => w.keep(),
                Err(e) => return fail("tool-error", format!("workspace: {e}"), 6),
            },
        };
        if let Err(e) = std::fs::create_dir_all(&dir) {
            return fail("tool-error", format!("{}: {e}", dir.display()), 6);
        }
        let out = std::path::PathBuf::from(self.opts.patched.as_deref().unwrap_or_default());
        let placed = match crate::deployment::placed::place(
            &self.left,
            &self.right,
            &out,
            explicit,
            self.opts.new_segment,
            &dir,
        ) {
            Ok(p) => p,
            Err(e) => return fail("invalid-input", e, 3),
        };
        eprintln!(
            "placed: {} at [{:#x}, {:#x}) -> {}",
            placed.kind, placed.start, placed.end, placed.patched
        );
        let strategy = match plain_strategy(self.strategy.as_deref()) {
            Ok(s) => s.unwrap_or_default(),
            Err(e) => return fail("invalid-input", e, 3),
        };
        crate::deployment::image::verify(
            &self.left,
            &placed.patched,
            Some(&dir.to_string_lossy()),
            false,
            &crate::deployment::image::Level1 {
                outs: None,
                infer: self.infer.clone().unwrap_or_default(),
                cert: self.cert.clone(),
                lemmas: self.lemmas.clone(),
                strategy,
                goal_secs: self.goal_secs,
                goal_rounds: self.goal_rounds,
            },
            Some(&placed),
        )
    }

    /// `--region-proof F=MODULE:THEOREM` for the one replaced function: the single-region
    /// instance's hand route, whose `MODULE` imports `<ROOT>.<NAME>.Region` (written by
    /// `proof export ORIG:FUNC CAND --name NAME`) and proves `Elf.region_equiv`'s statement (the
    /// observed registers only, `RegionEqV … obsV`). `F=Module.theorem` goes to the multi-region
    /// instance instead.
    fn single_region_proof(&self) -> Option<(&str, &str)> {
        let [p] = self.opts.region_proof.as_slice() else {
            return None;
        };
        let (_, what) = self.left.split_once(':')?;
        let (f, proof) = p.split_once('=')?;
        (f == what).then_some(())?;
        proof.split_once(':')
    }

    /// `prove ORIG.elf CAND.s --function FUNC` (or `ORIG.elf:START:END`), RV64: the generated L4
    /// instance (`l4gen`), built.
    pub(crate) fn run_l4(&self) -> (serde_json::Map<String, Value>, u8) {
        let mut res = serde_json::Map::new();
        let (elf, what) = self.left.split_once(':').unwrap_or((&self.left, ""));
        let func = (!what.contains(':') && !what.is_empty()).then_some(what);
        let o = &self.opts;
        let low_segment = match o
            .low_segment
            .as_deref()
            .map(crate::deployment::replacement::generate::parse_hex)
        {
            None => None,
            Some(Ok(v)) => Some(v),
            Some(Err(e)) => {
                res.insert("error".into(), json!(format!("--low-segment: {e}")));
                return (res, 2);
            }
        };
        let args = crate::deployment::replacement::generate::L4Args {
            region: self.left.clone(),
            cand: self.right.clone(),
            name: o
                .name
                .clone()
                .unwrap_or_else(|| l4_name(elf, func.or(Some("Region")))),
            module_root: o.module_root.clone().unwrap_or_default(),
            lean: o.lean().into(),
            keep: self.keep.clone().map(Into::into),
            build: self.mode == VerificationMode::Prove,
            force: o.force,
            overwrite: o.overwrite,
            kernel_scans: o.kernel_scans,
            place: o.place.first().cloned(),
            low_segment,
            stack_zone: o.stack_zone.unwrap_or(0),
            original_asm: o.original_asm.clone(),
            linked_candidate: o.linked_candidate.clone(),
            dead_regs: o.dead_regs.clone(),
            indirect_calls: o.indirect_calls.clone(),
            infer: self.infer.clone().unwrap_or_default(),
            cert: self.cert.clone().map(Into::into),
            region_proof: self
                .single_region_proof()
                .map(|(m, t)| (m.to_owned(), t.to_owned())),
            ..Default::default()
        };
        match args.generate() {
            Ok(Value::Object(m)) => {
                // Verified only through the audit (`l4gen::ProofBuild`): built is not enough.
                let verified = m.get("verified").and_then(Value::as_bool) == Some(true);
                res.extend(m);
                if verified {
                    res.insert("status".into(), json!("verified-l4"));
                    (res, 0)
                } else if self.mode == VerificationMode::Export {
                    res.insert("status".into(), json!("generated"));
                    (res, 0)
                } else {
                    res.insert("status".into(), json!("not-established"));
                    res.insert("reason".into(), json!("audit-failed"));
                    res.insert(
                        "error".into(),
                        json!("built without an accepted proof audit"),
                    );
                    (res, 1)
                }
            }
            Ok(v) => {
                res.insert("status".into(), json!("tool-error"));
                res.insert("error".into(), json!(format!("unexpected report {v}")));
                (res, 6)
            }
            Err(e) => {
                res.insert("status".into(), json!("not-established"));
                res.insert("reason".into(), json!(l4_failure_reason(&e)));
                res.insert("error".into(), json!(e));
                (res, 1)
            }
        }
    }

    /// `prove ORIG.elf C1.s,C2.s --function F1,F2`: the multi-region L4 instance (`l4multi`).
    pub(crate) fn run_multi(&self, elf: &str, fs: &[&str]) -> (serde_json::Map<String, Value>, u8) {
        let mut res = serde_json::Map::new();
        let cands: Vec<&str> = self.right.split(',').collect();
        let err = |m: String| {
            let mut r = serde_json::Map::new();
            r.insert("status".into(), json!("invalid-input"));
            r.insert("error".into(), json!(m));
            (r, 3u8)
        };
        if cands.len() != fs.len() {
            return err(format!(
                "{} functions but {} candidates (CANDIDATE is C1.s,C2.s,… in the same order)",
                fs.len(),
                cands.len()
            ));
        }
        let mut proofs = std::collections::BTreeMap::new();
        let o = &self.opts;
        for p in &o.region_proof {
            match p.split_once('=') {
                Some((f, t)) if fs.contains(&f) => {
                    proofs.insert(f, t);
                }
                _ => {
                    return err(format!(
                        "--region-proof {p}: expected FUNC=THEOREM, FUNC one of {fs:?}"
                    ));
                }
            }
        }
        let regions = fs
            .iter()
            .zip(&cands)
            .map(|(f, c)| match proofs.get(f) {
                Some(t) => format!("{f}:{c}@{t}"),
                None => format!("{f}:{c}"),
            })
            .collect();
        let name = o.name.clone().unwrap_or_else(|| l4_name(elf, None));
        let spec = crate::deployment::replacement::multi::MultiSpec {
            elf: elf.to_owned(),
            regions,
            name,
            module_root: o.module_root.clone().unwrap_or_default(),
            lean: o.lean().into(),
            keep: self.keep.clone().map(Into::into),
            build: self.mode == VerificationMode::Prove,
            force: false,
            overwrite: o.overwrite,
            kernel_scans: o.kernel_scans,
            place: o.place.clone(),
        };
        match spec.generate() {
            Ok(v) => {
                let verified = v.get("verified").and_then(Value::as_bool) == Some(true);
                res.insert(
                    "status".into(),
                    json!(if verified {
                        "verified-l4"
                    } else if self.mode == VerificationMode::Export {
                        "generated"
                    } else {
                        "not-established"
                    }),
                );
                if !verified && self.mode != VerificationMode::Export {
                    res.insert("reason".into(), json!("audit-failed"));
                }
                if let Value::Object(m) = v {
                    res.extend(m);
                }
                let code = if verified || self.mode == VerificationMode::Export {
                    0
                } else {
                    1
                };
                (res, code)
            }
            Err(e) => {
                res.insert("status".into(), json!("not-established"));
                res.insert("reason".into(), json!(l4_failure_reason(&e)));
                res.insert("error".into(), json!(e));
                (res, 1)
            }
        }
    }
}

/// Why a generated L4 instance is not established, from its generation error.
pub(crate) fn l4_failure_reason(e: &str) -> &'static str {
    if e.starts_with(crate::deployment::replacement::generate::AUDIT_FAILED) {
        "audit-failed"
    } else if e.starts_with(crate::deployment::replacement::generate::BUILD_FAILED) {
        "build-failed"
    } else if e.contains("not accepted") {
        "checker-incomplete"
    } else {
        "generation-failed"
    }
}

/// What a verified result covers: `scope`, `property` and `route` (and the former `level`), the
/// status `proved`, and the assumptions left (`assumptions`: the generated theorem's, else the
/// result's `hypotheses`).
pub(crate) fn report_level(res: &mut serde_json::Map<String, Value>, route: Route) {
    let level = match res.get("status").and_then(Value::as_str) {
        Some("verified-l4") => "L4",
        Some("verified-l2") => "L2",
        Some("verified-replacement") => "region",
        _ => return,
    };
    if level == "L2" {
        res.insert("redistribution_verified".into(), json!(false));
        res.insert("entry_and_live_out_verified".into(), json!(false));
        if res.get("target").and_then(Value::as_str) == Some("aarch64") {
            res.insert("simd_observations".into(), json!("unconstrained"));
        }
    }
    let (scope, property) = route.gives();
    res.insert("status".into(), json!("proved"));
    res.insert("level".into(), json!(level));
    res.insert("scope".into(), json!(scope.as_str()));
    res.insert("property".into(), json!(property.as_str()));
    res.insert("route".into(), json!(route.as_str()));
    if !res.contains_key("assumptions") {
        let hs = res.get("hypotheses").and_then(Value::as_array).cloned();
        res.insert(
            "assumptions".into(),
            json!(
                hs.unwrap_or_default()
                    .iter()
                    .map(assumption)
                    .collect::<Vec<_>>()
            ),
        );
    }
}

/// One entry of a result's `hypotheses` as an assumption `{name, kind, statement?}`: `kind` is
/// `input-precondition` (what the caller of the function guarantees: entry states, return
/// address, precondition), `deployment` (how the code is loaded and protected) or `environment`
/// (the machine and the system around it).
pub(crate) fn assumption(h: &Value) -> Value {
    let name = h
        .get("name")
        .or(Some(h))
        .and_then(Value::as_str)
        .unwrap_or_default();
    let kind = match (name, h.get("category").and_then(Value::as_str)) {
        ("leftReady" | "rightReady" | "mapped" | "protectCode", _) => "deployment",
        ("entries" | "retR" | "pre", _) | (_, Some("input-contract")) => "input-precondition",
        _ => "environment",
    };
    let mut a = json!({"name": name, "kind": kind});
    if let Some(w) = h.get("what") {
        a["statement"] = w.clone();
    }
    a
}

impl VerifyArgs {
    pub fn run(&self) -> std::process::ExitCode {
        self.run_with_outs(None)
    }

    pub(crate) fn run_with_outs(&self, outs: Option<String>) -> std::process::ExitCode {
        // the ISA from the original ELF and the certificate module
        let left_elf = crate::deployment::image::elf_path(&self.left)
            .or_else(|| elf_machine(&self.left).map(|_| self.left.as_str()));
        let right_elf = crate::deployment::image::elf_path(&self.right)
            .or_else(|| elf_machine(&self.right).map(|_| self.right.as_str()));
        let machine = left_elf.and_then(elf_machine);
        let certificate = self.opts.certificate.as_deref();
        let invalid = |error: String| {
            let res = serde_json::Map::from_iter([
                ("status".into(), json!("invalid-input")),
                ("error".into(), json!(error)),
            ]);
            (res, 3u8)
        };
        let multi = multi_functions(&self.left, !self.opts.region_proof.is_empty())
            .filter(|_| self.single_region_proof().is_none());
        // several functions of two ELF files, in place (`ORIG:F,G PATCHED:F,G`)
        let in_place_functions = (self.opts.in_place && right_elf.is_some())
            .then(|| {
                let (orig, l) = crate::deployment::inplace_multi::spec_items(&self.left)?;
                let (patched, r) = crate::deployment::inplace_multi::spec_items(&self.right)?;
                (l.len() >= 2 && l.len() == r.len()).then_some((orig, l, patched, r))
            })
            .flatten();
        // two Thumb-2 functions of ELF files (`FILE.elf:FN` or `FILE.elf:START:END` on both sides,
        // no certificate module): the function-level binding (`image::verify`), in place with
        // `--in-place`; two whole firmware files go to the certificate route
        let thumb_functions = machine == Some(EM_ARM)
            && left_elf.is_some_and(|p| p != self.left)
            && right_elf.is_some_and(|p| p != self.right);
        let route = if in_place_functions.is_some() {
            Route::InPlaceFunctions
        } else if self.opts.patched.is_some() {
            if machine != Some(EM_AARCH64) || right_elf.is_some() {
                return finish(invalid(
                    "--patched applies to an AArch64 shared library and a candidate: \
                     ORIG.so:FUNCTION CAND.s[:FN]"
                        .into(),
                ));
            }
            Route::Placed
        } else if self.single_region_proof().is_some() && machine == Some(EM_RISCV) {
            Route::RegionReplacement
        } else if !self.opts.region_proof.is_empty() && multi.is_none() {
            return finish(invalid(
                "--region-proof applies to RV64 ORIG.elf CANDIDATE --function FUNC[,FUNC]".into(),
            ));
        } else if multi.is_some() {
            Route::MultiRegion
        } else if (machine == Some(EM_ARM) && (certificate.is_some() || !thumb_functions))
            || (certificate.is_some() && machine == Some(EM_AARCH64))
        {
            Route::Certificate
        } else if matches!(machine, Some(EM_RISCV | EM_AARCH64))
            && right_elf.is_none()
            && !self.opts.in_place
        {
            Route::RegionReplacement
        } else if crate::deployment::image::is_elf_pair(&self.left, &self.right) {
            if self.opts.in_place {
                Route::InPlace
            } else {
                Route::ElfBinding
            }
        } else if self.opts.in_place {
            return finish(invalid("--in-place applies to two linked ELF files".into()));
        } else {
            Route::TypedReplacement
        };
        if outs.is_some() && !matches!(route, Route::InPlace | Route::InPlaceFunctions) {
            return finish(invalid(
                "--outs requires an in-place Thumb region proof".into(),
            ));
        }
        let partial_range = matches!(
            route,
            Route::InPlaceFunctions | Route::InPlace | Route::ElfBinding | Route::Placed
        ) && [&self.left, &self.right]
            .iter()
            .any(|s| crate::deployment::image::contains_range(s));
        if partial_range && self.scope == Some(Scope::Function) {
            return finish(invalid(
                "--scope function cannot be established from explicit byte ranges".into(),
            ));
        }
        // What the inputs can give, against what was asked for, before any proof is run.
        let (scope, property) = route.gives();
        // `region` asks for the replacement route, which every route here is
        if let Some(want) = self.scope.filter(|w| *w > scope && *w > Scope::Region) {
            return finish(invalid(format!(
                "--scope {}: these inputs give a {}-scope theorem ({}); a program or deployment \
                 theorem needs ORIG.elf CANDIDATE --function FUNC, or two ELF files with \
                 --certificate",
                want.as_str(),
                scope.as_str(),
                route.as_str()
            )));
        }
        if self.property == Some(Property::Equivalence) && property == Property::Refinement {
            return finish(invalid(format!(
                "--property equivalence: the {} route proves refinement ({}-scope)",
                route.as_str(),
                scope.as_str()
            )));
        }
        let deployed = match route {
            Route::MultiRegion => {
                let (elf, fs) = multi.expect("route");
                Some(self.run_multi(elf, &fs))
            }
            Route::Certificate if machine == Some(EM_ARM) => {
                Some(crate::deployment::image::verify_thumb_l4(
                    left_elf.unwrap_or(&self.left),
                    right_elf.unwrap_or(&self.right),
                    certificate,
                    self.keep.as_deref(),
                ))
            }
            Route::Certificate => Some(crate::deployment::image::verify_a64_l4(
                left_elf.unwrap_or(&self.left),
                right_elf.unwrap_or(&self.right),
                certificate.expect("route"),
                self.keep.as_deref(),
            )),
            Route::RegionReplacement => Some(self.run_l4()),
            Route::ElfBinding | Route::InPlace => Some(crate::deployment::image::verify(
                &self.left,
                &self.right,
                self.keep.as_deref(),
                self.opts.in_place,
                &crate::deployment::image::Level1 {
                    outs,
                    infer: self.infer.clone().unwrap_or_default(),
                    cert: self.cert.clone(),
                    lemmas: self.lemmas.clone(),
                    strategy: match plain_strategy(self.strategy.as_deref()) {
                        Ok(s) => s.unwrap_or_default(),
                        Err(e) => return finish(invalid(e)),
                    },
                    goal_secs: self.goal_secs,
                    goal_rounds: self.goal_rounds,
                },
                None,
            )),
            Route::Placed => Some(self.run_placed()),
            Route::InPlaceFunctions => {
                let (orig, l, patched, r) = in_place_functions.expect("route");
                Some(self.run_in_place_functions(orig, &l, patched, &r, outs.as_deref()))
            }
            Route::TypedReplacement => None,
        };
        if let Some((mut res, code)) = deployed {
            report_level(&mut res, route);
            if partial_range && res.get("level").and_then(Value::as_str) == Some("L2") {
                res.insert("status".into(), json!("region-proved"));
                res.insert("scope".into(), json!("region"));
                res.insert("optimization_verified".into(), json!(false));
            }
            return finish((res, code));
        }
        let o = Opts {
            left: self.left.clone(),
            right: self.right.clone(),
            keep: self.keep.clone(),
            infer: self.infer.clone().unwrap_or_default(),
            kernel: true,
            mode: VerificationMode::Prove,
            replacement: true,
            ..Opts::default()
        };
        let missing = [&o.left, &o.right].into_iter().find_map(|spec| {
            let (path, _) = source_spec(spec);
            std::fs::read_to_string(&path)
                .err()
                .map(|e| format!("{path}: {e}"))
        });
        let (mut res, code) = if let Some(error) = missing {
            (
                Map::from_iter([
                    ("status".into(), json!("invalid-input")),
                    ("error".into(), json!(error)),
                ]),
                3,
            )
        } else {
            match prove(&o) {
                Ok(result) => result,
                Err(e) => (Map::from_iter([("error".into(), json!(e))]), 6),
            }
        };
        let success = code == 0 && res.get("theorem").is_some();
        let code = if success {
            res.insert("status".into(), json!("verified-replacement"));
            report_level(&mut res, route);
            0
        } else {
            res.entry("status").or_insert_with(|| {
                json!(if code == 6 {
                    "tool-error"
                } else {
                    "not-established"
                })
            });
            match res["status"].as_str() {
                Some("invalid-input") => 3,
                Some("unsupported") => 4,
                Some("resource-limit") => 5,
                Some("tool-error") => 6,
                _ => 1,
            }
        };
        finish((res, code))
    }
}

/// Print a replacement report (JSON on stdout, the status on stderr) and exit with its code.
fn finish((mut res, code): (serde_json::Map<String, Value>, u8)) -> std::process::ExitCode {
    res.insert("schema_version".into(), json!(1));
    crate::equivalence::observe::finish(&mut res, code);
    eprintln!("{}", res["status"].as_str().unwrap_or_default());
    println!("{}", Value::Object(res));
    std::process::ExitCode::from(code)
}
