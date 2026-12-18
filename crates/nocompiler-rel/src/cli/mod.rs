//! The pieces of the `equiv` command line below its routing (`cli/equiv.rs`): the linked-range
//! checker (`equiv dev check-ranges --left L.elf:ENTRY:SIZE --right R.elf:ENTRY:SIZE`, a verdict
//! on two straight-line functions from a shared term graph, `checker::straight_line`), certificate inference on
//! linked ranges (`equiv cert infer`, candidates in the text notation of relcert.rs, best first,
//! separated by lines `---`), lemma files (`equiv dev lemmas`), signatures (`equiv dev sig`),
//! and the checks of `equiv check|prove`'s inputs and its report status. Nothing printed is
//! trusted: `equiv prove` has the Lean checker decide (docs/specification/equivalence.md).

pub mod cert;
pub mod equiv;
pub mod object;

use crate::isa::rv64::emu::Code;
use crate::{
    certificate::inference, checker::sigpre, checker::straight_line, equivalence, isa::rv64::rules,
};
use clap::Args;
use nocompiler_typed::target::Target;
use serde_json::{Map, Value, json};
use std::process::ExitCode;

// Moved to `nocompiler_typed::toolchain`.
pub(crate) use nocompiler_proof::lean_runtime::memory_limit;

pub(crate) const BAD_INPUT: u8 = 3;

fn input_error(error: impl std::fmt::Display) -> ExitCode {
    eprintln!("{error}");
    ExitCode::from(BAD_INPUT)
}

#[derive(Clone)]
struct LinkedSide {
    file: String,
    entry: u64,
    end: u64,
}

fn linked_side(spec: &str) -> Result<LinkedSide, String> {
    let mut parts = spec.rsplitn(3, ':');
    let size = parts.next().ok_or("expected FILE:ENTRY:SIZE")?;
    let entry = parts.next().ok_or("expected FILE:ENTRY:SIZE")?;
    let file = parts
        .next()
        .filter(|f| !f.is_empty())
        .ok_or("expected FILE:ENTRY:SIZE")?;
    let num = |s: &str| {
        let s = s.trim();
        match s.strip_prefix("0x") {
            Some(h) => u64::from_str_radix(h, 16),
            None => s.parse(),
        }
        .map_err(|e| format!("{s}: {e}"))
    };
    let (entry, size) = (num(entry)?, num(size)?);
    let end = entry
        .checked_add(size)
        .ok_or("function address range overflows u64")?;
    if size == 0 || entry % 4 != 0 || size % 4 != 0 {
        return Err("function range must contain whole aligned instructions".into());
    }
    Ok(LinkedSide {
        file: file.into(),
        entry,
        end,
    })
}

fn side(spec: &LinkedSide) -> Result<Code, String> {
    let LinkedSide {
        file,
        entry,
        end: hi,
    } = spec;
    let (entry, hi) = (*entry, *hi);
    let bytes = std::fs::read(file).map_err(|e| format!("{file}: {e}"))?;
    let t = nocompiler_rv::Text::of_elf(&bytes).map_err(|e| format!("{file}: {e}"))?;
    let text_end = u128::from(t.text_addr) + t.text.len() as u128 * 4;
    if entry < t.text_addr || u128::from(hi) > text_end {
        return Err(format!("{file}: function range falls outside .text"));
    }
    Ok(Code {
        base: t.text_addr,
        words: t.text,
        lo: entry,
        hi,
        extra: Vec::new(),
    })
}

pub(crate) fn replay_image(spec: &str) -> Result<(std::path::PathBuf, Code, usize), String> {
    let LinkedSide { file, entry, end } = linked_side(spec)?;
    let path = std::fs::canonicalize(&file).map_err(|e| format!("{file}: {e}"))?;
    let bytes = std::fs::read(&path).map_err(|e| format!("{file}: {e}"))?;
    let elf = nocompiler_format::elf64::Elf::parse(&bytes).map_err(|e| format!("{file}: {e}"))?;
    if elf.machine != nocompiler_format::elf64::EM_RISCV || bytes.get(16..18) != Some(&[2, 0]) {
        return Err(format!("{file}: expected an RV64 static executable"));
    }
    let size = usize::try_from(end - entry).map_err(|_| "ELF range is too large")?;
    let region = elf
        .executable_load_bytes(entry, size)
        .ok_or_else(|| format!("{file}: range must be in one executable file-backed PT_LOAD"))?;
    let words = region
        .chunks_exact(4)
        .enumerate()
        .map(|(i, raw)| {
            let word = u32::from_le_bytes(raw.try_into().unwrap());
            let pc = entry + 4 * i as u64;
            if word & 3 != 3 || word & 31 == 31 {
                return Err(format!("{file}: unsupported instruction width at {pc:#x}"));
            }
            if nocompiler_rv::isa::decode(word).is_none() {
                return Err(format!(
                    "{file}: unsupported RV64 encoding at {pc:#x}: {word:#010x}"
                ));
            }
            Ok(word)
        })
        .collect::<Result<_, _>>()?;
    Ok((
        path,
        Code {
            base: entry,
            words,
            lo: entry,
            hi: end,
            extra: Vec::new(),
        },
        bytes.len(),
    ))
}

/// The precondition of the signature in `FILE.s` or `FILE.s:FUNCTION`.
fn load_sig(spec: &str) -> Result<sigpre::SigPre, String> {
    let (f, name) = match spec.rsplit_once(':') {
        Some((f, n)) if !n.contains('/') && !n.is_empty() => (f, Some(n)),
        _ => (spec, None),
    };
    std::fs::read_to_string(f)
        .map_err(|e| e.to_string())
        .and_then(|t| sigpre::from_asm(&t, name))
}

/// Who vouches for a lemma, for the verdict.
fn provenance(l: &rules::Lemma) -> String {
    match (&l.proof, l.lean_ok, l.smt) {
        (Some((_, t)), true, _) => format!("proved in Lean: {t}"),
        (_, _, Some(true)) => "proved by SMT".into(),
        (Some((f, t)), false, _) => {
            format!("ASSUMED: Lean proof {t} in {f} claimed, not checked (pass --lean-check)")
        }
        _ => "ASSUMED: needs a Lean proof".into(),
    }
}

/// The Lean project for `--lean-check`: `REL_LEAN_DIR`, else the one every Lean-backed command
/// uses (`nocompiler_proof::lean_dir::default_lean_dir`) when it is there, else a `lean/` above the
/// binary or the working directory.
pub(crate) fn lean_dir() -> std::path::PathBuf {
    if let Ok(d) = std::env::var("REL_LEAN_DIR") {
        return d.into();
    }
    let default = nocompiler_proof::lean_dir::default_lean_dir();
    if default.join("lakefile.toml").exists() {
        return default;
    }
    let exe = std::env::current_exe().unwrap_or_default();
    let cwd = std::env::current_dir().unwrap_or_default();
    [exe, cwd]
        .iter()
        .find_map(|d| {
            d.ancestors()
                .find(|p| p.join("lean/lakefile.toml").exists())
                .map(|p| p.join("lean"))
        })
        .unwrap_or(default)
}

/// Read a lemma file, check its lemmas with the SMT solver, and (with `lean`) have Lean check
/// the claimed proofs. Prints the statements nobody vouches for.
fn load_lemmas(f: &str, lean: bool) -> Result<Vec<rules::Lemma>, String> {
    let src = std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?;
    let dir = std::path::Path::new(f)
        .parent()
        .unwrap_or(std::path::Path::new("."));
    let mut lemmas = rules::parse(&src, dir).map_err(|e| format!("{f}: {e}"))?;
    rules::check_lemmas(&mut lemmas);
    if lean {
        rules::lean_check(&mut lemmas, &lean_dir())
            .map_err(|e| format!("{f}: Lean rejected the claimed proofs:\n{e}"))?;
        let ax = rules::LEAN_AXIOMS.with(|a| a.borrow().clone());
        if !ax.is_empty() {
            eprintln!(
                "Lean proofs of the lemmas use the axioms: {}",
                ax.join(", ")
            );
        }
    }
    for lm in lemmas
        .iter()
        .filter(|l| l.smt == Some(false) && l.proof.is_none())
    {
        eprintln!(
            "lemma {}: not proved by the SMT solver; the verdict assumes it (Lean proof needed):",
            lm.name
        );
        eprintln!(
            "{}",
            rules::lean_statement(lm)
                .lines()
                .map(|l| format!("    {l}"))
                .collect::<Vec<_>>()
                .join("\n")
        );
    }
    Ok(lemmas)
}

/// `nocompiler equiv dev lemmas FILE.lem [--lean-check] [--emit-lean OUT.lean]`: check a lemma file
/// alone, and print who vouches for each lemma.
pub(crate) fn lemmas_cmd(args: LemmaArgs) -> ExitCode {
    let f = &args.file;
    let lemmas = match load_lemmas(f, args.lean_check) {
        Ok(l) => l,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::from(1);
        }
    };
    if let Some(out) = args.emit_lean {
        match rules::lean_check_file(&lemmas) {
            Ok(Some(t)) => {
                if let Err(e) = std::fs::write(&out, t) {
                    eprintln!("{out}: {e}");
                    return ExitCode::from(2);
                }
            }
            Ok(None) => eprintln!("no lemma claims a Lean proof; {out} not written"),
            Err(e) => {
                eprintln!("{e}");
                return ExitCode::from(2);
            }
        }
    }
    if args.lean_rules {
        // one Lean `Rule` term per line, for prove
        for l in &lemmas {
            match rules::lean_rule(l) {
                Ok(t) => {
                    println!("RULE {} {t}", l.name);
                    // the lemma's Lean statement, and whether the file names a Lean proof of it
                    println!("PROP {} {}", l.name, rules::lean_prop(l));
                    if l.proof.is_some() {
                        println!("NAMED {}", l.name);
                    }
                }
                Err(e) => {
                    eprintln!("{}: {e}", l.name);
                    return ExitCode::from(1);
                }
            }
        }
        return ExitCode::SUCCESS;
    }
    for l in &lemmas {
        println!("{}: {}", l.name, provenance(l));
    }
    ExitCode::SUCCESS
}

#[derive(Args)]
pub struct LemmaArgs {
    file: String,
    #[arg(long)]
    lean_check: bool,
    #[arg(long)]
    emit_lean: Option<String>,
    #[arg(long)]
    lean_rules: bool,
}

#[derive(Args)]
struct LinkedPair {
    #[arg(long, value_name = "FILE:ENTRY:SIZE", value_parser = linked_side)]
    left: LinkedSide,
    #[arg(long, value_name = "FILE:ENTRY:SIZE", value_parser = linked_side)]
    right: LinkedSide,
    /// RV64 output registers as a comma-separated list.
    #[arg(long, default_value = "10", value_parser = registers)]
    outs: RvRegisters,
    /// Unobserved stack bytes below the entry stack pointer.
    #[arg(long)]
    zone: Option<u64>,
}

impl LinkedPair {
    fn load(&self) -> Result<(Code, Code), String> {
        Ok((side(&self.left)?, side(&self.right)?))
    }
}

#[derive(Clone)]
struct RvRegisters(Vec<u8>);

fn registers(value: &str) -> Result<RvRegisters, String> {
    if value.is_empty() {
        return Ok(RvRegisters(vec![]));
    }
    value
        .split(',')
        .map(|r| reg_num(r).ok_or_else(|| format!("unknown RV64 register {r:?}")))
        .collect::<Result<_, _>>()
        .map(RvRegisters)
}

fn signed_range(value: &str) -> Result<(u8, (i64, i64)), &'static str> {
    let [reg, lo, hi] = value
        .split(':')
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| "expected REG:LO:HI")?;
    match (reg_num(reg), lo.parse(), hi.parse()) {
        (Some(reg), Ok(lo), Ok(hi)) if lo <= hi => Ok((reg, (lo, hi))),
        _ => Err("expected REG:LO:HI with a valid RV64 register and LO <= HI"),
    }
}

#[derive(Args)]
pub struct CheckArgs {
    #[command(flatten)]
    pair: LinkedPair,
    #[arg(long, value_parser = |s: &str| u64::from_str_radix(s.strip_prefix("0x").unwrap_or(s), 16))]
    bound: Option<u64>,
    #[arg(long)]
    sig: Option<String>,
    #[arg(long)]
    lemmas: Option<String>,
    #[arg(long, requires = "lemmas")]
    lean_check: bool,
    #[arg(long, value_parser = registers)]
    sext: Option<RvRegisters>,
    #[arg(long = "range", value_parser = signed_range)]
    ranges: Vec<(u8, (i64, i64))>,
    #[arg(long = "assume")]
    assumptions: Vec<String>,
    /// Write the verdict and lemma provenance as one JSON object.
    #[arg(long)]
    json: bool,
}

#[derive(Args)]
pub struct InferArgs {
    #[command(flatten)]
    pair: LinkedPair,
    /// Functions the left side calls, run as part of it (ADDR:SIZE, repeatable).
    #[arg(long, value_parser = callee_range)]
    left_extra: Vec<(u64, u64)>,
    /// Functions the right side calls (ADDR:SIZE, repeatable).
    #[arg(long, value_parser = callee_range)]
    right_extra: Vec<(u64, u64)>,
    #[arg(long, conflicts_with = "zone")]
    zone_auto: bool,
    #[arg(long)]
    no_buffer_facts: bool,
    /// The left function's typed export (`nocompiler-typed check --export-json`), FILE.json:FN:
    /// entry states are sampled to meet its signature.
    #[arg(long)]
    left_typed: Option<String>,
    /// The right function's typed export, FILE.json:FN.
    #[arg(long)]
    right_typed: Option<String>,
    #[arg(long, default_value_t = 48, value_parser = clap::value_parser!(u64).range(1..))]
    runs: u64,
    #[arg(long, default_value_t = 0x9e3779b97f4a7c15)]
    seed: u64,
    /// Report candidates and any sampled divergence as JSON.
    #[arg(long)]
    json: bool,
}

pub(crate) fn link_tag(tag: &str) -> Result<String, &'static str> {
    let path = std::path::Path::new(tag);
    match (path.components().next(), path.file_name()) {
        (Some(std::path::Component::Normal(part)), Some(name)) if part == tag && name == tag => {
            Ok(tag.into())
        }
        _ => Err("expected a single artifact name"),
    }
}

/// `nocompiler-rel ARGS…` (see `cli::equiv`).
pub fn run(args: Vec<String>) -> ExitCode {
    crate::cli::equiv::run(args)
}

/// `equiv dev sig FILE.s[:FN]`: the signature's regions and input ranges, as JSON.
pub(crate) fn sig(source: &str) -> ExitCode {
    match load_sig(source) {
        Ok(p) => {
            let mut bounds: Vec<_> = p.bounds.iter().map(|(&(r, o), &m)| (r, o, m)).collect();
            bounds.sort();
            println!("{}", json!({"regions": p.regions, "bounds": bounds}));
            ExitCode::SUCCESS
        }
        Err(e) => input_error(format!("{source}: {e}")),
    }
}

impl CheckArgs {
    pub(crate) fn run(self) -> ExitCode {
        let (cl, cr) = match self.pair.load() {
            Ok(sides) => sides,
            Err(e) => return input_error(e),
        };
        let entry = straight_line::EntryFacts {
            sext: self.sext.map_or_else(Vec::new, |regs| regs.0),
            range: self.ranges.into_iter().collect(),
            assume: self.assumptions,
        };
        let outs: Vec<usize> = self.pair.outs.0.into_iter().map(usize::from).collect();
        let t = std::time::Instant::now();
        let lemmas = match &self.lemmas {
            None => vec![],
            Some(f) => match load_lemmas(f, self.lean_check) {
                Ok(l) => l,
                Err(e) => {
                    eprintln!("{e}");
                    return ExitCode::from(BAD_INPUT);
                }
            },
        };
        let pre = match &self.sig {
            None => None,
            Some(spec) => match load_sig(spec) {
                Ok(p) => {
                    eprintln!(
                        "precondition from the signature: regions {}; {} input words bounded",
                        p.regions
                            .iter()
                            .map(|(r, o, n, w)| format!(
                                "x{r}+{o}:{n}{}",
                                if *w { " rw" } else { "" }
                            ))
                            .collect::<Vec<_>>()
                            .join(", "),
                        p.bounds.len()
                    );
                    Some(p)
                }
                Err(e) => {
                    eprintln!("{spec}: {e}");
                    return ExitCode::from(BAD_INPUT);
                }
            },
        };
        let lemmas = std::rc::Rc::new(lemmas);
        let v = straight_line::check(
            &cl,
            cl.lo,
            &cr,
            cr.lo,
            &outs,
            self.pair.zone.unwrap_or(0),
            self.bound,
            pre,
            lemmas.clone(),
            entry,
        );
        let used: Vec<_> = v
            .used
            .iter()
            .map(|(name, count)| {
                let by = lemmas
                    .iter()
                    .find(|l| &l.name == name)
                    .map(provenance)
                    .unwrap_or_default();
                (name, count, by)
            })
            .collect();
        if self.json {
            println!(
                "{}",
                json!({
                    "schema_version": 1,
                    "target": "riscv64",
                    "status": if v.equal { "checker-accepted" } else { "unknown" },
                    "atoms": v.atoms,
                    "values": v.lins,
                    "reasons": v.reasons,
                    "linked_region_candidates": crate::isa::rv64::linked_region::report(&cl, &cr),
                    "lemmas": used.iter().map(|(name, count, by)| json!({
                        "name": name, "count": count, "provenance": by,
                    })).collect::<Vec<_>>(),
                })
            );
        } else {
            println!(
                "{} ({} atoms, {} values, {:?})",
                if v.equal {
                    "equal by the Rust checker"
                } else {
                    "not shown equal"
                },
                v.atoms,
                v.lins,
                t.elapsed()
            );
            for (name, count, by) in used {
                println!("  using lemma {name} ×{count} ({by})");
            }
            for reason in &v.reasons {
                println!("  {reason}");
            }
        }
        if v.equal {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        }
    }
}

fn callee_range(s: &str) -> Result<(u64, u64), String> {
    let (a, n) = s.split_once(':').ok_or("expected ADDR:SIZE")?;
    let num = |s: &str| match s.trim().strip_prefix("0x") {
        Some(h) => u64::from_str_radix(h, 16).map_err(|e| e.to_string()),
        None => s
            .trim()
            .parse()
            .map_err(|e: std::num::ParseIntError| e.to_string()),
    };
    Ok((num(a)?, num(n)?))
}

impl InferArgs {
    pub(crate) fn run(self) -> ExitCode {
        let (mut cl, mut cr) = match self.pair.load() {
            Ok(sides) => sides,
            Err(e) => return input_error(e),
        };
        cl.extra = self.left_extra.clone();
        cr.extra = self.right_extra.clone();
        let Ok(runs) = usize::try_from(self.runs) else {
            eprintln!("--runs exceeds the platform limit");
            return ExitCode::from(2);
        };
        let load = |t: &Option<String>| -> Result<Option<_>, String> {
            t.as_deref()
                .map(crate::certificate::typed::FnTypes::load)
                .transpose()
        };
        let (tl, tr) = match (load(&self.left_typed), load(&self.right_typed)) {
            (Ok(a), Ok(b)) => (a, b),
            (Err(e), _) | (_, Err(e)) => return input_error(e),
        };
        let mut ratio_hints = vec![];
        if let (Some(a), Some(b)) = (&tl, &tr) {
            for x in a.trips() {
                for y in b.trips() {
                    if let Some((kl, kr)) = crate::certificate::typed::predicted_ratio(
                        &x,
                        &y,
                        inference::MAX_RATIO_HINT,
                    ) {
                        ratio_hints.push((x.head, y.head, kl, kr));
                    }
                }
            }
        }
        if std::env::var_os("REL_DEBUG").is_some() {
            eprintln!("typed ratio hints {ratio_hints:x?}");
        }
        let (sig_l, sig_r) = (tl.map(|t| t.sig), tr.map(|t| t.sig));
        let o = inference::Opts {
            sig_l,
            sig_r,
            ratio_hints,
            outs: self.pair.outs.0.into_iter().map(usize::from).collect(),
            zone: self.pair.zone.unwrap_or(0),
            zone_auto: self.zone_auto,
            runs,
            seed: self.seed,
            buffer_facts: !self.no_buffer_facts,
        };
        let (cands, note) = inference::infer(&cl, cl.lo, &cr, cr.lo, &o);
        if self.json {
            println!(
                "{}",
                json!({
                    "schema_version": 1,
                    "target": "riscv64",
                    "status": if cands.is_empty() {
                        if note.is_some() { "sampled-divergence" } else { "unknown" }
                    } else { "candidates" },
                    "candidates": cands,
                    "sampled_divergence": note,
                })
            );
        } else {
            if let Some(n) = note {
                eprint!("{n}");
            }
            println!("{}", cands.join("---\n"));
        }
        if cands.is_empty() {
            ExitCode::from(1)
        } else {
            ExitCode::SUCCESS
        }
    }
}

pub(crate) fn validate_prove_inputs(o: &equivalence::Opts, target: Target) -> Result<(), String> {
    if o.approx.is_some() {
        if target != Target::Aarch64 {
            return Err("FP contracts require AArch64".into());
        }
        if !o.pre.is_empty() || o.entry_zone != 0 || o.cert.is_some() || !o.region.is_empty() {
            return Err("FP proofs do not accept --pre, --entry-zone, --cert or --region".into());
        }
    }
    if o.full_observations {
        if target != Target::Aarch64 || !o.proves() {
            return Err("--full-observations requires an AArch64 prove request".into());
        }
        if o.outs.is_some()
            || o.zone.is_some()
            || o.entry_zone != 0
            || !o.pre.is_empty()
            || o.approx.is_some()
            || o.require_typed
            || o.sides
            || o.no_sty
            || !o.region.is_empty()
            || !o.infer.is_empty()
            || o.goal_secs.is_some()
            || o.goal_rounds != 0
            || !matches!(
                o.strategy,
                equivalence::Strategy::Auto | equivalence::Strategy::Path
            )
        {
            return Err("--full-observations requires the exact path checker with a fixed input and output contract".into());
        }
    }
    if o.require_typed
        && o.typed_images.is_none()
        && !matches!(target, Target::Riscv64 | Target::Aarch64)
    {
        return Err("Thumb typed proofs require --annotations".into());
    }
    for p in &o.pre {
        crate::certificate::pre_term(p, target)?;
    }
    if target == Target::Aarch64 {
        let unsupported = [
            (
                o.strategy == equivalence::Strategy::BitVector,
                "--strategy bitvector",
            ),
            (!o.sext.is_empty(), "--sext"),
            (!o.range.is_empty(), "--range"),
            (o.paths, "--paths"),
            (o.no_cap, "--no-cap"),
        ];
        if let Some((_, flag)) = unsupported.into_iter().find(|(specified, _)| *specified) {
            return Err(format!("{flag} is unavailable for AArch64"));
        }
        crate::isa::aarch64::outs(o)?;
    } else if target == Target::Thumb {
        let unsupported = [
            (
                o.strategy == equivalence::Strategy::BitVector,
                "--strategy bitvector",
            ),
            (!o.sext.is_empty(), "--sext"),
            (!o.range.is_empty(), "--range"),
            (o.paths, "--paths"),
            (o.no_cap, "--no-cap"),
            (o.entry_zone != 0, "--entry-zone"),
        ];
        if let Some((_, flag)) = unsupported.into_iter().find(|(specified, _)| *specified) {
            return Err(format!("{flag} is unavailable for Thumb"));
        }
        crate::isa::armv7em::outs(o)?;
    } else {
        for (flag, regs) in [("--outs", o.outs_rv64()), ("--sext", o.sext.as_str())] {
            if !regs.is_empty() {
                for reg in regs.split(',') {
                    equivalence::reg(reg).map_err(|error| format!("{flag}: {error}"))?;
                }
            }
        }
        for region in &o.region {
            equivalence::region(region).map_err(|error| format!("--region: {error}"))?;
        }
    }
    for file in [&o.cert, &o.lemmas].into_iter().flatten() {
        std::fs::read_to_string(file).map_err(|error| format!("{file}: {error}"))?;
    }
    Ok(())
}

pub(crate) fn prove_result(
    report: &Map<String, Value>,
    code: u8,
    require_proof: bool,
    require_kernel: bool,
) -> (&'static str, u8) {
    let field = |key| report.get(key).and_then(Value::as_str);
    match (code, field("verdict"), field("proof")) {
        (3, Some("sides"), _) => ("sides", 0),
        (
            0,
            _,
            Some(
                "partial"
                | "total"
                | "total-left"
                | "approx-partial"
                | "approx-refinement"
                | "approx-total"
                | "approx-perturbation-partial"
                | "approx-perturbation-total",
            ),
        ) => {
            if require_kernel && field("mode") != Some("kernel") {
                ("proof-mode-mismatch", 1)
            } else {
                ("proved", 0)
            }
        }
        (0, Some("accept" | "accept (checker)"), _) => {
            ("checker-accepted", u8::from(require_proof))
        }
        (1, _, _) => ("unknown", 1),
        (2, Some("cert-error"), _) | (BAD_INPUT, _, _) => ("invalid-input", BAD_INPUT),
        (5, _, _) => ("resource-limit", 5),
        (2, Some("lean-error"), _)
            if field("error").is_some_and(|error| {
                error.starts_with("error: timed out after ")
                    || error.starts_with("error: out of memory or stopped (REL_MEM=")
            }) =>
        {
            ("resource-limit", 5)
        }
        _ => ("tool-error", 6),
    }
}

/// A register by ABI name (`a2`) or number (`x12`, `12`).
fn reg_num(r: &str) -> Option<u8> {
    let r = r.trim();
    equivalence::reg(r)
        .ok()
        .or_else(|| r.parse::<u8>().ok().filter(|n| *n < 32))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_checker_acceptance_cannot_satisfy_a_proof_request() {
        let mut report = Map::from_iter([("verdict".into(), json!("accept (checker)"))]);
        assert_eq!(
            prove_result(&report, 0, false, false),
            ("checker-accepted", 0)
        );
        assert_eq!(
            prove_result(&report, 0, true, false),
            ("checker-accepted", 1)
        );
        report.insert("proof".into(), json!("failed"));
        assert_eq!(prove_result(&report, 1, true, false), ("unknown", 1));
        report.insert("proof".into(), json!("partial"));
        assert_eq!(prove_result(&report, 0, true, false), ("proved", 0));
        report.insert("mode".into(), json!("native"));
        assert_eq!(
            prove_result(&report, 0, true, true),
            ("proof-mode-mismatch", 1)
        );
        report.insert("mode".into(), json!("kernel"));
        assert_eq!(prove_result(&report, 0, true, true), ("proved", 0));
        report.insert("verdict".into(), json!("lean-error"));
        report.insert("error".into(), json!("error: timed out after 35 s"));
        assert_eq!(prove_result(&report, 2, true, false), ("resource-limit", 5));
    }
}
