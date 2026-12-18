//! `equiv …` (the `nocompiler equiv` group and the `nocompiler-rel` binary): equivalence or
//! refinement of an original and a candidate, at every scope.
//!
//! ```text
//! equiv check ORIG CAND [options]          the checkers; never a proof
//! equiv prove ORIG CAND [options]          the Lean theorem; exit 0 only when it is established
//! equiv cert infer|explore|replay|explain|convert|refute …
//! equiv dev …                              developer tools (hidden)
//! ```
//!
//! ORIG and CAND are `FILE.s[:FUNCTION]`, a linked `FILE.elf:FUNCTION` or `FILE.elf:START:END`,
//! or a whole `ORIG.elf` with `--function F[,G…]` (the functions of the program the candidate
//! replaces). The route follows from the parsed inputs ([`EquivArgs::route`]): two functions go
//! to the relational checker; a program (`--function`, a whole ELF file, `--scope
//! program|deployment`, or an option only the replacement route has) to the replacement route.
//! An option of the other route is an error, not ignored.

use std::process::ExitCode;

use clap::{Args, Subcommand};
use nocompiler_typed::target::Target;
use serde_json::{Map, Value, json};

use crate::cli::{self, BAD_INPUT};
use crate::equivalence::{self, Opts, Property, Scope, Strategy, VerificationMode, VerifyArgs};

#[derive(Subcommand)]
pub enum EquivCommand {
    /// Run the equivalence checkers; reports `checker-accepted`, never a proof.
    ///
    /// `equiv check ORIG.s[:F] CAND.s[:F]` (or linked `FILE.elf:F`). Program scope has no check
    /// of its own: use `equiv prove` (or `proof export` for the modules).
    #[command(after_help = nocompiler_proof::axioms::KERNEL_ONLY_HELP)]
    Check(Box<EquivArgs>),
    /// Prove equivalence (or refinement) in Lean; exits 0 only when the theorem is established.
    ///
    /// `equiv prove ORIG.s[:F] CAND.s[:F]`: two functions. `equiv prove ORIG.elf CAND.elf`: two
    /// programs. `equiv prove ORIG.elf CAND.s --function F[,G]`: the program with F, G replaced.
    /// The report's `scope` (function, region, program, deployment) and `property` say what
    /// was proved.
    #[command(after_help = nocompiler_proof::axioms::KERNEL_ONLY_HELP)]
    Prove(Box<EquivArgs>),
    /// Inspect or patch relocatable ELF objects and archives.
    Object {
        #[command(subcommand)]
        command: super::object::ObjectCommand,
    },
    /// Certificates: infer, explore, replay, explain, convert, refute.
    Cert {
        #[command(subcommand)]
        command: crate::cli::cert::CertCommand,
    },
    /// Developer tools: segment derivations, linking, signatures, solvers, lemma files, the
    /// dead-map and address-origin tables, the linked-range checker.
    #[command(hide = true)]
    Dev {
        #[command(subcommand)]
        command: DevCommand,
    },
}

#[derive(Subcommand)]
pub enum DevCommand {
    /// Audit ELF layout outside the union of the selected ranges. No semantic claim.
    Layout {
        original: String,
        patched: String,
        #[arg(long)]
        keep: String,
        #[arg(required = true)]
        regions: Vec<String>,
    },
    /// Produce an untrusted RV64 segment derivation for Lean replay.
    Segment(crate::composition::segment::SegmentArgs),
    /// Assemble and link a function and print ELF:ENTRY:SIZE.
    Link {
        source: String,
        dir: String,
        #[arg(value_parser = cli::link_tag)]
        tag: Option<String>,
    },
    /// Print the regions and input ranges of an RV64 signature as JSON.
    Sig { source: String },
    /// Print the active SMT solvers.
    Solvers,
    /// Check lemmas and report their provenance.
    Lemmas(cli::LemmaArgs),
    /// The dead map of a function and its leaf callees for a lockstep (Lean-checked table).
    FnMask(crate::deployment::analysis::fnmask::FnMaskArgs),
    /// Enumerate candidate RV64 code address origins from a static ELF.
    AddrOrigins(crate::deployment::analysis::addr_origins::AddrOriginsArgs),
    /// Run the RV64 straight-line Rust checker on linked ELF ranges
    /// (`--left FILE:ENTRY:SIZE --right FILE:ENTRY:SIZE`).
    CheckRanges(cli::CheckArgs),
}

/// Certificate proposer.
#[derive(Clone, Copy, PartialEq, Eq, clap::ValueEnum)]
pub enum Inference {
    Rust,
    Lean,
}

impl Inference {
    fn as_str(self) -> &'static str {
        match self {
            Self::Rust => "rust",
            Self::Lean => "lean",
        }
    }
}

/// `equiv check|prove`: the inputs, the scope, and both routes' options.
#[derive(Args)]
pub struct EquivArgs {
    /// The original: `FILE.s[:FUNCTION]`, `FILE.elf:FUNCTION`, `FILE.elf:START:END`, or a whole
    /// `FILE.elf` (a program; with `--function`).
    #[arg(value_name = "ORIG")]
    orig: String,
    /// Byte offset of a relocatable object region within the named function.
    #[arg(long, visible_alias = "offset")]
    #[arg(help_heading = "Object patch window")]
    object_offset: Option<usize>,
    /// Size of a relocatable object region. Defaults to the rest of the function.
    #[arg(long, visible_alias = "size")]
    #[arg(help_heading = "Object patch window")]
    object_size: Option<usize>,
    /// The candidate: `FILE.s[:FUNCTION]` (one per function, comma-separated), or a linked
    /// ELF file.
    #[arg(value_name = "CAND")]
    cand: String,
    /// The functions of ORIG.elf the candidate replaces (`F[,G…]`, one candidate per function;
    /// `F=G` or `F=0xSTART:0xEND` names the candidate ELF's code).
    #[arg(long, value_name = "F[,G…]")]
    function: Option<String>,
    /// What the theorem must cover at least: `function`, `region` (the replacement theorem: the
    /// function replaced, the rest unchanged), `program`, or `deployment` (from launch or reset
    /// to exit). Default: what the inputs give.
    #[arg(long, value_enum)]
    scope: Option<Scope>,
    /// The relation required: `equivalence` (the default where it is defined) or `refinement`
    /// (deployment results are refinement).
    #[arg(long, value_enum)]
    property: Option<Property>,
    /// Write proof artifacts under DIR.
    #[arg(long, value_name = "DIR")]
    keep: Option<String>,
    /// Append the report (with `run`: the stages' wall times, the exit reason) to FILE as one
    /// JSON line.
    #[arg(long, value_name = "FILE.jsonl")]
    log: Option<String>,
    /// Certificate proposer (default: Rust, with Lean as the fallback when no Rust certificate
    /// checks; `rust`: no fallback; `lean`: the Lean proposer only).
    #[arg(long, value_enum)]
    infer: Option<Inference>,
    /// Read the certificate from FILE instead of inferring one.
    #[arg(long, value_name = "FILE")]
    cert: Option<String>,
    /// Memory limit per Lean job (REL_MEM, default 4G).
    #[arg(long, value_parser = cli::memory_limit)]
    mem: Option<String>,
    /// The time budget in seconds (REL_TIMEOUT, default 3600). The stages get fixed shares of
    /// it: the safety attempt 1/20, certificate checking and lemma search 1/12 each, the
    /// bit-vector route 1/3.
    #[arg(long, value_parser = clap::value_parser!(u64).range(1..=i64::MAX as u64))]
    timeout: Option<u64>,
    #[command(flatten)]
    functions: FunctionOptions,
    #[command(flatten, next_help_heading = "Replacement and deployment")]
    replacement: equivalence::ReplacementOptions,
    #[command(flatten, next_help_heading = "Typed inputs and diagnostics")]
    dev: DevOptions,
}

/// The options of two functions (the relational checker).
#[derive(Args)]
pub struct FunctionOptions {
    /// Output registers (a0 on RV64, x0 on AArch64, r0 on Thumb by default).
    /// With --in-place, accepted for explicit Thumb ranges. For several ranges, supply
    /// RANGE="REG REG", optionally repeated in the same argument with commas between ranges.
    #[arg(long)]
    #[arg(help_heading = "Custom observations and assumptions")]
    outs: Option<String>,
    /// Unobserved stack bytes below the entry stack pointer.
    #[arg(long)]
    #[arg(help_heading = "Custom observations and assumptions")]
    zone: Option<u64>,
    /// Bytes below the entry stack pointer where the right function's entry memory may differ
    /// (RV64 general checker; `total_equiv_left_zone` in kernel mode).
    #[arg(long)]
    #[arg(help_heading = "Custom observations and assumptions")]
    entry_zone: Option<u64>,
    /// Additional entry fact in the selected proof route's term syntax (repeatable).
    #[arg(long)]
    #[arg(help_heading = "Custom observations and assumptions")]
    pre: Vec<String>,
    /// RV64 entry registers that hold sign-extended 32-bit values.
    #[arg(long)]
    #[arg(help_heading = "Custom observations and assumptions")]
    sext: Option<String>,
    /// RV64 signed entry range REG:LO:HI (repeatable).
    #[arg(long)]
    #[arg(help_heading = "Custom observations and assumptions")]
    range: Vec<String>,
    /// DAG memory range REG:OFF:LEN (AArch64 also allows :ro).
    #[arg(long)]
    #[arg(help_heading = "Custom observations and assumptions")]
    region: Vec<String>,
    /// RV64 normalization rules and their proof provenance; its `(goal …)` items are goals of
    /// the path checker proved by hand (docs/implementation/relational-checker.md).
    #[arg(long)]
    #[arg(help_heading = "Proof search")]
    lemmas: Option<String>,
    /// Report each path-checker goal still undecided after N seconds as a goal to prove by hand
    /// (0: off; default 60).
    #[arg(long)]
    #[arg(help_heading = "Proof search")]
    goal_secs: Option<u64>,
    /// After a rejection with an open goal, assume it and check again, up to N times (default 0).
    #[arg(long)]
    #[arg(help_heading = "Proof search")]
    goal_rounds: Option<u32>,
    /// Which checker runs (default auto). With several functions in place (`ORIG PATCHED
    /// --function F,G --in-place`), `F=STRATEGY[,G=…]` per function; `--cert` and `--lemmas`
    /// take `F=FILE[,G=…]` there too.
    #[arg(long, value_name = "STRATEGY", value_parser = crate::deployment::inplace_multi::strategy_arg)]
    #[arg(help_heading = "Proof search")]
    strategy: Option<String>,
    /// Omit the typed checker's unary facts at cuts (RV64 STy, AArch64 point types).
    #[arg(long)]
    #[arg(help_heading = "Proof search")]
    no_sty: bool,
    /// Omit RV64 capability separation facts.
    #[arg(long)]
    #[arg(help_heading = "Proof search")]
    no_cap: bool,
    /// Select the architecture of the assembly pair.
    #[arg(long, value_parser = proof_target)]
    #[arg(help_heading = "Function verification")]
    target: Option<Target>,
    /// AArch64 exact proof of all GPRs, NZCV, all SIMD bits and all memory bytes at exit,
    /// with the common entry conditions and no certificate input restrictions.
    #[arg(long)]
    full_observations: bool,
    /// AArch64: error-bounded equivalence; the declared floating-point outputs (--fp-out) may
    /// differ by at most EPS (N, N/M, 1e-9, 2^-30), everything else stays exact.
    #[arg(long, value_name = "EPS")]
    #[arg(help_heading = "Exploratory floating-point specifications")]
    approx: Option<String>,
    /// Fixed FP specification bound to the original ELF digest and function (JSON).
    #[arg(long, value_name = "FILE")]
    #[arg(help_heading = "Approved specifications")]
    contract: Option<String>,
    /// With --approx: a floating-point output, its address over the entry registers or a register
    /// `dJ` (`sJ` with --fp32) or a lane `vJ.I`, e.g. d0 for a returned double (repeatable);
    /// `OUT@ABS` or `OUT@ABS,REL` gives it its own tolerance `|L - R| <= ABS + REL·|L|`.
    #[arg(long, value_name = "ADDR|dJ[@ABS[,REL]]")]
    #[arg(help_heading = "Exploratory floating-point specifications")]
    fp_out: Vec<String>,
    /// With --approx: a relative part of the default tolerance, `|L - R| <= EPS + REL·|L|`
    /// (outputs after a loop and output arrays use EPS alone).
    #[arg(long, value_name = "REL")]
    #[arg(help_heading = "Exploratory floating-point specifications")]
    approx_rel: Option<String>,
    /// With --approx: an input and the bound of its magnitude, `dJ:B` or `[ADDR]:B` (repeatable).
    #[arg(long, value_name = "TERM:BOUND")]
    #[arg(help_heading = "Exploratory floating-point specifications")]
    fp_in: Vec<String>,
    /// With --approx: two inputs the sides read differently and the bound of their difference,
    /// `A:B:DELTA` (`|A - B| <= DELTA`; repeatable): a Lipschitz-style contract of one function
    /// against a perturbed argument, straight-line code only.
    #[arg(long, value_name = "A:B:DELTA")]
    #[arg(help_heading = "Exploratory floating-point specifications")]
    fp_near: Vec<String>,
    /// With --approx: binary32 values instead of binary64.
    #[arg(long)]
    #[arg(help_heading = "Exploratory floating-point specifications")]
    fp32: bool,
    /// With --approx: a loop; its trip-count register and the bound assumed on it, `xR:N`, or
    /// `N` with the register found from the loop's `subs` (the error bound grows with N).
    #[arg(long, value_name = "xR:N")]
    #[arg(help_heading = "Exploratory floating-point specifications")]
    fp_trip: Option<String>,
    /// With --fp-trip: an array the loop reads, its base register and the bound of each of its
    /// trip-count elements, `xR:B` (repeatable).
    #[arg(long, value_name = "xR:BOUND")]
    #[arg(help_heading = "Exploratory floating-point specifications")]
    fp_array: Vec<String>,
    /// With --fp-trip: the vector register holding the accumulator (default 0, `d0`/`s0`).
    #[arg(long, value_name = "J")]
    #[arg(help_heading = "Proof search")]
    fp_acc: Option<u32>,
    /// With --fp-trip: the accumulator's 64-bit lanes on each side, `L:R` (`1:2`: the right
    /// side sums two elements per iteration in a `.2d` register, the left side's loop runs twice
    /// per iteration). A hint: it assumes nothing, the trip count's multiple is
    /// --fp-trip-multiple's.
    #[arg(long, value_name = "L:R")]
    #[arg(help_heading = "Proof search")]
    fp_lanes: Option<String>,
    /// With --fp-trip: the right loop unrolled K times (K of its lanes' elements one after the
    /// other per iteration, the left loop run K times per iteration). A hint, like --fp-lanes.
    #[arg(long, value_name = "K")]
    #[arg(help_heading = "Proof search")]
    fp_unroll: Option<u32>,
    /// With --fp-trip: a map loop's output array, its base register `xR`: each of its trip-count
    /// elements within EPS of the other side's (each array the loop reads is assumed to be this
    /// one or disjoint from it).
    #[arg(long, value_name = "xR")]
    #[arg(help_heading = "Exploratory floating-point specifications")]
    fp_aout: Option<String>,
    /// With --fp-trip and no --fp-array: the bound of every element of the arrays the loop
    /// reads, which are then found from its floating-point loads (reported as `inferred`).
    #[arg(long, value_name = "B")]
    #[arg(help_heading = "Exploratory floating-point specifications")]
    fp_elem: Option<String>,
    /// With --fp-trip: the trip count is assumed a multiple of K (a power of two; part of the
    /// specification, listed in the report's `assumptions`). A loop whose accumulators take
    /// several elements per iteration (`--fp-lanes 1:2`) is rejected without it.
    #[arg(long, value_name = "K")]
    #[arg(help_heading = "Exploratory floating-point specifications")]
    fp_trip_multiple: Option<u64>,
    /// With --approx: also report the least bound the check accepts (`bound`, to within
    /// 2^-12; a search of many checks, a report and not a proof).
    #[arg(long)]
    #[arg(help_heading = "Proof search")]
    approx_bound: bool,
}

/// Developer overrides (hidden): the per-stage budgets, the path checker's mode, and the
/// switches the replacement route passes to the checker it runs.
#[derive(Args)]
pub struct DevOptions {
    /// Override the safety attempt's share of --timeout (REL_SAFE_SECS).
    #[arg(long, hide = true)]
    safe_secs: Option<u64>,
    /// Override certificate checking's share (REL_SAT_SECS).
    #[arg(long, hide = true)]
    sat_secs: Option<u64>,
    /// Override the bit-vector route's share (REL_BV_SECS).
    #[arg(long, hide = true)]
    bv_secs: Option<u64>,
    /// Override lemma search's share (REL_LEMMA_SECS).
    #[arg(long, hide = true)]
    lemma_secs: Option<u64>,
    /// The path checker over individual paths rather than blocks.
    #[arg(long, hide = true)]
    paths: bool,
    /// Kernel-mode artifacts (as `--kernel-only` selects), for a checker run from the
    /// replacement route.
    #[arg(long, hide = true)]
    kernel: bool,
    /// Require typed exports.
    #[arg(long)]
    require_typed: bool,
    /// Typed annotation sources for named binary functions.
    #[arg(long, value_name = "LEFT.s,RIGHT.s")]
    annotations: Option<String>,
    /// Report the linked images and label mappings instead of checking.
    #[arg(long, hide = true)]
    sides: bool,
}

pub(crate) fn proof_target(value: &str) -> Result<Target, &'static str> {
    match value {
        "riscv64-unknown-elf" => Ok(Target::Riscv64),
        "aarch64-unknown-elf" => Ok(Target::Aarch64),
        "thumbv7em-none-eabi" | "thumbv7m-none-eabi" => Ok(Target::Thumb),
        _ => Target::parse(value).ok_or("expected riscv64, aarch64, or thumb"),
    }
}

/// The route of a command line.
#[derive(Debug, PartialEq, Eq)]
enum Route {
    /// Two functions: the relational checker.
    Functions,
    Object,
    /// A program with functions replaced, two programs, or deployment: the replacement route,
    /// with the inputs `ORIG.elf:F,G CAND`.
    Replacement {
        left: String,
        right: String,
    },
}

/// A whole ELF file given as an input (no `:FUNCTION` or `:START:END` after it).
fn whole_elf(arg: &str) -> bool {
    !arg.contains(':') && equivalence::elf_machine(arg).is_some()
}

impl FunctionOptions {
    /// Options given for the relational checker.
    fn given(&self) -> impl Iterator<Item = &'static str> {
        [
            ("--outs", self.outs.is_some()),
            ("--zone", self.zone.is_some()),
            ("--entry-zone", self.entry_zone.is_some()),
            ("--pre", !self.pre.is_empty()),
            ("--sext", self.sext.is_some()),
            ("--range", !self.range.is_empty()),
            ("--region", !self.region.is_empty()),
            ("--lemmas", self.lemmas.is_some()),
            ("--goal-secs", self.goal_secs.is_some()),
            ("--goal-rounds", self.goal_rounds.is_some()),
            ("--strategy", self.strategy.is_some()),
            ("--no-sty", self.no_sty),
            ("--no-cap", self.no_cap),
            ("--target", self.target.is_some()),
            ("--approx", self.approx.is_some()),
            ("--contract", self.contract.is_some()),
            ("--full-observations", self.full_observations),
        ]
        .into_iter()
        .filter_map(|(n, on)| on.then_some(n))
        .chain(self.fp_given())
    }

    fn fp_given(&self) -> impl Iterator<Item = &'static str> {
        [
            ("--fp-out", !self.fp_out.is_empty()),
            ("--fp-in", !self.fp_in.is_empty()),
            ("--fp-near", !self.fp_near.is_empty()),
            ("--fp32", self.fp32),
            ("--fp-trip", self.fp_trip.is_some()),
            ("--fp-array", !self.fp_array.is_empty()),
            ("--fp-acc", self.fp_acc.is_some()),
            ("--fp-lanes", self.fp_lanes.is_some()),
            ("--fp-unroll", self.fp_unroll.is_some()),
            ("--fp-aout", self.fp_aout.is_some()),
            ("--fp-elem", self.fp_elem.is_some()),
            ("--fp-trip-multiple", self.fp_trip_multiple.is_some()),
            ("--approx-bound", self.approx_bound),
            ("--approx-rel", self.approx_rel.is_some()),
        ]
        .into_iter()
        .filter_map(|(flag, given)| given.then_some(flag))
    }
}

impl DevOptions {
    fn first_function_only(&self) -> Option<&'static str> {
        [
            ("--paths", self.paths),
            ("--kernel", self.kernel),
            ("--require-typed", self.require_typed),
            ("--sides", self.sides),
        ]
        .into_iter()
        .find_map(|(n, on)| on.then_some(n))
    }
}

impl EquivArgs {
    /// The route the inputs and options select (`Err`: a usage error).
    fn route(&self) -> Result<Route, String> {
        if self.dev.annotations.is_some() {
            return Ok(Route::Functions);
        }
        if super::object::selector(&self.orig).is_some() {
            let unsupported = self
                .functions
                .given()
                .find(|flag| *flag != "--lemmas")
                .or_else(|| self.dev.first_function_only())
                .or_else(|| {
                    self.replacement
                        .given()
                        .find(|flag| !matches!(*flag, "--in-place" | "--patched" | "--lean-dir"))
                })
                .or_else(|| {
                    [
                        ("--scope", self.scope.is_some_and(|s| s != Scope::Function)),
                        (
                            "--property",
                            self.property.is_some()
                                && !(self.property == Some(Property::Refinement)
                                    && self.scope == Some(Scope::Function)),
                        ),
                        ("--function", self.function.is_some()),
                        ("--infer", self.infer.is_some()),
                        ("--log", self.log.is_some()),
                        ("--safe-secs", self.dev.safe_secs.is_some()),
                        ("--sat-secs", self.dev.sat_secs.is_some()),
                        ("--bv-secs", self.dev.bv_secs.is_some()),
                        ("--lemma-secs", self.dev.lemma_secs.is_some()),
                    ]
                    .into_iter()
                    .find_map(|(flag, given)| given.then_some(flag))
                });
            if let Some(flag) = unsupported {
                return Err(format!(
                    "{flag} is unsupported for relocatable object proofs"
                ));
            }
            return Ok(Route::Object);
        }
        if self.object_offset.is_some() || self.object_size.is_some() {
            return Err(
                "--object-offset and --object-size require a relocatable object or archive".into(),
            );
        }
        // A function claim about a patch requires replay from the enclosing
        // symbol, including its continuation. Do not silently downgrade it.
        if self.contextual() {
            if self.function.is_some()
                || crate::deployment::image::contains_range(&self.orig)
                    != crate::deployment::image::contains_range(&self.cand)
                || self
                    .replacement
                    .given()
                    .any(|arg| !matches!(arg, "--in-place" | "--lean-dir"))
            {
                return Err(
                    "--scope function on ranges needs two matching linked AArch64 ELF windows"
                        .into(),
                );
            }
            return Ok(Route::Functions);
        }
        let program = self.function.is_some()
            || self.scope.is_some_and(|s| s > Scope::Function)
            || whole_elf(&self.orig)
            || whole_elf(&self.cand)
            || self.replacement.given().any(|flag| flag != "--lean-dir");
        if !program {
            return Ok(Route::Functions);
        }
        // two linked ELF files (`ORIG.elf:F PATCHED.elf:F`): the level-1 proof of the two functions
        // takes `--lemmas` and `--strategy` as for two functions
        // (also a candidate placed in a shared library, `--patched`)
        let elf_pair = crate::deployment::image::is_elf_pair(&self.orig, &self.cand)
            || self.replacement.patched.is_some();
        let (left, right) = fold_functions(&self.orig, &self.cand, self.function.as_deref())?;
        let range_outs = self.replacement.in_place
            && self.functions.outs.is_some()
            && crate::deployment::image::are_thumb_ranges(&left)
            && crate::deployment::image::are_thumb_ranges(&right);
        let only = self
            .functions
            .given()
            .find(|f| {
                !(range_outs && *f == "--outs"
                    || elf_pair
                        && matches!(
                            *f,
                            "--lemmas" | "--strategy" | "--goal-secs" | "--goal-rounds"
                        ))
            })
            .or_else(|| self.dev.first_function_only());
        if let Some(flag) = only {
            return Err(format!(
                "{flag} applies to two functions, not to a program (ORIG.elf CAND --function F)"
            ));
        }
        Ok(Route::Replacement { left, right })
    }

    pub fn run(self, mode: VerificationMode) -> ExitCode {
        if std::env::var_os("NOCOMPILER_CONTRACT_SHA256").is_some()
            && self.functions.contract.is_none()
        {
            return usage("NOCOMPILER_CONTRACT_SHA256 requires --contract");
        }
        let mut typed_images = None;
        if let Some(pair) = self.dev.annotations.as_deref() {
            if mode != VerificationMode::Prove
                || self.function.is_some()
                || self.scope.is_some_and(|scope| scope != Scope::Function)
                || self.object_size.is_some()
                || self.object_offset.is_some()
                || self.replacement.given().any(|flag| flag != "--lean-dir")
                || self.functions.contract.is_some()
                || self.functions.full_observations
                || self.dev.sides
            {
                return usage("typed source binding only supports a function comparison");
            }
            let Some((left, right)) = pair.split_once(',') else {
                return usage("expected --annotations LEFT.s,RIGHT.s");
            };
            let source = crate::deployment::typed_image::source;
            match (source(&self.orig, left), source(&self.cand, right)) {
                (Ok(l), Ok(r)) => {
                    typed_images = Some([l, r]);
                }
                (Err(e), _) | (_, Err(e)) => return usage(e),
            }
        }
        let route = match self.route() {
            Ok(r) => r,
            Err(e) => return usage(e),
        };
        let _ = crate::equivalence::observe::START.set(std::time::Instant::now());
        self.settings();
        if let Some(f) = &self.log {
            let _ = crate::equivalence::observe::LOG.set(f.clone());
        }
        match route {
            Route::Functions => self.run_functions(mode, typed_images),
            Route::Object => {
                if mode != VerificationMode::Prove {
                    return usage(
                        "use equiv prove for an object proof, or equiv object inspect/patch",
                    );
                }
                let compare_functions = !self.replacement.in_place
                    && self.replacement.patched.is_none()
                    && self.object_offset.is_none()
                    && self.object_size.is_none();
                super::object::ObjectProof {
                    compare_functions,
                    function_scope: self.scope == Some(Scope::Function) || compare_functions,
                    refinement: self.property == Some(Property::Refinement),
                    original: self.orig,
                    candidate: self.cand,
                    offset: self.object_offset.unwrap_or(0),
                    size: self.object_size,
                    patched: self.replacement.patched.map(Into::into),
                    keep: self.keep.map(Into::into),
                    lean_dir: self.replacement.lean_dir.map(Into::into),
                    cert: self.cert.map(Into::into),
                    lemmas: self.functions.lemmas.map(Into::into),
                }
                .run()
            }
            Route::Replacement { left, right } => {
                if mode == VerificationMode::Check {
                    return usage(
                        "a program has no check of its own: use `equiv prove` (or `proof export \
                         --modules` for the modules without building them)",
                    );
                }
                VerifyArgs {
                    left,
                    right,
                    keep: self.keep,
                    mode,
                    scope: self.scope,
                    property: self.property,
                    infer: self.infer.map(Inference::as_str).map(Into::into),
                    cert: self.cert,
                    lemmas: self.functions.lemmas,
                    strategy: self.functions.strategy,
                    goal_secs: self.functions.goal_secs,
                    goal_rounds: self.functions.goal_rounds.unwrap_or(0),
                    opts: self.replacement,
                }
                .run_with_outs(self.functions.outs)
            }
        }
    }

    /// `--mem`, `--timeout` and the stages' shares, for every Lean job of the run.
    fn settings(&self) {
        if let Some(dir) = &self.replacement.lean_dir {
            equivalence::set_setting("REL_LEAN_DIR", dir.clone());
        }
        if let Some(mem) = self
            .mem
            .clone()
            .or_else(|| std::env::var("REL_MEM").is_err().then(|| "4G".into()))
        {
            equivalence::set_setting("REL_MEM", mem);
        }
        let budgets = self.timeout.map(stage_budgets);
        let d = &self.dev;
        for (key, total, share, dev) in [
            ("REL_TIMEOUT", self.timeout, None, None),
            ("REL_SAFE_SECS", None, budgets.map(|b| b.safe), d.safe_secs),
            ("REL_SAT_SECS", None, budgets.map(|b| b.sat), d.sat_secs),
            ("REL_BV_SECS", None, budgets.map(|b| b.bv), d.bv_secs),
            (
                "REL_LEMMA_SECS",
                None,
                budgets.map(|b| b.lemma),
                d.lemma_secs,
            ),
        ] {
            if let Some(v) = dev.or(share).or(total) {
                equivalence::set_setting(key, v.to_string());
            }
        }
    }

    // An explicit exact AArch64 ELF function claim uses the same observation
    // policy for a name and a window. Only the writable interval differs.
    fn contextual(&self) -> bool {
        use std::io::Read;
        if self.dev.annotations.is_some() || self.scope != Some(Scope::Function) {
            return false;
        }
        if self.has_range() {
            return true;
        }
        if self.functions.approx.is_some()
            || self.functions.contract.is_some()
            || self.function.is_some()
        {
            return false;
        }
        [&self.orig, &self.cand].iter().all(|side| {
            let Some((path, name)) = side.split_once(':') else {
                return false;
            };
            let mut head = [0; 20];
            !name.is_empty()
                && std::fs::File::open(path)
                    .and_then(|mut f| f.read_exact(&mut head))
                    .is_ok()
                && Target::of_elf(&head) == Some(Target::Aarch64)
        })
    }

    fn has_range(&self) -> bool {
        crate::deployment::image::contains_range(&self.orig)
            || crate::deployment::image::contains_range(&self.cand)
    }

    fn run_functions(self, mode: VerificationMode, typed_images: Option<[String; 2]>) -> ExitCode {
        if mode == VerificationMode::Export {
            return usage("two functions have no modules to export: use `equiv prove`");
        }
        if self.dev.sides && mode == VerificationMode::Prove {
            return usage("--sides applies to `equiv check`");
        }
        let range = self.has_range();
        let contextual_region = self.contextual();
        let require_refinement = self.property == Some(Property::Refinement);
        let fp_refinement = require_refinement
            && self.functions.contract.is_some()
            && self.scope.is_none_or(|s| s == Scope::Function)
            && !range;
        if require_refinement
            && (!contextual_region && !fp_refinement && typed_images.is_none()
                || mode != VerificationMode::Prove
                || (!fp_refinement && self.functions.approx.is_some()))
        {
            return usage(
                "--property refinement on two functions requires equiv prove --scope function on linked AArch64 functions with a fixed exact or ELF FP contract, or an exact comparison with --annotations",
            );
        }
        let f = self.functions;
        // the floating-point options only mean something under --approx: never ignore them
        if f.approx.is_none() && f.contract.is_none() {
            let given = f.fp_given().collect::<Vec<_>>();
            if !given.is_empty() {
                return usage(format!("{} need --approx EPS", given.join(", ")));
            }
        }
        let d = self.dev;
        let o = Opts {
            left: self.orig,
            right: self.cand,
            outs: f.outs,
            zone: f.zone,
            entry_zone: f.entry_zone.unwrap_or(0),
            pre: f.pre,
            sext: f.sext.unwrap_or_default(),
            range: f.range,
            region: f.region,
            keep: self.keep,
            lemmas: f.lemmas,
            goal_secs: f.goal_secs,
            goal_rounds: f.goal_rounds.unwrap_or(0),
            kernel: d.kernel || nocompiler_proof::axioms::kernel_only(),
            require_typed: d.require_typed || typed_images.is_some(),
            artifact_checks: String::new(),
            typed_images,
            strategy: match crate::deployment::inplace_multi::plain_strategy(f.strategy.as_deref())
            {
                Ok(s) => s.unwrap_or(Strategy::Auto),
                Err(e) => return usage(e),
            },
            cert: self.cert,
            mode,
            infer: self.infer.map_or("", Inference::as_str).into(),
            paths: d.paths,
            no_sty: f.no_sty,
            no_cap: f.no_cap,
            sides: d.sides,
            target: f.target.map(|t| t.as_str().to_owned()),
            replacement: false,
            full_observations: f.full_observations || contextual_region,
            contextual_region,
            require_refinement,
            bind_window: self.replacement.in_place || range,
            approx: f
                .approx
                .or_else(|| f.contract.as_ref().map(|_| String::new()))
                .map(|eps| crate::isa::aarch64::approx::ApproxArgs {
                    contract_file: f.contract,
                    witness: None,
                    stack_disjoint: Vec::new(),
                    exact_outputs: None,
                    eps,
                    outs: f.fp_out,
                    ins: f.fp_in,
                    near: f.fp_near,
                    fp32: f.fp32,
                    trip: f.fp_trip,
                    arrays: f.fp_array,
                    acc: f.fp_acc,
                    lanes: f.fp_lanes,
                    aout: f.fp_aout,
                    elem: f.fp_elem,
                    trip_mul: f.fp_trip_multiple,
                    bound: f.approx_bound,
                    rel: f.approx_rel,
                    unroll: f.fp_unroll,
                    require_same_inputs: self.property.is_some(),
                    ctr_r: None,
                    two_entry: false,
                    ctr_l: None,
                }),
        };
        let (mut report, code) = prove_functions(&o, f.target);
        let (status, code) = cli::prove_result(&report, code, o.proves(), o.kernel);
        if status == "proof-mode-mismatch" {
            report.insert("requested_mode".into(), json!("kernel"));
        }
        report.insert("schema_version".into(), json!(1));
        let mut scope = Scope::Function;
        let mut status = status;
        let mut code = code;
        report.insert("optimization_verified".into(), json!(false));
        if fp_refinement {
            report.insert("property".into(), json!(Property::Refinement.as_str()));
            if code == 0
                && (report.get("theorem").and_then(Value::as_str)
                    != Some("RelCheck.bound_fp_refinement")
                    || report.get("original_run_implies_candidate_run") != Some(&Value::Bool(true)))
            {
                return usage("missing ELF FP refinement proof");
            }
        }
        if range || contextual_region {
            let theorem = if require_refinement {
                "RelCheck.contextual_refinement"
            } else {
                "RelCheck.contextual_equiv"
            };
            let contextual = contextual_region
                && status == "proved"
                && report.get("theorem").and_then(Value::as_str) == Some(theorem);
            let total = contextual && require_refinement;
            if require_refinement {
                report.insert("property".into(), json!(Property::Refinement.as_str()));
            }
            report.insert("original_run_implies_candidate_run".into(), json!(total));
            report.insert("entry_and_live_out_verified".into(), json!(contextual));
            report.insert("total_function_equivalence".into(), json!(total));
            report.insert("redistribution_verified".into(), json!(false));
            if !contextual {
                scope = Scope::Region;
            }
            if contextual_region && !contextual && code == 0 && o.proves() {
                // Never let another successful route satisfy a function claim.
                report.insert("verdict".into(), json!("not-proved"));
                report.insert("error".into(), json!("missing contextual function proof"));
                status = "not-proved";
                code = 1;
            } else if status == "proved" {
                status = if contextual && report.get("code_changed") == Some(&Value::Bool(false)) {
                    "unchanged"
                } else if contextual {
                    "function-proved"
                } else {
                    "region-proved"
                };
            }
        }
        if o.typed_images.is_some() && status == "proved" {
            status = "typed-code-proved";
            if require_refinement {
                report.insert("property".into(), json!(Property::Refinement.as_str()));
            }
        }
        report.insert("status".into(), json!(status));
        report.insert("scope".into(), json!(scope.as_str()));
        report
            .entry("property")
            .or_insert_with(|| json!(Property::Equivalence.as_str()));
        crate::equivalence::observe::finish(&mut report, code);
        println!("{}", Value::Object(report));
        ExitCode::from(code)
    }
}

/// The stages' shares of the time budget (the defaults are the shares of 3600 s).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Budgets {
    safe: u64,
    sat: u64,
    bv: u64,
    lemma: u64,
}

fn stage_budgets(total: u64) -> Budgets {
    Budgets {
        safe: (total / 20).max(1),
        sat: (total / 12).max(1),
        bv: (total / 3).max(1),
        lemma: (total / 12).max(1),
    }
}

/// `ORIG.elf CAND --function F[,G…]` as the replacement route's inputs `ORIG.elf:F,G CAND`: an
/// item `F=G` names the original's function and the candidate's (a symbol or
/// `0xSTART:0xEND`), which a whole candidate ELF takes as `CAND.elf:G`.
pub fn fold_functions(
    orig: &str,
    cand: &str,
    function: Option<&str>,
) -> Result<(String, String), String> {
    let Some(v) = function else {
        return Ok((orig.to_owned(), cand.to_owned()));
    };
    if !whole_elf(orig) {
        return Err(format!(
            "--function takes a whole ORIG.elf; {orig} already names its code"
        ));
    }
    let items: Vec<(&str, &str)> = v
        .split(',')
        .map(|f| f.split_once('=').unwrap_or((f, f)))
        .collect();
    let lefts: Vec<&str> = items.iter().map(|p| p.0).collect();
    let rights: Vec<&str> = items.iter().map(|p| p.1).collect();
    let right = if whole_elf(cand) {
        format!("{cand}:{}", rights.join(","))
    } else {
        cand.to_owned()
    };
    Ok((format!("{orig}:{}", lefts.join(",")), right))
}

fn usage(message: impl std::fmt::Display) -> ExitCode {
    eprintln!("error: {message}");
    ExitCode::from(2)
}

/// Two functions: the target (from the ELF files, else `--target` or the sources), the inputs'
/// checks, and the relational checker's report.
fn prove_functions(o: &Opts, target: Option<Target>) -> (Map<String, Value>, u8) {
    let requested_target = target.or_else(|| proof_target(&std::env::var("REL_TARGET").ok()?).ok());
    if let Some(target) = requested_target {
        equivalence::set_setting("REL_TARGET", target.as_str().into());
    }
    let preflight = [(&o.left, "left"), (&o.right, "right")].map(|(spec, side)| {
        use crate::deployment::relocatable;
        if o.typed_images.is_some()
            && let Some(obj) = relocatable::selector(spec)
        {
            let data = relocatable::read(obj.file)?;
            let isa = relocatable::locate(&data, &obj)?.object.isa;
            let detected = match isa {
                nocompiler_format::relocatable::Isa::AArch64 => Target::Aarch64,
                nocompiler_format::relocatable::Isa::Rv64 => Target::Riscv64,
                nocompiler_format::relocatable::Isa::Thumb => Target::Thumb,
            };
            if requested_target.is_some_and(|t| t != detected) {
                return Err("typed object target mismatch".into());
            }
            return Ok(detected);
        }
        if let Some(elf_path) = crate::deployment::image::elf_path(spec) {
            return std::fs::read(elf_path)
                .map_err(|e| format!("{side}: {elf_path}: {e}"))
                .and_then(|bytes| {
                    let detected = Target::of_elf(&bytes)
                        .ok_or_else(|| format!("{side}: {elf_path}: unsupported ELF machine"))?;
                    if let Some(req) = requested_target
                        && req != detected
                    {
                        return Err(format!(
                            "{side}: --target {}, but {elf_path} is {}",
                            req.as_str(),
                            detected.as_str()
                        ));
                    }
                    Ok(detected)
                });
        }
        let path = match spec.rsplit_once(':') {
            Some((path, name)) if !name.is_empty() && !name.contains('/') => path,
            _ => spec,
        };
        std::fs::read_to_string(path)
            .map(|text| {
                requested_target
                    .or_else(|| Target::detect(&text))
                    .unwrap_or(Target::Riscv64)
            })
            .map_err(|e| format!("{side}: {path}: {e}"))
    });
    let error = |e: String| Map::from_iter([("error".into(), json!(e))]);
    match preflight {
        [Err(e), _] | [_, Err(e)] => (error(e), BAD_INPUT),
        [Ok(left), Ok(right)] if left != right => (
            error(
                "the two sources select different targets; use --target for an ambiguous source"
                    .into(),
            ),
            BAD_INPUT,
        ),
        [Ok(target), Ok(_)] => {
            let (mut report, code) = match cli::validate_prove_inputs(o, target) {
                Ok(()) => equivalence::prove(o).unwrap_or_else(|e| (error(e), 6)),
                Err(e) => (error(e), BAD_INPUT),
            };
            report
                .entry("target")
                .or_insert_with(|| json!(target.as_str()));
            (report, code)
        }
    }
}

impl EquivCommand {
    pub fn run(self) -> ExitCode {
        match self {
            Self::Check(args) => args.run(VerificationMode::Check),
            Self::Prove(args) => args.run(VerificationMode::Prove),
            Self::Cert { command } => command.run(),
            Self::Object { command } => command.run(),
            Self::Dev { command } => command.run(),
        }
    }
}

impl DevCommand {
    pub fn run(self) -> ExitCode {
        match self {
            Self::Layout {
                original,
                patched,
                keep,
                regions,
            } => {
                let (report, code) =
                    crate::deployment::inplace_multi::layout(&original, &patched, regions, &keep);
                println!("{}", Value::Object(report));
                ExitCode::from(code)
            }
            Self::Segment(args) => args.run(),
            Self::Link { source, dir, tag } => {
                let mut args = vec![source, dir];
                args.extend(tag);
                equivalence::link_main(&args)
            }
            Self::Sig { source } => cli::sig(&source),
            Self::Solvers => {
                println!("{}", crate::smt::describe());
                ExitCode::SUCCESS
            }
            Self::Lemmas(args) => cli::lemmas_cmd(args),
            Self::FnMask(args) => args.run(),
            Self::AddrOrigins(args) => args.run(),
            Self::CheckRanges(args) => args.run(),
        }
    }
}

/// `nocompiler-rel ARGS…`: the `equiv` tree as its own binary.
pub fn run(args: Vec<String>) -> ExitCode {
    use clap::Parser;
    #[derive(Parser)]
    #[command(name = "nocompiler-rel")]
    struct Cli {
        #[command(subcommand)]
        command: EquivCommand,
    }
    // `--kernel-only`: kernel-only proof mode (docs/trust.md "Proof modes"), for any subcommand
    let args = nocompiler_proof::axioms::take_kernel_only_flag(args);
    match Cli::try_parse_from(std::iter::once("nocompiler-rel".to_owned()).chain(args)) {
        Ok(cli) => cli.command.run(),
        Err(err) => {
            let code = err.exit_code();
            let _ = err.print();
            ExitCode::from(code as u8)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::Parser;

    #[derive(Parser)]
    struct T {
        #[command(subcommand)]
        c: EquivCommand,
    }

    fn args(line: &str) -> Result<EquivArgs, String> {
        match T::try_parse_from(std::iter::once("t").chain(line.split_whitespace())) {
            Ok(T {
                c: EquivCommand::Check(a) | EquivCommand::Prove(a),
            }) => Ok(*a),
            Ok(_) => Err("not check/prove".into()),
            Err(e) => Err(e.to_string()),
        }
    }

    fn route(line: &str) -> Result<Route, String> {
        args(line)?.route()
    }

    #[test]
    fn object_route_rejects_ignored_options() {
        assert_eq!(route("prove o.o:f c.a:g"), Ok(Route::Object));
        assert_eq!(
            route("prove o.s:f c.s:g --lean-dir lean"),
            Ok(Route::Functions)
        );
        let base = "prove o.o:f c.o:f --in-place";
        assert_eq!(route(base), Ok(Route::Object));
        assert_eq!(
            route(&format!("{base} --scope function")),
            Ok(Route::Object)
        );
        for flag in [
            "--scope deployment",
            "--property refinement",
            "--outs r0",
            "--pre x0",
            "--require-typed",
            "--approx 1",
            "--fp-out d0",
            "--strategy bitvector",
            "--log report.jsonl",
            "--place 1000",
            "--lean-dir lean --stack-zone 8",
            "--infer lean",
        ] {
            let error = route(&format!("{base} {flag}")).unwrap_err();
            assert!(error.contains("unsupported"), "{flag}: {error}");
        }
        assert_eq!(
            route(&format!(
                "{base} --offset 4 --size 8 --cert c.rel --lean-dir lean"
            )),
            Ok(Route::Object)
        );
    }

    /// A scratch directory with two files that start like ELF files, removed when dropped.
    struct Elves(std::path::PathBuf);

    impl Drop for Elves {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn elves() -> (Elves, String, String) {
        use std::sync::atomic::{AtomicU32, Ordering};
        static N: AtomicU32 = AtomicU32::new(0);
        let dir = std::env::temp_dir().join(format!(
            "nc-equiv-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let file = |name: &str| {
            let p = dir.join(name);
            let mut head = vec![0u8; 20];
            head[..4].copy_from_slice(b"\x7fELF");
            head[18] = 243;
            std::fs::write(&p, head).unwrap();
            p.to_str().unwrap().to_owned()
        };
        let (a, b) = (file("o.elf"), file("c.elf"));
        (Elves(dir), a, b)
    }

    #[test]
    fn in_place_thumb_outputs_require_explicit_ranges() {
        let (_guard, a, b) = elves();
        for path in [&a, &b] {
            let mut header = std::fs::read(path).unwrap();
            header[4] = 1;
            header[18] = 40;
            std::fs::write(path, header).unwrap();
        }
        let explicit = format!("prove {a}:0x100:0x120 {b}:0x100:0x120 --in-place --outs r1");
        assert!(matches!(route(&explicit), Ok(Route::Replacement { .. })));
        let multi = format!(
            "prove {a} {b} --function 0x100:0x120,0x130:0x150 --in-place --outs 0x130:0x150=r1"
        );
        assert!(matches!(route(&multi), Ok(Route::Replacement { .. })));
        assert!(
            route(&format!(
                "prove {a}:0x100:0x120,f {b}:0x100:0x120,f --in-place --outs 0x100:0x120=r1"
            ))
            .is_err()
        );
        assert!(route(&format!("{explicit} --zone 8")).is_err());
        assert!(route(&format!("prove {a}:f {b}:f --in-place --outs r1")).is_err());
    }

    #[test]
    fn two_functions_stay_with_the_checker() {
        assert_eq!(route("prove l.s r.s"), Ok(Route::Functions));
        assert_eq!(
            route("check l.s:f r.s:f --outs a0,a1"),
            Ok(Route::Functions)
        );
        assert_eq!(
            route("prove o.elf:f c.s --scope function"),
            Ok(Route::Functions)
        );
        assert_eq!(
            route("prove l.s r.s --strategy bitvector"),
            Ok(Route::Functions)
        );
        assert!(args("prove l.s r.s --strategy bv").is_ok());
        // the old flags are gone
        for gone in ["--dag", "--no-dag", "--bv", "--prove", "--hot-patch"] {
            assert!(args(&format!("prove l.s r.s {gone}")).is_err(), "{gone}");
        }
    }

    #[test]
    fn programs_take_the_replacement_route() {
        let (_d, o, c) = elves();
        let r = |left: &str, right: &str| {
            Ok(Route::Replacement {
                left: left.into(),
                right: right.into(),
            })
        };
        assert_eq!(
            route(&format!("prove {o} c.s --function f")),
            r(&format!("{o}:f"), "c.s")
        );
        assert_eq!(
            route(&format!(
                "prove {o} c1.s,c2.s --function f,g --scope program"
            )),
            r(&format!("{o}:f,g"), "c1.s,c2.s")
        );
        assert_eq!(
            route(&format!("prove {o} {c} --function=sum=0x10:0x20")),
            r(&format!("{o}:sum"), &format!("{c}:0x10:0x20"))
        );
        assert_eq!(
            route(&format!("prove {o} {c} --scope deployment")),
            r(&o, &c)
        );
        assert_eq!(
            route("prove o.elf:f c.elf:f --in-place"),
            r("o.elf:f", "c.elf:f")
        );
        assert_eq!(route("prove o.s c.s --scope program"), r("o.s", "c.s"));
        assert_eq!(route("prove o.s c.s --scope region"), r("o.s", "c.s"));
        // an option of the other route is an error
        assert!(route(&format!("prove {o} c.s --function f --outs a1")).is_err());
        assert!(route(&format!("prove {o} c.s --function f --strategy dag")).is_err());
        // given with its default value, still given: not silently dropped
        for flag in [
            "--outs a0",
            "--entry-zone 0",
            "--goal-rounds 0",
            "--strategy auto",
            "--sext a0",
        ] {
            assert!(
                route(&format!("prove {o} c.s --function f {flag}")).is_err(),
                "{flag}"
            );
        }
        // --stack-zone 0 asks for the replacement route like any other value
        assert_eq!(route("prove o.s c.s --stack-zone 0"), r("o.s", "c.s"));
        assert!(route("prove o.elf:g c.s --function f").is_err());
    }

    #[test]
    fn budgets_are_shares_of_the_timeout() {
        assert_eq!(
            stage_budgets(3600),
            Budgets {
                safe: 180,
                sat: 300,
                bv: 1200,
                lemma: 300
            }
        );
        assert_eq!(stage_budgets(1).safe, 1);
    }
}
