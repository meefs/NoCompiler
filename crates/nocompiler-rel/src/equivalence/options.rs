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
// Options

/// How a verification run ends: the internal API behind `equiv check`, `equiv prove` and
/// `proof export`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum VerificationMode {
    /// The checkers only; never a proof.
    #[default]
    Check,
    /// The Lean theorem; success only when it is established.
    Prove,
    /// The Lean modules, written and not built (no theorem).
    Export,
}

/// Which checker of two functions runs.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, clap::ValueEnum)]
pub enum Strategy {
    /// The shared-graph (DAG) checkers for straight-line pairs, then the path checker.
    #[default]
    Auto,
    /// The shared-graph checkers only.
    Dag,
    /// The path checker only, with certificates (given or inferred).
    Path,
    /// RV64, loop-free: path pairs by symbolic execution and `bv_decide`.
    #[value(name = "bitvector", alias = "bv")]
    BitVector,
}

/// The options of one relational check or proof of two functions.
#[derive(Debug, Clone)]
pub struct Opts {
    pub left: String,
    pub right: String,
    /// `--outs` as given; `None`: the ISA's return register (a0, x0, r0).
    pub outs: Option<String>,
    pub zone: Option<u64>,
    /// `--entry-zone N`: the right function may start with different memory in the `N` bytes below
    /// `sp` (`Cert.entryZone`; typed pairs, kernel mode: also `total_equiv_left_zone`).
    pub entry_zone: u64,
    pub pre: Vec<String>,
    pub sext: String,
    pub range: Vec<String>,
    pub region: Vec<String>,
    pub keep: Option<String>,
    pub lemmas: Option<String>,
    /// `--goal-secs N`: report each goal of the path checker still undecided after `N` seconds
    /// (as a goal to prove by hand; 0: off). Default 60.
    pub goal_secs: Option<u64>,
    /// `--goal-rounds N`: after a rejection with an open goal, assume the goal and check again,
    /// up to `N` times (collects the goals to prove by hand). Default 0.
    pub goal_rounds: u32,
    /// Kernel-only proof mode (docs/trust.md "Proof modes").
    pub kernel: bool,
    pub strategy: Strategy,
    pub cert: Option<String>,
    pub mode: VerificationMode,
    /// Explicit inference override ("rust" or "lean"). Empty uses the target default.
    pub infer: String,
    /// The path checker over individual paths rather than blocks.
    pub paths: bool,
    pub no_sty: bool,
    pub no_cap: bool,
    /// Print both sides (images, labels) instead of running the general checker.
    pub sides: bool,
    /// `riscv64|aarch64|thumb`: what the sides must be (else taken from the linked ELF).
    pub target: Option<String>,
    pub(crate) replacement: bool,
    pub(crate) require_typed: bool,
    pub(crate) artifact_checks: String,
    pub(crate) typed_images: Option<[String; 2]>,
    /// `--approx EPS`: error-bounded equivalence of the declared floating-point outputs (AArch64).
    pub approx: Option<crate::isa::aarch64::approx::ApproxArgs>,
    pub(crate) full_observations: bool,
    /// Prove the enclosing function with an in-place change limited to the supplied window.
    pub(crate) contextual_region: bool,
    pub(crate) require_refinement: bool,
    pub(crate) bind_window: bool,
}

impl Opts {
    /// `--outs` on RV64: as given, else `a0`.
    pub fn outs_rv64(&self) -> &str {
        self.outs.as_deref().unwrap_or("a0")
    }
}

impl Default for Opts {
    fn default() -> Self {
        Self {
            left: String::new(),
            right: String::new(),
            // no result registers (the replacement route's own statements), not the ISA default
            outs: Some(String::new()),
            zone: None,
            entry_zone: 0,
            pre: vec![],
            sext: String::new(),
            range: vec![],
            region: vec![],
            keep: None,
            lemmas: None,
            goal_secs: None,
            goal_rounds: 0,
            kernel: false,
            strategy: Strategy::Auto,
            cert: None,
            mode: VerificationMode::Check,
            infer: String::new(),
            paths: false,
            no_sty: false,
            no_cap: false,
            sides: false,
            target: None,
            replacement: false,
            require_typed: false,
            artifact_checks: String::new(),
            typed_images: None,
            approx: None,
            full_observations: false,
            contextual_region: false,
            require_refinement: false,
            bind_window: false,
        }
    }
}

impl Opts {
    /// Whether the run must end in a Lean theorem.
    pub fn proves(&self) -> bool {
        self.mode == VerificationMode::Prove
    }
}

/// A register by ABI name or `xN`.
pub fn reg(name: &str) -> Result<u8, String> {
    let n = name.trim();
    let r = match n {
        "zero" => 0,
        "ra" => 1,
        "sp" => 2,
        "gp" => 3,
        "tp" => 4,
        "t0" => 5,
        "t1" => 6,
        "t2" => 7,
        "s0" | "fp" => 8,
        "s1" => 9,
        _ => {
            let num = |p: &str| n.strip_prefix(p).and_then(|d| d.parse::<u8>().ok());
            if let Some(k) = num("a").filter(|k| *k < 8) {
                10 + k
            } else if let Some(k) = num("s").filter(|k| (2..12).contains(k)) {
                16 + k
            } else if let Some(k) = num("t").filter(|k| (3..7).contains(k)) {
                25 + k
            } else if let Some(k) = num("x").filter(|k| *k < 32) {
                k
            } else {
                return Err(format!("unknown register {n}"));
            }
        }
    };
    Ok(r)
}

pub(crate) fn int0(s: &str) -> Result<i128, String> {
    let s = s.trim();
    let (neg, b) = match s.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, s),
    };
    let v = if let Some(h) = b.strip_prefix("0x").or(b.strip_prefix("0X")) {
        i128::from_str_radix(h, 16)
    } else {
        b.parse::<i128>()
    }
    .map_err(|e| format!("{s}: {e}"))?;
    Ok(if neg { -v } else { v })
}

/// `REG:OFF:LEN` as a Lean region `(reg, off, len)`.
pub fn region(text: &str) -> Result<String, String> {
    let p: Vec<&str> = text.split(':').collect();
    if p.len() != 3 {
        return Err(format!("{text}: REG:OFF:LEN expected"));
    }
    // no permission given: writable (every pair disjoint, as before the flag)
    Ok(format!(
        "({}, {}, {}, true)",
        reg(p[0])?,
        int0(p[1])?,
        int0(p[2])?
    ))
}
