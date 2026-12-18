//! Equivalence of two functions: the Stage 1 / Stage 2 pipeline, its options, the
//! sides, and the Lean export; also the hub the checker and replacement modules import
//! (`use crate::equivalence::*`, formerly `crate::prove`).
//!
//! `nocompiler-rel prove|check LEFT.s[:fn] RIGHT.s[:fn] [flags]`: prove two RISC-V functions
//! equivalent in Lean (`nocompiler equiv prove`; docs/specification/equivalence.md). One line of JSON:
//! the verdict, the proof status, and how it was reached.
//!
//! * `--strategy bitvector`: loop-free functions with branches, by symbolic execution and `bv_decide`
//!   (`Rel/BvEquiv.lean`).
//! * Straight-line pairs: the shared-graph checker (`Rel/Dag.lean`, `dag_sound`), then the
//!   normalizing one with the lemmas of `--lemmas` (`Rel/DagN*.lean`, `dagN_sound`). A lemma without
//!   a named Lean proof is tried with `bv_decide`, then `omega`; else a `sorry` slot file is written.
//! * Anything else: the general (path-based) checker with certificates, given (`--cert`) or
//!   inferred. `--sides` prints the sides built here (`"sides"`) instead, with exit code 3.
//!
//! Nothing here is trusted: each verdict is a Lean theorem whose axioms are checked, or a
//! rejection. Each Lean job runs under a memory cap (`REL_MEM`, default 8G) in its own
//! systemd scope, one at a time.

#![allow(unused_imports)]

pub mod export;
pub(crate) mod fixed;
pub mod observe;
pub mod options;
pub(crate) mod path;
pub mod prove;
pub mod sides;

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

use crate::{checker::sigpre, isa::rv64::rules};

// Moved to `nocompiler_typed::toolchain` (the toolchain the safe and equivalence drivers share).
pub(crate) use nocompiler_typed::toolchain::{
    cflags_for, clang, env_or, lean_dir, link, run, set_setting, target_of, typed_command,
};

/// This program, for one of its own `equiv` subcommands (`path`, e.g. `["cert", "infer"]`):
/// `nocompiler-rel PATH…` when run as that binary, `nocompiler equiv PATH…` when run as the
/// unified `nocompiler`.
pub fn self_command(path: &[&str]) -> Result<Command, String> {
    let me = std::env::current_exe().map_err(|e| e.to_string())?;
    let name = me
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    let mut cmd = Command::new(&me);
    if !name.starts_with("nocompiler-rel") {
        cmd.arg("equiv");
    }
    cmd.args(path);
    Ok(cmd)
}

// The sections moved to their modules (P10); every old path still resolves here.
#[allow(unused_imports)]
pub use crate::checker::bv::*;
#[allow(unused_imports)]
pub use crate::checker::dag::*;
#[allow(unused_imports)]
pub use crate::checker::general::*;
#[allow(unused_imports)]
pub use crate::deployment::replacement::context::*;
#[allow(unused_imports)]
pub use crate::equivalence::export::*;
#[allow(unused_imports)]
pub use crate::equivalence::options::*;
#[allow(unused_imports)]
pub use crate::equivalence::prove::*;
#[allow(unused_imports)]
pub use crate::equivalence::sides::*;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn registers() {
        assert_eq!(reg("a0").unwrap(), 10);
        assert_eq!(reg("a7").unwrap(), 17);
        assert_eq!(reg("s0").unwrap(), 8);
        assert_eq!(reg("fp").unwrap(), 8);
        assert_eq!(reg("s1").unwrap(), 9);
        assert_eq!(reg("s2").unwrap(), 18);
        assert_eq!(reg("s11").unwrap(), 27);
        assert_eq!(reg("t2").unwrap(), 7);
        assert_eq!(reg("t3").unwrap(), 28);
        assert_eq!(reg("t6").unwrap(), 31);
        assert_eq!(reg("x31").unwrap(), 31);
        assert!(reg("a8").is_err());
        assert!(reg("x32").is_err());
    }

    #[test]
    fn regions_and_ints() {
        assert_eq!(region("a0:0:40").unwrap(), "(10, 0, 40, true)");
        assert_eq!(region("sp:-0x10:16").unwrap(), "(2, -16, 16, true)");
        assert_eq!(int0("-31").unwrap(), -31);
        assert_eq!(int0("0x1f").unwrap(), 31);
    }

    #[test]
    fn scoped_axiom_report_and_trust_modes() {
        use nocompiler_proof::axioms::reported_axioms;
        let native_policy = AxiomPolicy::Native(&["native_decide"]);
        let kernel = AxiomPolicy::Kernel;
        let report = |theorem: &str, axioms: &[&str]| {
            format!(
                "NOCOMPILER_AXIOMS {}",
                json!({"theorem": theorem, "axioms": axioms})
            )
        };
        let native = report(
            TOTAL_EQUIV,
            &["propext", "dagN_ok._native.native_decide.ax_1_1"],
        );
        let axs = reported_axioms(&native, TOTAL_EQUIV).unwrap();
        assert!(native_policy.unexpected(&axs).is_empty());
        assert_eq!(kernel.unexpected(&axs), vec![axs[1].clone()]);
        assert!(reported_axioms(&native, PARTIAL_EQUIV).is_none());
        assert!(
            reported_axioms("'total_equiv' depends on axioms: [propext]", TOTAL_EQUIV).is_none()
        );
        assert!(reported_axioms("NOCOMPILER_AXIOMS malformed", TOTAL_EQUIV).is_none());
        assert!(reported_axioms(&format!("{native}\n{native}"), TOTAL_EQUIV).is_none());
        let sorry = reported_axioms(&report(TOTAL_EQUIV, &["sorryAx"]), TOTAL_EQUIV).unwrap();
        assert_eq!(native_policy.unexpected(&sorry), vec!["sorryAx"]);
        assert_eq!(kernel.unexpected(&sorry), vec!["sorryAx"]);
    }

    #[test]
    fn lean_diagnostic_preserves_utf8_at_the_byte_limit() {
        let out = format!("λ{}", "x".repeat(1999));
        assert!(!out.is_char_boundary(out.len() - 2000));
        assert_eq!(lean_diagnostic(&out), &out[2..]);
        assert_eq!(lean_diagnostic("short λ"), "short λ");
        let error = "x.lean:3:4: error: boom";
        let out = format!("{error}\n{out}");
        assert_eq!(lean_diagnostic(&out), error);
        assert_eq!(errors(&out), vec![error]);
    }

    #[test]
    fn table_split_and_markers() {
        let (main, ents) =
            split_table("{ outs := [10], table := [((a, b), [c]), ((d), [])], cuts := [] }")
                .unwrap();
        assert_eq!(
            main,
            "{ outs := [10], table := [ref_0, ref_1], cuts := [] }"
        );
        assert_eq!(
            ents,
            vec!["((a, b), [c])".to_string(), "((d), [])".to_string()]
        );
        let (main, ents) = split_table("{ table := [], x := 1 }").unwrap();
        assert_eq!(main, "{ table := [], x := 1 }");
        assert!(ents.is_empty());
        let out = "noise\nREL verdict true\nREL cert { a := 1,\n  b := 2 }\nREL end\nREL why x\n";
        assert_eq!(rel_cert(out).unwrap(), "{ a := 1,\n  b := 2 }");
        assert_eq!(rel_line(out, "verdict"), Some("true"));
        assert_eq!(rel_line(out, "weaker"), None);
    }

    #[test]
    fn straight_line() {
        let s = |words: Vec<u32>| Side {
            src: String::new(),
            func: String::new(),
            base: 0x1000,
            size: 4 * words.len() as u64,
            words,
            halfwords: Vec::new(),
            thumb_dsp: false,
            entry: 0x1000,
            elf: String::new(),
            elf_sha256: String::new(),
            labels: BTreeMap::new(),
            callees: Vec::new(),
            export: None,
            types: None,
            signed: false,
        };
        assert!(straight(&s(vec![0x00a50533, RET])));
        assert!(!straight(&s(vec![0x00050463, RET]))); // beqz a0
    }
}
