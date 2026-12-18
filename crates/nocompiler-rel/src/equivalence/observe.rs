//! The checker's observability: Stage 1's numbers and first failure (Lean `Gen.Obs`, printed as
//! `REL stats JSON` / `REL fail JSON`) into the report, and the run's stage timings (`--log`).
//! Untrusted, for reporting only.

use crate::certificate::Target;
use serde_json::{Map, Value, json};

/// `REL stats` and `REL fail` of a Stage 1 run: `stage1_stats` and `first_failure` in the report;
/// the failure, readable, first in `why`.
/// A Stage 1 that did not finish (a timeout): the segments it checked (`REL segdone`, in
/// order, each with its numbers) and the one it was in when stopped (`REL segstart` without
/// its `segdone`), as `stage1_segments_done` and `stage1_stopped_in`.
pub(crate) fn stage1_partial(out: &str, res: &mut Map<String, Value>) {
    let done: Vec<Value> = out
        .lines()
        .filter_map(|l| l.strip_prefix("REL segdone "))
        .filter_map(|l| serde_json::from_str(l).ok())
        .collect();
    let started: Vec<&str> = out
        .lines()
        .filter_map(|l| l.strip_prefix("REL segstart "))
        .collect();
    if started.len() > done.len() {
        if let Some(s) = started.last() {
            res.insert("stage1_stopped_in".into(), json!(s.trim()));
        }
    }
    if !done.is_empty() {
        res.insert("stage1_segments_done".into(), Value::Array(done));
    }
}

pub(crate) fn stage1(out: &str, res: &mut Map<String, Value>, why: &mut Vec<String>, isa: Target) {
    let line = |tag: &str| {
        out.lines()
            .find_map(|l| l.strip_prefix(tag))
            .and_then(|j| serde_json::from_str::<Value>(j.trim()).ok())
    };
    if let Some(s) = line("REL stats ") {
        res.insert("stage1_stats".into(), s);
    }
    // a self-call certificate's parts (`REL seg I PC OK MS`): each segment's verdict and time, its
    // decider's numbers (`REL segstats I JSON`) if printed, the failing ones first in `why`
    let stats: std::collections::HashMap<&str, Value> = out
        .lines()
        .filter_map(|l| l.strip_prefix("REL segstats "))
        .filter_map(|l| {
            let (i, j) = l.split_once(' ')?;
            Some((i, serde_json::from_str::<Value>(j.trim()).ok()?))
        })
        .collect();
    let segs: Vec<Value> = out
        .lines()
        .filter_map(|l| l.strip_prefix("REL seg "))
        .filter_map(|l| {
            let w: Vec<&str> = l.split_whitespace().collect();
            let pc = w.get(1)?.parse::<u64>().ok();
            let seg = *w.first()?;
            Some(json!({
                "seg": seg,
                "pc": pc.map(|p| format!("{p:#x}")),
                "ok": *w.get(2)? == "true",
                "ms": w.get(3)?.parse::<u64>().ok()?,
                "decider": stats.get(seg),
            }))
        })
        .collect();
    if !segs.is_empty() {
        for g in segs.iter().filter(|g| g["ok"] == json!(false)) {
            why.insert(
                0,
                format!(
                    "segment {} (cut at {}) rejected",
                    g["seg"].as_str().unwrap_or("?"),
                    g["pc"].as_str().unwrap_or("-")
                ),
            );
        }
        res.insert("stage1_segments".into(), Value::Array(segs));
    }
    if let Some(f) = line("REL fail ") {
        why.insert(0, fail_text(&f, isa));
        res.insert("first_failure".into(), f);
    }
    if let Some(d) = divergence(
        res,
        line("REL fail ").is_none() && line("REL stats ").is_some(),
    ) {
        res.insert("divergence".into(), d);
    }
}

/// The Rust explain (`REL_CERT_EXPLAIN`, `rust_explain`) against Lean's Stage 1: `None` when they
/// agree (both accept, or both reject in the same segment), else what differs.
fn divergence(res: &Map<String, Value>, lean_ok: bool) -> Option<Value> {
    let rust = res.get("rust_explain")?;
    let rust_ok = rust.get("accepts")?.as_bool()?;
    let seg = |v: Option<&Value>| {
        v.and_then(|f| f.get("seg"))
            .and_then(Value::as_str)
            .map(|s| {
                s.trim_start_matches("cut ")
                    .trim_start_matches("0x")
                    .trim_start_matches('0')
                    .to_string()
            })
    };
    let rust_seg = seg(rust.get("first_failure"));
    let lean_seg = seg(res.get("first_failure"));
    if rust_ok == lean_ok && (lean_ok || rust_seg == lean_seg) {
        return None;
    }
    Some(json!({
        "rust_accepts": rust_ok,
        "lean_accepts": lean_ok,
        "rust_first_failure": rust.get("first_failure"),
        "lean_first_failure": res.get("first_failure").map(|f| json!({
            "seg": f.get("seg"), "pcL": f.get("pcL"), "pcR": f.get("pcR"), "what": f.get("what")
        })),
        "note": if rust_ok != lean_ok {
            "the Rust port and the Lean checker disagree on the certificate"
        } else {
            "both reject, at different segments"
        },
    }))
}

/// A failure in words: segment, path ends, what, the terms compared.
pub(crate) fn fail_text(f: &Value, isa: Target) -> String {
    let pc = |k: &str| {
        f.get(k)
            .and_then(Value::as_u64)
            .map_or("return".to_string(), |p| format!("{p:#x}"))
    };
    let s = |k: &str| f.get(k).and_then(Value::as_str).unwrap_or_default();
    let terms: Vec<String> = f
        .get("terms")
        .and_then(Value::as_array)
        .map(|ts| {
            ts.iter()
                .filter_map(Value::as_str)
                .map(|t| crate::certificate::explain_text(isa, t))
                .collect()
        })
        .unwrap_or_default();
    let mut t = format!(
        "{}: left end {}, right end {}: {}",
        s("seg"),
        pc("pcL"),
        pc("pcR"),
        s("what")
    );
    if !terms.is_empty() {
        t += &format!("; {}", terms.join(" vs "));
    }
    if let Some(n) = f.get("path_len").and_then(Value::as_u64) {
        t += &format!(" (path of {n} conditions)");
    }
    t
}

/// The run's start (set when the command line is read).
pub static START: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();

/// `--log FILE.jsonl`: the file each report is appended to (one JSON line).
pub static LOG: std::sync::OnceLock<String> = std::sync::OnceLock::new();

/// The stage a report's timing key measures.
fn stage_name(key: &str) -> Option<&'static str> {
    Some(match key {
        "propose_seconds" => "rust inference",
        "lean_search_seconds" => "stage 1 check",
        "infer_seconds" => "stage 1",
        "kernel_seconds" => "stage 2",
        "safe_seconds" => "safety",
        "dag_seconds" | "dagn_seconds" => "dag",
        "bv_seconds" => "bit-vector",
        "bv_explore_seconds" => "bit-vector exploration",
        _ => return None,
    })
}

/// The stages' wall times found in a report (nested reports too: `at` is their path).
fn stages_of(v: &Value, at: &str, out: &mut Vec<Value>) {
    match v {
        Value::Object(m) => {
            for (k, x) in m {
                if let (Some(n), Some(s)) = (stage_name(k), x.as_f64()) {
                    out.push(json!({"stage": n, "seconds": s, "at": at}));
                } else if x.is_object() || x.is_array() {
                    let p = if at.is_empty() {
                        k.clone()
                    } else {
                        format!("{at}.{k}")
                    };
                    stages_of(x, &p, out);
                }
            }
        }
        Value::Array(xs) => {
            for (i, x) in xs.iter().enumerate() {
                stages_of(x, &format!("{at}[{i}]"), out);
            }
        }
        _ => {}
    }
}

/// Add `run` to a report (total wall time, the stages' times, the exit reason, Stage 1's check
/// numbers) and append the report to `--log`'s file.
pub fn finish(res: &mut Map<String, Value>, code: u8) {
    let mut stages = vec![];
    stages_of(&Value::Object(res.clone()), "", &mut stages);
    let mut run = json!({
        "total_seconds": START.get().map_or(0.0, |t| t.elapsed().as_secs_f64()),
        "stages": stages,
        "exit_reason": exit_reason(res, code),
        "exit_code": code,
    });
    if let Some(c) = res.get("cert").and_then(Value::as_str) {
        if let Ok(t) = std::fs::read_to_string(c) {
            run["cert_size"] = cert_size(&t);
        }
    }
    if let Some(s) = res.get("stage1_stats") {
        run["stage1_check_seconds"] =
            json!(s.get("check_ns").and_then(Value::as_u64).unwrap_or(0) as f64 / 1e9);
    }
    res.insert("run".into(), run);
    if let Some(f) = LOG.get() {
        use std::io::Write;
        let line = Value::Object(res.clone()).to_string();
        if let Err(e) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(f)
            .and_then(|mut h| writeln!(h, "{line}"))
        {
            eprintln!("warning: --log {f}: {e}");
        }
    }
}

/// The exit reason of a report: proved / accepted / rejected / timeout at a stage / error.
pub fn exit_reason(res: &Map<String, Value>, code: u8) -> String {
    let get = |k: &str| res.get(k).and_then(Value::as_str).unwrap_or_default();
    match (get("status"), get("verdict"), code) {
        ("proved", _, _) => "proved".into(),
        (s @ ("function-proved" | "region-proved" | "unchanged"), _, 0) => s.into(),
        (_, "timeout", _) => "timeout at stage 1".into(),
        (_, "not-proved", _) => format!(
            "not proved at stage 2 ({})",
            res.get("proof_failure")
                .and_then(|p| p.get("reason"))
                .and_then(Value::as_str)
                .unwrap_or("failed")
        ),
        (_, "reject", _) => "rejected at stage 1".into(),
        (_, "accept", 0) => "accepted (stage 1)".into(),
        (_, v, _) if !v.is_empty() => v.to_string(),
        (s, _, _) => s.to_string(),
    }
}

/// The certificate's size: cuts, path-end nodes and characters (from its Lean text).
pub fn cert_size(cert: &str) -> Value {
    json!({
        "cuts": cert.matches("pcL :=").count(),
        "facts": cert.matches("facts :=").count(),
        "chars": cert.len(),
    })
}
