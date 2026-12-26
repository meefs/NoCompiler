//! `nocompiler safe prove`: Lean proofs of the type checker's verdicts on linked images, one
//! function at a time (the port of `lean/scripts/kernelcheck.py`).
//!
//! ```text
//! nocompiler safe prove [--out FILE.jsonl] [--ledger OUT.json] [--ledger-from RESULTS.jsonl]
//!                       [--mem 4G] [--timeout SECS] [--log-dir DIR] [--kernel-only] FILE.s[:fn1,fn2] ...
//! ```
//!
//! For each typed-assembly file: assemble and link it (`ret` stubs for undefined callees), export
//! the checker's record against the linked image, and for each function named (or every function
//! of the record) prove
//!
//! ```text
//! theorem chk_<f> : fn_<f>.check code = true := by nocompiler_check
//! ```
//!
//! (on ARMv7E-M `fn_<f>.check Profile.base code`, or `Profile.withDsp` when the record names it)
//!
//! in its own Lean process under a memory scope, followed by a scoped axiom audit. One process
//! at a time; before each, it waits until `MemAvailable` covers the memory limit (another job's
//! large Lean process). `Fn.check_sound` turns each theorem into `Meets` for the function, its
//! callees' signatures assumed. By default the check is one guarded `native_decide`
//! (`set_option nocompiler.native true`; trusts the compiler: `Lean.ofReduceBool`, reported in
//! `axioms`); `--kernel-only` checks it in the kernel, one part per point, and a proof counts
//! only with the standard axioms (docs/trust.md "Proof modes").
//!
//! One JSON line per function: file, function, result (proved | not-proved | out-of-memory |
//! timeout | heartbeats | lean-error), seconds, peak KB, axioms, return code, first error line.
//! `--ledger` also writes a compact ledger: per file, the Rust checker's statuses, with every
//! kernel-proved function marked proved. `--ledger-from` builds the ledger from earlier results
//! without running Lean. The limits default to `KERNEL_MEM` (4G), `KERNEL_TIMEOUT` (3600 s) and
//! `KERNEL_LOGDIR`.

use crate::toolchain::{cflags_for, clang, env_or, lean_dir, link, root, run, typed_command};
use nocompiler_proof::{
    axioms::{AxiomPolicy, Evidence},
    lean_runtime::{self, Completion, Limits, Mode},
};
use serde_json::{Map, Value, json};
use std::collections::BTreeMap;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Duration;

#[derive(clap::Args)]
pub struct Args {
    /// Append function results to this JSON Lines file.
    #[arg(long)]
    out: Option<String>,
    /// Write a JSON ledger.
    #[arg(long)]
    ledger: Option<String>,
    /// Rebuild the ledger from an existing JSON Lines file.
    #[arg(long, requires = "ledger")]
    ledger_from: Option<String>,
    /// Memory limit per Lean job, e.g. 4G (KERNEL_MEM).
    #[arg(long, value_parser = nocompiler_proof::lean_runtime::memory_limit)]
    mem: Option<String>,
    /// Time limit per Lean job in seconds (KERNEL_TIMEOUT).
    #[arg(long, value_parser = clap::value_parser!(u64).range(1..=i64::MAX as u64))]
    timeout: Option<u64>,
    /// Directory for Lean logs (KERNEL_LOGDIR).
    #[arg(long)]
    log_dir: Option<String>,
    #[arg(long, hide = true)]
    checker: Option<String>,
    #[arg(required = true, value_name = "FILE.s[:FUNCTIONS]")]
    files: Vec<String>,
}

pub(crate) struct Opts {
    mem: String,
    timeout: u64,
    log_dir: Option<String>,
}

impl Opts {
    pub(crate) fn resolve(
        mem: Option<String>,
        timeout: Option<u64>,
        log_dir: Option<String>,
    ) -> Self {
        Self {
            mem: mem.unwrap_or_else(|| env_or("KERNEL_MEM", "4G")),
            timeout: timeout
                .unwrap_or_else(|| env_or("KERNEL_TIMEOUT", "3600").parse().unwrap_or(3600)),
            log_dir: log_dir.or_else(|| std::env::var("KERNEL_LOGDIR").ok()),
        }
    }

    pub(crate) fn limits(&self) -> Limits<'_> {
        Limits {
            wall_secs: (self.timeout != 0).then_some(self.timeout),
            memory: Some(&self.mem),
            ..Limits::default()
        }
    }
}

fn mem_bytes(s: &str) -> u64 {
    nocompiler_proof::lean_runtime::memory_bytes(s).unwrap_or(4 << 30)
}

/// A `/proc/meminfo` field in bytes; `None` where there is no such file (macOS, Windows).
fn meminfo(field: &str) -> Option<u64> {
    std::fs::read_to_string("/proc/meminfo").ok().and_then(|t| {
        t.lines().find_map(|l| {
            l.strip_prefix(field)
                .and_then(|r| r.strip_prefix(':'))
                .and_then(|r| r.split_whitespace().next())
                .and_then(|k| k.parse::<u64>().ok())
                .map(|k| k * 1024)
        })
    })
}

fn mem_available() -> u64 {
    meminfo("MemAvailable").unwrap_or(u64::MAX)
}

/// Whether to wait for `want` bytes to be free before starting Lean. The wait is for other jobs
/// to finish; an amount larger than the machine's memory never comes free, so it is not waited
/// for (the 8G default on a smaller machine waited forever, silently).
fn waits_for(want: u64, total: Option<u64>) -> bool {
    total.is_none_or(|t| want <= t)
}

/// Wait until `--mem` is free, saying so once per run rather than sitting silent.
fn wait_for_memory(mem: &str) {
    use std::sync::atomic::{AtomicBool, Ordering};
    static SAID: AtomicBool = AtomicBool::new(false);
    let want = mem_bytes(mem);
    let total = meminfo("MemTotal");
    if !waits_for(want, total) {
        if !SAID.swap(true, Ordering::Relaxed) {
            eprintln!(
                "note: --mem {mem} is more than this machine's {} MiB; starting Lean without waiting \
                 for it to be free (--mem or KERNEL_MEM sets it)",
                total.unwrap_or(0) >> 20
            );
        }
        return;
    }
    while mem_available() < want {
        if !SAID.swap(true, Ordering::Relaxed) {
            eprintln!(
                "waiting for {mem} of free memory before starting Lean ({} MiB free; \
                 --mem or KERNEL_MEM lowers it)",
                mem_available() >> 20
            );
        }
        std::thread::sleep(Duration::from_secs(30));
    }
}

fn ident(name: &str) -> String {
    name.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

/// The path as the Python script printed it: relative to the source tree when inside it.
fn rel(src: &str) -> String {
    let p = std::fs::canonicalize(src).unwrap_or_else(|_| PathBuf::from(src));
    let r = std::fs::canonicalize(root()).unwrap_or_else(|_| root());
    p.strip_prefix(&r)
        .map(|x| x.to_string_lossy().into_owned())
        .unwrap_or_else(|_| src.to_string())
}

/// The library tactic that proves `fn_<f>.check code = true`: `nocompiler_check`
/// (`NoCompiler.Tactic`: one kernel check for the structure and one per point, joined by
/// `Fn.check_of_parts_n`; the goal's head, `ISA.RV64.Typed.Fn.check`, `ISA.AArch64.Typed.Fn.check` or
/// `ISA.Armv7EM.Typed.Fn.check`, picks the ISA).
const CHECK_TACTIC: &str = "nocompiler_check";

/// The record's text with `import NoCompiler.Tactic` after its first import line.
fn with_tactic_import(body: &str) -> String {
    let mut out = String::with_capacity(body.len() + 32);
    let mut done = false;
    for line in body.lines() {
        out.push_str(line);
        out.push('\n');
        if !done && line.starts_with("import ") {
            out.push_str("import NoCompiler.Tactic\n");
            done = true;
        }
    }
    out
}

/// The exported record on the linked image with `def code`, the functions in it, and the
/// arguments of their checks after the record (`fn_<f>.check <args> = true`): `code` on RV64 and
/// AArch64, `<profile> code` on ARMv7E-M.
fn module(src: &str, tmp: &Path) -> Result<(String, Vec<String>, String), String> {
    let text = std::fs::read_to_string(src).map_err(|e| format!("{src}: {e}"))?;
    let stem = ident(
        &Path::new(src)
            .file_stem()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_default(),
    );
    let obj = tmp.join(format!("{stem}.o"));
    let target = crate::target::Target::detect(&text);
    let a64 = target == Some(crate::target::Target::Aarch64);
    if !run(Command::new(clang())
        .args(cflags_for(&text))
        .arg(src)
        .arg("-o")
        .arg(&obj))?
    .status
    .success()
    {
        return Err("assemble failed".into());
    }
    let elf = tmp.join(format!("{stem}.elf"));
    link(&text, &obj, &elf, tmp, &stem).map_err(|_| "link failed".to_string())?;
    let exp = tmp.join(format!("{stem}.export.lean"));
    let mut ck = typed_command()?;
    let _ = ck
        .arg("check")
        .arg(src)
        .arg("--export-lean")
        .arg(&exp)
        .arg("--image")
        .arg(&elf)
        .output();
    let body = std::fs::read_to_string(&exp).map_err(|_| "no record".to_string())?;
    let body = with_tactic_import(&body);
    let ns = body
        .lines()
        .find_map(|l| {
            l.strip_prefix("namespace ")
                .map(|n| n.split_whitespace().next().unwrap_or("").to_string())
        })
        .ok_or("no namespace in the record")?;
    if target == Some(crate::target::Target::Thumb) {
        return Ok(thumb_module(&body, &ns));
    }
    let bytes = std::fs::read(&elf).map_err(|e| e.to_string())?;
    let e =
        nocompiler_format::elf64::Elf::parse(&bytes).map_err(|_| "no linked .text".to_string())?;
    let sec = e
        .sections
        .iter()
        .find(|s| s.name == ".text")
        .ok_or("no linked .text")?;
    let data = &bytes[sec.offset as usize..(sec.offset + sec.size) as usize];
    let ws: Vec<String> = data
        .chunks_exact(4)
        .map(|c| format!("0x{:08x}#32", u32::from_le_bytes([c[0], c[1], c[2], c[3]])))
        .collect();
    // the AArch64 record already holds the linked code (it was exported with --image)
    let head = if a64 {
        format!(
            "{body}\n\nopen {ns}\nopen NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Typed\n\n"
        )
    } else {
        format!(
            "{body}\n\nopen {ns}\nopen NoCompiler NoCompiler.ISA.RV64 NoCompiler.Typed NoCompiler.ISA.RV64.Typed\nopen NoCompiler.Logic\n\ndef code : Code := ⟨0x{:x}#64, #[{}]⟩\n\n",
            sec.addr,
            ws.join(", ")
        )
    };
    // `/-- `name`: section S offset 0x…`: the functions of the record
    let names = body
        .lines()
        .filter_map(|l| {
            let r = l.strip_prefix("/-- `")?;
            let (name, rest) = r.split_once("`: section ")?;
            let mut w = rest.split_whitespace();
            let (_sec, kw, off) = (w.next()?, w.next()?, w.next()?);
            (kw == "offset" && off.starts_with("0x")).then(|| name.to_string())
        })
        .collect();
    Ok((head, names, "code".into()))
}

/// The ARMv7E-M record (`check --export-lean --image`: it holds the linked `def code` and one
/// `def fn_<f> : Fn where` per function) and the profile its checks run under, as the Thumb
/// export path picks it (`Profile.withDsp` when the record names it, else `Profile.base`).
fn thumb_module(body: &str, ns: &str) -> (String, Vec<String>, String) {
    let head = format!(
        "{body}\n\nopen {ns}\nopen NoCompiler NoCompiler.ISA.Armv7EM NoCompiler.ISA.Armv7EM.Typed\n\n"
    );
    let names = body
        .lines()
        .filter_map(|l| {
            let r = l.strip_prefix("def fn_")?;
            let (name, ty) = r.split_once(':')?;
            ty.trim().starts_with("Fn").then(|| name.trim().to_string())
        })
        .collect();
    let profile = if body.contains("Profile.withDsp") {
        "Profile.withDsp"
    } else {
        "Profile.base"
    };
    (head, names, format!("{profile} code"))
}

/// Prove one function's verdict: one guarded `native_decide` by default, in the kernel under
/// `--kernel-only` (docs/trust.md "Proof modes").
fn prove(o: &Opts, head: &str, args: &str, name: &str, tmp: &Path) -> Map<String, Value> {
    let id = ident(name);
    let f = tmp.join(format!("chk_{id}.lean"));
    let theorem = format!("chk_{id}");
    let evidence = Evidence {
        theorem: &theorem,
        policy: AxiomPolicy::configured(),
    };
    let native = nocompiler_proof::axioms::native_option_in();
    let text = evidence.module(&format!(
        "{head}set_option maxRecDepth 100000 in\n{native}theorem {theorem} : fn_{id}.check {args} = true := by {CHECK_TACTIC}\n"
    ));
    let mut row = Map::new();
    row.insert("function".into(), json!(name));
    if let Err(e) = std::fs::write(&f, text) {
        row.insert("result".into(), json!("lean-error"));
        row.insert("error".into(), json!(e.to_string()));
        return row;
    }
    wait_for_memory(&o.mem);
    let scope = format!("kernelcheck-{id}");
    let job = lean_runtime::run(
        &lean_dir(),
        &f,
        Mode::Env,
        Limits {
            scope_secs: Some(o.timeout.saturating_add(60)),
            scope_name: Some(&scope),
            peak_memory: true,
            ..o.limits()
        },
    );
    let out = &job.out;
    let rc = job.rc;
    let ax = evidence.report(&job);
    let err = out.lines().find(|l| l.contains("error"));
    if let Some(d) = &o.log_dir {
        let _ = std::fs::write(
            Path::new(d).join(format!("{id}.log")),
            format!("returncode {rc}\n{out}"),
        );
    }
    // the scope's OOM kill takes /usr/bin/time down too (no PEAK line); the journal says so
    let journal = job
        .scope
        .as_deref()
        .and_then(|scope| {
            Command::new("journalctl")
                .args([
                    "--user",
                    "-u",
                    &format!("{scope}.scope"),
                    "--no-pager",
                    "-q",
                ])
                .output()
                .ok()
        })
        .map(|output| String::from_utf8_lossy(&output.stdout).to_lowercase())
        .unwrap_or_default();
    let oom = journal.contains("oom") || (journal.contains("memory") && journal.contains("kill"));
    let result = if job.completion == Completion::Timeout {
        "timeout"
    } else if oom
        || job.completion == Completion::MemoryLimit
        || job.rc == 143
        || out.contains("Killed")
        || (job.peak_kb.is_none() && job.rc == -9)
    {
        "out-of-memory"
    } else if err.is_some_and(|e| e.contains("heartbeat")) {
        "heartbeats"
    } else if err.is_none() && evidence.accepts(&job, ax.as_deref()) {
        "proved"
    } else if err.is_some_and(|e| e.contains("decide") || e.contains("the checker rejects")) {
        // `nocompiler_check` refuted the check
        "not-proved"
    } else {
        "lean-error"
    };
    row.insert("result".into(), json!(result));
    row.insert("seconds".into(), json!(job.secs));
    row.insert("peak_kb".into(), json!(job.peak_kb));
    row.insert("axioms".into(), json!(ax));
    row.insert("returncode".into(), json!(rc));
    let diagnostic = err.map(str::to_owned).or_else(|| {
        (rc != 0)
            .then(|| {
                out.lines()
                    .find(|line| !line.trim().is_empty())
                    .map(str::to_owned)
            })
            .flatten()
    });
    row.insert("error".into(), json!(diagnostic));
    row
}

/// The compact ledger of one file: the Rust checker's statuses, kernel-proved functions marked
/// proved.
fn ledger_entry(src: &str, results: &BTreeMap<(String, String), Map<String, Value>>) -> Value {
    let mut funcs: Vec<Value> = vec![];
    let mut undef: Vec<String> = vec![];
    if let Ok(tmp) = lean_runtime::workspace("kernelcheck-ledger-", None) {
        let led = tmp.path().join("ledger.json");
        if let Ok(mut ck) = typed_command() {
            let _ = ck.arg("check").arg(src).arg("--ledger").arg(&led).output();
        }
        let obj = tmp.path().join("x.o");
        let text = std::fs::read_to_string(src).unwrap_or_default();
        let ok = run(Command::new(clang())
            .args(cflags_for(&text))
            .arg(src)
            .arg("-o")
            .arg(&obj))
        .map(|r| r.status.success())
        .unwrap_or(false);
        if ok {
            if let Ok(b) = std::fs::read(&obj) {
                if let Ok(e) = nocompiler_format::elf64::Elf::parse(&b) {
                    undef = e
                        .symbols
                        .iter()
                        .filter(|s| s.shndx == 0 && !s.name.is_empty() && !s.name.starts_with('.'))
                        .map(|s| s.name.clone())
                        .collect();
                    undef.sort();
                    undef.dedup();
                }
            }
        }
        if let Ok(t) = std::fs::read_to_string(&led) {
            if let Ok(v) = serde_json::from_str::<Value>(&t) {
                funcs = v
                    .get("functions")
                    .and_then(|f| f.as_array())
                    .cloned()
                    .unwrap_or_default();
            }
        }
    }
    let file = rel(src);
    let out: Vec<Value> = funcs
        .iter()
        .map(|f| {
            let name = f
                .get("name")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .to_string();
            let status = f
                .get("status")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .to_string();
            let mut e = Map::new();
            e.insert("name".into(), json!(name));
            e.insert("status".into(), json!(status));
            if let Some(r) = results.get(&(file.clone(), name.clone())) {
                let mut k = Map::new();
                for key in ["result", "seconds", "peak_kb", "mode"] {
                    if let Some(v) = r.get(key).filter(|v| !v.is_null()) {
                        k.insert(key.into(), v.clone());
                    }
                }
                e.insert("kernel".into(), Value::Object(k));
                if r.get("result").and_then(|x| x.as_str()) == Some("proved") && status == "checked"
                {
                    let id = ident(&name);
                    e.insert("status".into(), json!("proved"));
                    e.insert(
                        "evidence".into(),
                        json!({
                            "lean_module": "nocompiler safe prove (linked image)",
                            "theorem": format!("chk_{id} : fn_{id}.check code = true"),
                            "axioms": r.get("axioms"),
                            "callees_assumed": undef,
                        }),
                    );
                }
            }
            Value::Object(e)
        })
        .collect();
    json!({"file": file, "functions": out})
}

fn write_ledger(
    path: &str,
    files: &[String],
    results: &BTreeMap<(String, String), Map<String, Value>>,
) -> Result<(), String> {
    let led = json!({
        "checker": "nocompiler safe prove",
        "meaning": if nocompiler_proof::axioms::kernel_only() { "proved: Fn.check_sound with a kernel proof of fn.check on the linked image (standard axioms only); checked: the Rust checker alone (trusted)" } else { "proved: Fn.check_sound with a proof of fn.check on the linked image (native_decide: standard axioms and the Lean compiler, listed per function); checked: the Rust checker alone (trusted)" },
        "files": files.iter().map(|f| ledger_entry(f, results)).collect::<Vec<_>>(),
    });
    let text = serde_json::to_string_pretty(&led).map_err(|e| e.to_string())?;
    std::fs::write(path, text).map_err(|e| format!("{path}: {e}"))
}

/// The rows of one `FILE.s[:fn1,fn2]`: one per function proved (or one `*` row for an error).
fn rows_for(o: &Opts, src: &str, only: &[String]) -> Vec<Map<String, Value>> {
    let src = src.to_owned();
    match lean_runtime::workspace("kernelcheck-", None) {
        Err(e) => vec![{
            let mut m = Map::new();
            m.insert("function".into(), json!("*"));
            m.insert("result".into(), json!(e.to_string()));
            m
        }],
        Ok(_) if let Err(e) = std::fs::read_to_string(&src) => vec![Map::from_iter([
            ("function".into(), json!("*")),
            ("result".into(), json!("invalid-input")),
            ("error".into(), json!(format!("{src}: {e}"))),
        ])],
        Ok(tmp) => match module(&src, tmp.path()) {
            Err(why) => vec![{
                let mut m = Map::new();
                m.insert("function".into(), json!("*"));
                m.insert("result".into(), json!(why));
                m
            }],
            Ok((_, names, _)) if names.is_empty() || only.iter().any(|f| !names.contains(f)) => {
                let missing: Vec<_> = only.iter().filter(|f| !names.contains(f)).collect();
                vec![Map::from_iter([
                    ("function".into(), json!("*")),
                    ("result".into(), json!("invalid-input")),
                    (
                        "error".into(),
                        json!(format!(
                            "no eligible proof functions or unknown selection: {missing:?}"
                        )),
                    ),
                ])]
            }
            Ok((head, names, args)) => names
                .iter()
                .filter(|n| only.is_empty() || only.contains(n))
                .map(|n| prove(o, &head, &args, n, tmp.path()))
                .collect(),
        },
    }
}

impl Args {
    pub fn run(self) -> ExitCode {
        let o = Opts::resolve(self.mem.clone(), self.timeout, self.log_dir.clone());
        let mut srcs: Vec<String> = self
            .files
            .iter()
            .map(|s| s.split_once(':').map(|x| x.0).unwrap_or(s).to_string())
            .collect();
        srcs.sort();
        srcs.dedup();
        if let Some(from) = &self.ledger_from {
            let mut results = BTreeMap::new();
            let text = match std::fs::read_to_string(from) {
                Ok(t) => t,
                Err(e) => {
                    eprintln!("{from}: {e}");
                    return ExitCode::from(3);
                }
            };
            for (index, line) in text
                .lines()
                .enumerate()
                .filter(|(_, l)| !l.trim().is_empty())
            {
                let r = match serde_json::from_str::<Map<String, Value>>(line) {
                    Ok(row) => row,
                    Err(e) => {
                        eprintln!("{from}:{}: {e}", index + 1);
                        return ExitCode::from(3);
                    }
                };
                let fields = (
                    r.get("file").and_then(Value::as_str),
                    r.get("function").and_then(Value::as_str),
                    r.get("result").and_then(Value::as_str),
                );
                let (Some(file), Some(function), Some(_)) = fields else {
                    eprintln!(
                        "{from}:{}: expected file, function and result strings",
                        index + 1
                    );
                    return ExitCode::from(3);
                };
                results.insert((file.to_owned(), function.to_owned()), r);
            }
            let Some(out) = &self.ledger else {
                eprintln!("--ledger-from needs --ledger OUT.json");
                return ExitCode::from(2);
            };
            return match write_ledger(out, &srcs, &results) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => {
                    eprintln!("{e}");
                    ExitCode::from(3)
                }
            };
        }
        let mut out = match self
            .out
            .as_ref()
            .map(|path| {
                std::fs::OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(path)
                    .map_err(|e| format!("{path}: {e}"))
            })
            .transpose()
        {
            Ok(out) => out,
            Err(e) => {
                eprintln!("{e}");
                return ExitCode::from(3);
            }
        };
        let mut collected = BTreeMap::new();
        let mut all_proved = true;
        let mut invalid_input = false;
        for spec in &self.files {
            let (src, only) = match spec.split_once(':') {
                Some((s, fs)) => (
                    s.to_string(),
                    fs.split(',').map(String::from).collect::<Vec<_>>(),
                ),
                None => (spec.clone(), vec![]),
            };
            let rows = rows_for(&o, &src, &only);
            for r in rows {
                let mut row = Map::new();
                row.insert("file".into(), json!(rel(&src)));
                row.extend(r);
                invalid_input |= row["result"] == "invalid-input";
                all_proved &= row.get("result").and_then(|x| x.as_str()) == Some("proved");
                let line = Value::Object(row.clone()).to_string();
                println!("{line}");
                if let Some(fh) = &mut out
                    && let Err(e) = writeln!(fh, "{line}")
                {
                    eprintln!("writing proof results: {e}");
                    return ExitCode::from(3);
                }
                let k = (
                    row.get("file")
                        .and_then(|x| x.as_str())
                        .unwrap_or("")
                        .to_string(),
                    row.get("function")
                        .and_then(|x| x.as_str())
                        .unwrap_or("")
                        .to_string(),
                );
                collected.insert(k, row);
            }
        }
        if let Some(out) = &self.ledger {
            if let Err(e) = write_ledger(out, &srcs, &collected) {
                eprintln!("{e}");
                return ExitCode::from(1);
            }
        }
        if invalid_input {
            ExitCode::from(3)
        } else if all_proved && !collected.is_empty() {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        }
    }
}

#[cfg(test)]
mod memory_tests {
    use super::{mem_bytes, waits_for};

    #[test]
    fn the_record_imports_the_tactic_after_its_import() {
        for import in [
            "import NoCompiler.ISA.RV64.Typed.Checker.Prog",
            "import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Prog",
        ] {
            let body = format!("-- Generated\n{import}\n\nnamespace R\nend R\n");
            let out = super::with_tactic_import(&body);
            assert!(out.contains(&format!("{import}\nimport NoCompiler.Tactic\n")));
            assert_eq!(out.matches("import NoCompiler.Tactic").count(), 1);
        }
        assert_eq!(super::CHECK_TACTIC, "nocompiler_check");
    }

    #[test]
    fn the_thumb_record_names_its_functions_and_profile() {
        let body = "import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness\nimport NoCompiler.Tactic\n\n\
                    namespace NoCompiler.ISA.Armv7EM.Export.dc\n\
                    def code : Code := ⟨0x200b4#32, #[0x4770#16]⟩\n\
                    def sig_inc : NoCompiler.Typed.Sig := {}\n\
                    def fn_inc : Fn where\n  sig := sig_inc\n\
                    def fn_call_inc : Fn where\n  sig := sig_inc\n\
                    end NoCompiler.ISA.Armv7EM.Export.dc\n";
        let (head, names, args) = super::thumb_module(body, "NoCompiler.ISA.Armv7EM.Export.dc");
        assert_eq!(names, ["inc", "call_inc"]);
        assert_eq!(args, "Profile.base code");
        assert!(head.ends_with(
            "open NoCompiler.ISA.Armv7EM.Export.dc\nopen NoCompiler NoCompiler.ISA.Armv7EM NoCompiler.ISA.Armv7EM.Typed\n\n"
        ));
        let dsp = format!("{body}-- Profile.withDsp\n");
        assert_eq!(super::thumb_module(&dsp, "N").2, "Profile.withDsp code");
    }

    #[test]
    fn more_than_the_machine_has_is_not_waited_for() {
        let gib = 1u64 << 30;
        // the default on the 7.5 GB machine that waited forever
        assert!(!waits_for(mem_bytes("8G"), Some(7 * gib + gib / 2)));
        assert!(waits_for(mem_bytes("3G"), Some(7 * gib + gib / 2)));
        assert!(waits_for(mem_bytes("8G"), Some(8 * gib)));
        // no /proc/meminfo: mem_available is unbounded, so the loop does not run either
        assert!(waits_for(mem_bytes("8G"), None));
    }
}

/// Options of [`prove_file`]; unset fields take `KERNEL_MEM` (4G), `KERNEL_TIMEOUT` (3600 s) and
/// `KERNEL_LOGDIR`.
#[derive(Clone, Debug, Default)]
pub struct SafeProveOptions {
    pub mem: Option<String>,
    pub timeout: Option<u64>,
    pub log_dir: Option<String>,
}

/// `safe prove FILE.s[:fn1,fn2]` as a library call: one unified report per function (an error
/// before any function: one report for `*`).
pub fn prove_file(
    spec: &str,
    opts: &SafeProveOptions,
) -> Vec<nocompiler_proof::report::ProofReport> {
    let o = Opts::resolve(opts.mem.clone(), opts.timeout, opts.log_dir.clone());
    let (src, only) = match spec.split_once(':') {
        Some((s, fs)) => (s.to_owned(), fs.split(',').map(String::from).collect()),
        None => (spec.to_owned(), vec![]),
    };
    rows_for(&o, &src, &only)
        .into_iter()
        .map(|r| row_report(&src, r))
        .collect()
}

/// One `safe prove` row as a unified report: proved only for `result: proved` (the kernel proof
/// with its axiom audit), memory safety of that function under its callees' signatures.
pub fn row_report(src: &str, row: Map<String, Value>) -> nocompiler_proof::report::ProofReport {
    use nocompiler_proof::artifact::Artifact;
    use nocompiler_proof::report::{
        Assumption, AssumptionKind, Guarantees, ProofInfo, ProofReport, Property, Reason, Scope,
        Trust,
    };
    let mut r = ProofReport::new(Property::MemorySafety, Scope::Function);
    let function = row
        .get("function")
        .and_then(Value::as_str)
        .unwrap_or("*")
        .to_owned();
    let result = row
        .get("result")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_owned();
    let axioms: Option<Vec<String>> = row.get("axioms").and_then(Value::as_array).map(|a| {
        a.iter()
            .filter_map(|x| x.as_str().map(str::to_owned))
            .collect()
    });
    r.target = std::fs::read_to_string(src)
        .ok()
        .and_then(|t| crate::target::Target::detect(&t))
        .map(|t| format!("{t:?}").to_lowercase());
    if let Ok(a) = Artifact::read("source", Path::new(src)) {
        r.artifacts.push(a);
    }
    r.details = row;
    let accepted = axioms
        .as_ref()
        .is_some_and(|a| AxiomPolicy::configured().accepts(a));
    if result == "proved" && accepted && function != "*" {
        r.assumptions.push(Assumption {
            name: "callees".into(),
            kind: AssumptionKind::InputPrecondition,
            statement: Some("each callee meets its declared signature".into()),
        });
        r.prove(
            ProofInfo {
                theorem: format!("chk_{}", ident(&function)),
                module: None,
                trust: Trust::of_axioms(axioms.as_deref().unwrap_or_default()),
                axioms: axioms.unwrap_or_default(),
            },
            Guarantees {
                memory_safety: true,
                termination: false,
                functional_refinement: false,
            },
        );
    } else {
        let reason = match result.as_str() {
            "proved" => Reason::AuditFailed,
            "timeout" => Reason::Timeout,
            "out-of-memory" | "heartbeats" => Reason::MemoryLimit,
            "not-proved" => Reason::CheckerIncomplete,
            "lean-error" => Reason::BuildFailed,
            "invalid-input" => Reason::InvalidInput,
            _ => Reason::ToolError,
        };
        let error = r
            .details
            .get("error")
            .and_then(Value::as_str)
            .unwrap_or(&result)
            .to_owned();
        r.fail(reason, error);
    }
    r
}

#[cfg(test)]
mod report_tests {
    use super::*;

    fn row(v: Value) -> Map<String, Value> {
        v.as_object().unwrap().clone()
    }

    #[test]
    fn row_report_is_proved_only_with_an_accepted_audit() {
        let ok = row_report(
            "missing.s",
            row(json!({"function": "f", "result": "proved", "axioms": ["propext"]})),
        );
        assert!(ok.is_proved());
        let j = ok.to_json();
        assert_eq!(j["proof"]["theorem"], "chk_f");
        assert_eq!(j["guarantees"]["memory_safety"], true);
        assert_eq!(j["proof"]["trust"], "kernel");
        // the default native mode (docs/trust.md): the compiler's axioms, reported as such
        let native = row_report(
            "missing.s",
            row(json!({"function": "f", "result": "proved",
                "axioms": ["propext", "chk_f._native.native_decide.ax_1_1"]})),
        );
        assert!(native.is_proved());
        assert_eq!(native.to_json()["proof"]["trust"], "native");
        for (bad, reason) in [
            (
                json!({"function": "f", "result": "proved", "axioms": ["sorryAx"]}),
                "audit-failed",
            ),
            (
                json!({"function": "f", "result": "proved", "axioms": null}),
                "audit-failed",
            ),
            (
                json!({"function": "f", "result": "proved", "axioms": ["Lean.ofReduceBool", "My.ax"]}),
                "audit-failed",
            ),
            (json!({"function": "f", "result": "timeout"}), "timeout"),
            (
                json!({"function": "f", "result": "not-proved"}),
                "checker-incomplete",
            ),
            (
                json!({"function": "*", "result": "invalid-input"}),
                "invalid-input",
            ),
        ] {
            let r = row_report("missing.s", row(bad.clone()));
            assert!(!r.is_proved(), "{bad}");
            assert_eq!(r.to_json()["reason"], reason, "{bad}");
        }
    }
}
