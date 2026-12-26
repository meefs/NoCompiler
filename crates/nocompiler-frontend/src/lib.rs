//! The source frontend of `nocompiler compile` (docs/guides/compile.md): builds C, C++ or Rust
//! for RV64, generates the annotations and contracts, and runs the typed checker (and, with
//! `--prove`, the Lean kernel proof) on the linked code. `compile` is the whole command.

pub use compile::main as compile;

// The rustc adapter encodes layouts; this binary decodes them.
mod a64_arch;
#[allow(dead_code)]
mod abi;
mod arch;
mod build;
mod c_types;
mod chc;
mod clang;
mod closure;
mod compile;
#[allow(dead_code)] // This module also supplies the encoder used by the embedded rustc driver.
mod contract_ir;
mod contracts;
mod failure;
mod flow;
mod heap;
mod llvm;
mod llvm_ir;
mod llvm_loops;
mod llvm_regions;
mod loops;
mod machine;
mod memory;
mod noreturn;
mod scope;
mod source_annotations;
mod target;
mod thumb_arch;
mod thumb_contracts;
use thumb_contracts::*;
mod thumb_data;
mod thumb_layout;

use crate::target::Target;

use nocompiler_logic::integer::checked::{formula::Formula, lin::Names, omega};
use nocompiler_typed::{language::sig, rv64::asm};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type TextMap = BTreeMap<String, String>;

#[derive(clap::Args)]
struct RustArgs {
    /// The Cargo project's manifest.
    #[arg(long, default_value = "Cargo.toml")]
    manifest_path: PathBuf,
    /// The package of the binary, in a workspace (passed to Cargo).
    #[arg(long)]
    package: Option<String>,
    /// Features to enable, comma separated (passed to Cargo).
    #[arg(long, value_delimiter = ',')]
    features: Vec<String>,
    /// Passed to Cargo.
    #[arg(long)]
    no_default_features: bool,
    /// Passed to Cargo.
    #[arg(long)]
    all_features: bool,
    /// Passed to Cargo.
    #[arg(long)]
    locked: bool,
    /// The Cargo profile of the checked build.
    #[arg(long, default_value = "release")]
    profile: String,
    /// Report MIR candidates without using them to generate annotations.
    #[arg(long)]
    no_mir_hints: bool,
    /// Generate additional candidates from optimized LLVM IR and post-allocation Machine IR.
    #[arg(long)]
    llvm_hints: bool,
    /// The Cargo binary target that contains the functions.
    #[arg(long)]
    bin: String,
}

#[derive(clap::Args)]
struct Args {
    /// Propose `0 <= field <= capacity` invariants for struct referents and keep those
    /// the checked mutable borrows preserve.
    #[arg(long)]
    infer_type_invariants: bool,
    /// The DWARF symbolizer for the source trace in the report.
    #[arg(long, default_value = "llvm-symbolizer")]
    symbolizer: PathBuf,
    /// Build without debug information and leave the source trace out of the report.
    #[arg(long)]
    no_source_trace: bool,
    /// Declared type invariants, a JSON map from a type to its length fields.
    #[arg(long)]
    invariants: Option<PathBuf>,
    /// Assumed contracts for linked allocator symbols, as JSON.
    #[arg(long)]
    allocator_contracts: Option<PathBuf>,
    /// Assumed stack budget of the global allocator.
    #[arg(long, default_value_t = 4096)]
    global_allocator_stack: u64,
    /// Assumed contracts for linked functions outside the checked code, one
    /// `#: extern fn NAME ...` line each, such as a C library's `memcpy`.
    #[arg(long)]
    extern_contracts: Option<PathBuf>,
    /// A function the unit defines that the deployed image binds elsewhere (a weak definition
    /// a strong one overrides): neither checked nor assumed here, so a call of it needs an
    /// `--extern-contracts` contract (the strong definition's), else it is rejected [call-sig].
    #[arg(long, value_name = "SYMBOL")]
    opaque: Vec<String>,
    /// Assumed stack budget of a linked callee the compiler marks `noreturn`.
    #[arg(long, default_value_t = 4096)]
    noreturn_stack: u64,
    /// Accept a proof that assumes external contracts (`proved_assuming`) as a success.
    #[arg(long)]
    allow_assumptions: bool,
    /// Thumb: a callee rejected for a reason of its own keeps that verdict, and its generated
    /// contract becomes an assumed contract of its callers, which are checked again against it
    /// (to a fixpoint). Their verdicts then assume it (`assumed_rejected_callees`).
    #[arg(long)]
    assume_rejected_callees: bool,
    /// Require a matching reviewed contract for every requested function.
    #[arg(long)]
    entry_contracts: Option<PathBuf>,
    /// Require an existing deployment ELF to match the bytes given to the checker.
    #[arg(long)]
    deployment_elf: Option<PathBuf>,
    /// Generate no loop invariants (the signature-only baseline).
    #[arg(long)]
    no_infer_loops: bool,
    /// Use a Z3-compatible executable for bounded Horn reachability refinement.
    #[arg(long)]
    chc_solver: Option<PathBuf>,
    /// A function to check: a C name, or a Rust path or compiled instance. Repeat for several.
    #[arg(long, required = true)]
    function: Vec<String>,
    /// The artifact directory, which must not exist (default: a new temporary directory).
    #[arg(long)]
    artifacts: Option<PathBuf>,
    /// The typed checker (default: `nocompiler-typed` next to this binary).
    #[arg(long)]
    checker: Option<PathBuf>,
    /// The Lean project for the proof (default: the checkout's or the installed one).
    #[arg(long)]
    lean_dir: Option<PathBuf>,
}

fn metadata(dir: &Path) -> Result<(TextMap, BTreeMap<String, contracts::Layout>)> {
    let mut targets = TextMap::new();
    let mut layouts = BTreeMap::new();
    for line in fs::read_to_string(dir.join("abi.tsv"))?.lines() {
        let row: Vec<_> = line.split('\t').collect();
        let [name, symbol, layout @ ..] = row.as_slice() else {
            return Err("malformed ABI record".into());
        };
        let layout = abi::Layout::decode(layout).ok_or("malformed ABI record")?;
        targets.insert((*name).into(), (*symbol).into());
        if layouts.insert((*symbol).into(), layout).is_some() {
            return Err(
                "compiler capture did not uniquely identify the requested functions".into(),
            );
        }
    }
    Ok((targets, layouts))
}
type Unsupported = BTreeMap<String, (abi::Unsupported, String)>;

/// A rejection only because of a callee (rejected, or without a contract further down, or a
/// cycle), as opposed to one of the function's own.
fn rejected_for_callee(item: &Value) -> bool {
    let msg = item["error"]["msg"]
        .as_str()
        .or_else(|| item["error"]["message"].as_str())
        .unwrap_or_default();
    msg.starts_with("callee ")
        && (msg.ends_with(" is rejected")
            || msg.ends_with(" is in a call cycle or calls a function without a contract"))
}

/// A generated `#: fn NAME ...` contract as the assumed `#: extern fn NAME ...` (a partial one as
/// `#: partial extern fn`, the form the Thumb frontend reads for partial callees).
fn assumed_contract(signature: &str) -> String {
    let rest = signature.strip_prefix("#: fn ").unwrap_or(signature);
    let words: Vec<&str> = rest.split(' ').collect();
    if words.contains(&"partial") {
        let kept: Vec<&str> = words.into_iter().filter(|w| *w != "partial").collect();
        format!("#: partial extern fn {}", kept.join(" "))
    } else {
        format!("#: extern fn {rest}")
    }
}

/// `#: extern fn NAME ... stack N` lines (or `#: partial extern fn`, a callee that may run
/// forever, e.g. one that never returns: `where false` on exit), by name, with the stack budget.
fn extern_contracts(text: &str) -> Result<BTreeMap<String, (String, i128)>> {
    let mut contracts = BTreeMap::new();
    for line in text
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with("//"))
    {
        let rest = line
            .strip_prefix("#: extern fn ")
            .or_else(|| line.strip_prefix("#: partial extern fn "))
            .ok_or_else(|| format!("expected `#: extern fn`: {line}"))?;
        let name = rest
            .split_whitespace()
            .next()
            .unwrap_or_default()
            .to_owned();
        let words: Vec<_> = line.split_whitespace().collect();
        let stack = words
            .windows(2)
            .find(|pair| pair[0] == "stack")
            .and_then(|pair| pair[1].parse().ok())
            .ok_or_else(|| format!("extern contract for {name} needs a `stack N` clause"))?;
        if contracts
            .insert(name.clone(), (format!("{line}\n"), stack))
            .is_some()
        {
            return Err(format!("two extern contracts for {name}").into());
        }
    }
    Ok(contracts)
}

/// Rows of `path \t code \t message` from the rustc adapter.
fn unsupported_records(path: &Path) -> Result<Unsupported> {
    fs::read_to_string(path)?
        .lines()
        .map(|line| {
            let mut row = line.splitn(3, '\t');
            let (Some(name), Some(code), Some(message)) = (row.next(), row.next(), row.next())
            else {
                return Err("malformed unsupported-function record".into());
            };
            let kind = abi::Unsupported::parse(code).ok_or("unknown unsupported-function code")?;
            Ok((name.to_owned(), (kind, message.to_owned())))
        })
        .collect()
}

fn tsv(path: &Path) -> Result<Vec<(String, String)>> {
    fs::read_to_string(path)?
        .lines()
        .map(|line| {
            let (a, b) = line.split_once('\t').ok_or("malformed compiler capture")?;
            Ok((a.into(), b.into()))
        })
        .collect()
}
fn callees(path: &Path) -> Result<BTreeMap<String, Vec<String>>> {
    let mut groups = BTreeMap::<String, Vec<String>>::new();
    for (caller, callee) in tsv(path)? {
        groups.entry(caller).or_default().push(callee);
    }
    Ok(groups)
}

fn directive<'a>(line: &'a str, name: &str) -> Option<&'a str> {
    let rest = line.trim().strip_prefix(name)?;
    rest.starts_with(char::is_whitespace).then(|| rest.trim())
}
fn symbol_kind(line: &str) -> Option<(&str, &str)> {
    let (symbol, kind) = directive(line, ".type")?.split_once(',')?;
    Some((symbol.trim(), kind.trim()))
}
fn select(source: &str, selected: &BTreeSet<String>, target: Target) -> (String, BTreeSet<String>) {
    let mut body = String::new();
    let mut found = BTreeSet::new();
    let mut keep = true;
    let mut debug = false;
    for line in source.split_inclusive('\n') {
        if let Some(section) = directive(line, ".section") {
            debug = section.starts_with(".debug") || section.starts_with("\".debug");
        } else if matches!(line.trim(), ".text" | ".data" | ".bss") {
            debug = false;
        }
        if debug {
            continue;
        }
        if target == Target::Aarch64 && directive(line, ".loc").is_some() {
            continue;
        }
        if let Some((name, kind)) = symbol_kind(line)
            && target.is_function_symbol_kind(kind)
        {
            keep = selected.contains(name);
            if keep {
                found.insert(name.into());
            }
        }
        if keep {
            body.push_str(line)
        }
        if directive(line, ".size").is_some() {
            keep = true;
        }
    }
    (body, found)
}
/// Code spans larger than this are laid out again with the checked functions and their
/// direct callees together.
const COMPACT_SPAN: u64 = 16 * 1024;

/// The selected functions and their direct callees, if they lie far apart in the image.
fn compact_order(image: &build::Build, targets: &TextMap, target: Target) -> Option<Vec<String>> {
    let global: BTreeSet<_> = image
        .assembly
        .lines()
        .filter_map(|line| directive(line, ".globl").or_else(|| directive(line, ".weak")))
        .collect();
    let selected: BTreeSet<_> = targets
        .values()
        .filter(|name| image.symbols.contains_key(*name) && global.contains(name.as_str()))
        .cloned()
        .collect();
    let (body, _) = select(&image.assembly, &selected, target);
    let program = arch::Program::parse_all(&body, target)?;
    // Callees come first: the word after a checked function, where a last call to a
    // function that never returns would return to, must lie outside its callees.
    let mut order: Vec<String> = vec![];
    for (callee, _) in program.all_calls() {
        if image.symbols.contains_key(callee)
            && !selected.contains(callee)
            && !order.iter().any(|n| n == callee)
        {
            order.push(callee.to_owned());
        }
    }
    order.extend(targets.values().filter(|n| selected.contains(*n)).cloned());
    let ranges: Vec<_> = order.iter().map(|name| image.symbols[name]).collect();
    let start = ranges.iter().map(|&(address, _)| address).min()?;
    let end = ranges.iter().map(|&(address, size)| address + size).max()?;
    (end - start > COMPACT_SPAN).then_some(order)
}

/// The typed checker's command line: `nocompiler-typed`, or `nocompiler safe`, which is the
/// same command line in the `nocompiler` binary.
struct Checker {
    program: PathBuf,
    prefix: Option<&'static str>,
}
impl Checker {
    fn command(&self) -> Command {
        let mut command = Command::new(&self.program);
        command.args(self.prefix);
        command
    }
}

/// Each invocation owns its ledger path, even if it exits without writing one.
fn checker_attempt(
    command: &mut Command,
    dir: &Path,
    prove: bool,
) -> Result<(std::process::Output, tempfile::TempDir)> {
    let attempt = tempfile::tempdir_in(dir)?;
    if prove {
        command
            .arg("--export-lean")
            .arg(attempt.path().join("Proof.lean"));
    }
    let output = command
        .arg("--ledger")
        .arg(attempt.path().join("ledger.json"))
        .output()?;
    Ok((output, attempt))
}

fn checker_lean_id(name: &str) -> String {
    name.chars()
        .map(|c| {
            if c.is_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

fn sanitize_rust_path_id(path: &str) -> String {
    let mut out = String::new();
    let mut prev_underscore = false;
    for ch in path.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch);
            prev_underscore = false;
        } else if !prev_underscore && !out.is_empty() {
            out.push('_');
            prev_underscore = true;
        }
    }
    while out.ends_with('_') {
        out.pop();
    }
    if out.is_empty() { "fn".to_owned() } else { out }
}

/// Map checker-generated mangled theorem identifiers (`meets_<mangled>`) to readable theorem
/// identifiers derived from the requested Rust paths (`meets_<path>`), ensuring uniqueness.
fn theorem_renames(targets: &TextMap) -> BTreeMap<String, String> {
    let mut used: BTreeSet<String> = targets
        .iter()
        .filter(|(path, symbol)| path == symbol)
        .map(|(_, symbol)| checker_lean_id(symbol))
        .collect();
    let mut renames = BTreeMap::new();
    for (path, symbol) in targets {
        if path == symbol {
            continue;
        }
        let mangled = checker_lean_id(symbol);
        let base = sanitize_rust_path_id(path);
        let mut readable = base.clone();
        let mut suffix = 2usize;
        while !used.insert(readable.clone()) {
            readable = format!("{base}_{suffix}");
            suffix += 1;
        }
        if mangled != readable {
            renames.insert(format!("meets_{mangled}"), format!("meets_{readable}"));
        }
    }
    renames
}

/// Replace exact Lean identifiers (bounded by non-identifier characters) in `text`.
fn replace_lean_idents(text: &str, renames: &BTreeMap<String, String>) -> String {
    if renames.is_empty() {
        return text.to_owned();
    }
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut result = text.to_owned();
    for (old, new) in renames {
        let mut out = String::with_capacity(result.len());
        let bytes = result.as_bytes();
        let mut pos = 0;
        while let Some(rel) = result[pos..].find(old.as_str()) {
            let start = pos + rel;
            let end = start + old.len();
            let before_ok = start == 0 || !is_ident(bytes[start - 1]);
            let after_ok = end == bytes.len() || !is_ident(bytes[end]);
            out.push_str(&result[pos..start]);
            if before_ok && after_ok {
                out.push_str(new);
            } else {
                out.push_str(old);
            }
            pos = end;
        }
        out.push_str(&result[pos..]);
        result = out;
    }
    result
}

fn retain_checker_artifacts(
    attempt: &Path,
    dir: &Path,
    report: &mut Value,
    renames: &BTreeMap<String, String>,
) -> Result<()> {
    for function in report["functions"].as_array_mut().into_iter().flatten() {
        if let Some(module) = function.pointer_mut("/evidence/lean_module")
            && let Some(path) = module.as_str().map(Path::new)
            && path.parent() == Some(attempt)
            && let Some(name) = path.file_name()
        {
            *module = json!(dir.join(name));
        }
        if !renames.is_empty()
            && let Some(theorem) = function.pointer_mut("/evidence/theorem")
            && let Some(text) = theorem.as_str()
        {
            *theorem = json!(replace_lean_idents(text, renames));
        }
    }
    for filename in ["Proof.lean", "Proof.lean.certs.lean"] {
        let path = attempt.join(filename);
        if path.is_file() {
            let dest = dir.join(filename);
            if renames.is_empty() {
                fs::rename(path, dest)?;
            } else {
                let contents = fs::read_to_string(&path)?;
                fs::write(dest, replace_lean_idents(&contents, renames))?;
                fs::remove_file(path)?;
            }
        }
    }
    write_json(&dir.join("ledger.json"), report)
}

impl Args {
    /// `--checker`, `$NOCOMPILER_TYPED`, `nocompiler-typed` next to this binary, or
    /// `nocompiler safe` when invoked through the unified CLI or only that binary is installed.
    fn checker(&self) -> Checker {
        if let Some(program) = self
            .checker
            .clone()
            .or_else(|| std::env::var_os("NOCOMPILER_TYPED").map(PathBuf::from))
        {
            return Checker {
                program,
                prefix: None,
            };
        }
        let exe = std::env::current_exe().unwrap_or_default();
        let typed = exe.with_file_name(format!("nocompiler-typed{}", std::env::consts::EXE_SUFFIX));
        let cli = exe.with_file_name(format!("nocompiler{}", std::env::consts::EXE_SUFFIX));
        if exe == cli || (!typed.is_file() && cli.is_file()) {
            return Checker {
                program: cli,
                prefix: Some("safe"),
            };
        }
        Checker {
            program: typed,
            prefix: None,
        }
    }
}

type Annotations = BTreeMap<String, BTreeMap<usize, String>>;

/// Thumb functions that may run forever get `partial` (Lean `MeetsFP`: every step is safe,
/// termination is not claimed): those the compiler marks `noreturn` (which also get
/// `ensures false`: no run returns), those with a loop the compiler found no measure for,
/// and callers of `partial` functions (a total function cannot call a `partial` one).
fn thumb_partial(
    signatures: &TextMap,
    annotations: &Annotations,
    noreturn: &BTreeSet<String>,
    external: &BTreeMap<String, String>,
    calls: impl Fn(&str) -> Vec<String>,
) -> TextMap {
    let measureless = |name: &str| {
        annotations.get(name).is_some_and(|points| {
            points
                .values()
                .any(|line| line.trim_start().starts_with("#: inv") && !line.contains("decreases"))
        })
    };
    let external_partial = |name: &str| {
        external.get(name).is_some_and(|text| {
            text.lines().any(|line| {
                let words: Vec<_> = line.split_whitespace().collect();
                words.first() == Some(&"#:")
                    && words.iter().position(|w| *w == "fn").is_some_and(|at| {
                        words[1..at].contains(&"partial") && words.get(at + 1) == Some(&name)
                    })
            })
        })
    };
    let mut partial: BTreeSet<&str> = signatures
        .keys()
        .map(String::as_str)
        .filter(|name| noreturn.contains(*name) || measureless(name))
        .collect();
    loop {
        let more: Vec<&str> = signatures
            .keys()
            .map(String::as_str)
            .filter(|name| !partial.contains(name))
            .filter(|name| {
                calls(name)
                    .iter()
                    .any(|callee| partial.contains(callee.as_str()) || external_partial(callee))
            })
            .collect();
        if more.is_empty() {
            break;
        }
        partial.extend(more);
    }
    signatures
        .iter()
        .map(|(name, sig)| {
            let mut sig = sig.clone();
            if partial.contains(name.as_str()) {
                sig.push_str(" partial");
                if noreturn.contains(name) {
                    sig.push_str(" ensures false");
                }
            }
            (name.clone(), sig)
        })
        .collect()
}

/// Contracts and loop annotations generated under one set of type invariants.
struct Generated {
    signatures: TextMap,
    llvm_fallbacks: TextMap,
    annotations: Annotations,
    baseline_annotations: Annotations,
    source_contracts: BTreeMap<String, Value>,
}

/// Houdini over candidate type invariants: check the selection with the declared and
/// candidate invariants, drop the candidates of every type that a function fails to
/// preserve on return, and repeat until no candidate is refuted. Returns the rules to
/// use and a report of each invariant's source and the functions that preserve it.
#[allow(clippy::too_many_arguments)]
fn refine_invariants(
    declared: &contracts::Rules,
    mut candidates: contracts::Rules,
    generate: &dyn Fn(&contracts::Rules) -> Result<Generated>,
    assemble: &dyn Fn(&TextMap, &Annotations) -> String,
    layouts: &BTreeMap<String, contracts::Layout>,
    selected: &BTreeSet<String>,
    dir: &Path,
    checker: &Checker,
    image: &Path,
    lean_dir: &Path,
    target: Target,
) -> Result<(contracts::Rules, Value)> {
    const ROUNDS: usize = 6;
    let mut refuted = BTreeMap::<String, String>::new();
    let mut statuses = BTreeMap::new();
    for _ in 0..ROUNDS {
        if candidates.is_empty() {
            break;
        }
        let mut rules = declared.clone();
        rules.extend(candidates.clone());
        let generated = generate(&rules)?;
        let source = dir.join("invariants.s");
        fs::write(
            &source,
            assemble(&generated.signatures, &generated.annotations),
        )?;
        let mut command = checker.command();
        command.arg("check").arg(&source);
        if target != Target::Riscv64 {
            command.args(["--target", target.as_str()]);
        }
        if target.requires_image_for_ledger() {
            command.arg("--image").arg(image);
            command.arg("--lean-dir").arg(lean_dir);
        }
        let (output, attempt) = checker_attempt(
            command.stdout(Stdio::null()).stderr(Stdio::piped()),
            dir,
            false,
        )?;
        let ledger = attempt.path().join("ledger.json");
        let stderr_text = String::from_utf8_lossy(&output.stderr);
        if target == Target::Thumb
            && output.status.code() == Some(1)
            && !ledger.is_file()
            && let Some((synthesized, _)) = parse_thumb_rejection(&stderr_text, &source)
        {
            write_json(&ledger, &synthesized)?;
        }
        if !matches!(output.status.code(), Some(0 | 1)) || !ledger.is_file() {
            return Err(format!(
                "checker failed during invariant refinement ({}): {}",
                output.status,
                stderr_text.trim()
            )
            .into());
        }
        let text = fs::read_to_string(&ledger)?;
        fs::rename(ledger, dir.join("invariants-ledger.json"))?;
        let report: Value = serde_json::from_str(&text)?;
        let mut dropped = false;
        statuses.clear();
        for item in report["functions"].as_array().into_iter().flatten() {
            let Some(name) = item["name"].as_str() else {
                continue;
            };
            let status = item["status"]
                .as_str()
                .unwrap_or("checker_error")
                .to_owned();
            statuses.insert(name.to_owned(), status.clone());
            let rule = item["error"]["rule"].as_str().unwrap_or_default();
            // A failed return obligation may be a candidate's exit bound.
            if status == "rejected"
                && matches!(rule, "ret-out" | "ret-borrow")
                && let Some(layout) = layouts.get(name)
            {
                for ty in contracts::mutable_types(layout) {
                    if candidates.remove(&ty).is_some() {
                        refuted.insert(ty, format!("{name}: {rule}"));
                        dropped = true;
                    }
                }
            }
        }
        if !dropped {
            break;
        }
    }
    let mut rules = declared.clone();
    rules.extend(candidates.clone());
    let mut report = serde_json::Map::new();
    for (ty, fields) in &rules {
        let users: Vec<_> = selected
            .iter()
            .filter(|name| {
                layouts[*name].args.iter().any(|arg| {
                    matches!(arg, abi::Arg::Ref { aggregate: Some(a), .. } if a.type_path == *ty)
                })
            })
            .collect();
        let preserved_by: Vec<_> = users
            .iter()
            .filter(|name| contracts::mutable_types(&layouts[**name]).contains(ty))
            .filter(|name| matches!(statuses.get(**name).map(String::as_str), Some("checked")))
            .collect();
        report.insert(
            ty.clone(),
            json!({
                "fields": fields,
                "source": if declared.contains_key(ty) { "declared" } else { "candidate" },
                "required_by": users,
                "preserved_by": preserved_by,
                // An entry requirement for callers outside the selection, such as constructors.
                "assumption": "callers establish it on entry",
            }),
        );
    }
    for (ty, reason) in refuted {
        report.insert(ty, json!({"source": "candidate", "refuted": reason}));
    }
    Ok((rules, Value::Object(report)))
}

fn parse(source: &str) -> Result<asm::Program> {
    asm::parse(source).map_err(|err| format!("assembly line {}: {}", err.line, err.msg).into())
}
fn write_json(path: &Path, value: &Value) -> Result<()> {
    fs::write(path, format!("{}\n", serde_json::to_string_pretty(value)?))?;
    Ok(())
}

fn elf_digest(path: &Path) -> Result<String> {
    use std::io;
    let mut digest = Sha256::new();
    io::copy(&mut fs::File::open(path)?, &mut digest)?;
    Ok(format!("{:x}", digest.finalize()))
}

fn arithmetic_entry_status(
    surface: &nocompiler_typed::language::syntax::SSig,
    line: usize,
    target: Target,
) -> Result<&'static str> {
    let signature = sig::resolve_for(
        surface,
        line,
        &mut Names::default(),
        &sig::Scope::new(),
        target.typed_target(),
    )?;
    Ok(match omega::prove(&signature.pre, &Formula::False) {
        omega::Verdict::Proved => "contradictory",
        omega::Verdict::Refuted => "satisfiable",
        omega::Verdict::Unknown => "unknown",
    })
}

enum Frontend {
    Rust(RustArgs),
    Clang(clang::ClangArgs),
}

/// How a run goes: `prove` adds the Lean kernel proof.
#[derive(Clone, Copy)]
struct Mode {
    prove: bool,
}

/// Whether a per-function status comes from the checker's ledger, which the checker
/// also printed, rather than from the frontend before the checker ran.
fn reached_checker(status: &str) -> bool {
    !matches!(
        status,
        "entry_contract_mismatch"
            | "not_checked"
            | "contradictory_entry_contract"
            | "unsupported"
            | "missing_linked_symbol"
            | "checker_error"
    )
}

fn run(frontend: &Frontend, args: &Args, dir: &Path, mode: Mode, target: Target) -> Result<u8> {
    let reviewed: Option<TextMap> = args
        .entry_contracts
        .as_ref()
        .map(|path| -> Result<_> { Ok(serde_json::from_slice(&fs::read(path)?)?) })
        .transpose()?;
    if let Some(reviewed) = &reviewed {
        let missing: Vec<_> = args
            .function
            .iter()
            .filter(|name| !reviewed.contains_key(*name))
            .collect();
        let unexpected: Vec<_> = reviewed
            .keys()
            .filter(|name| !args.function.contains(name))
            .collect();
        if !missing.is_empty() || !unexpected.is_empty() {
            return Err(format!("reviewed entry contracts must cover exactly the requested functions (missing: {missing:?}; unexpected: {unexpected:?})").into());
        }
    }
    let build_started = std::time::Instant::now();
    let mut source_requirements = BTreeMap::new();
    let (mut image, targets, mut layouts, mir, mut unsupported, frontend_report, no_mir_hints) =
        match frontend {
            Frontend::Rust(rust) => {
                let mut image = build::compile(
                    rust,
                    !args.no_source_trace,
                    &args.function,
                    dir,
                    None,
                    target,
                )?;
                let (targets, layouts) = metadata(dir)?;
                if let Some(order) = compact_order(&image, &targets, target) {
                    // The proof image is the contiguous code from the first to the last
                    // checked or assumed function, so place them next to each other.
                    let path = dir.join("symbol-order.txt");
                    fs::write(&path, order.join("\n") + "\n")?;
                    image = build::compile(
                        rust,
                        !args.no_source_trace,
                        &args.function,
                        dir,
                        Some(&path),
                        target,
                    )?;
                }
                let mir = contract_ir::Summary::decode(&fs::read_to_string(
                    dir.join("mir-contracts.tsv"),
                )?)
                .ok_or("malformed MIR contract record")?;
                let unsupported = unsupported_records(&dir.join("unsupported.tsv"))?;
                let report = json!({
                    "frontend":"rust", "target":image.target_triple, "profile":rust.profile,
                    "rustc_flags":build::flags(target, !args.no_source_trace),
                    "cargo":{"artifacts_file":"cargo-build.json","package":rust.package,"binary":rust.bin,
                             "features":rust.features,"default_features":!rust.no_default_features,
                             "all_features":rust.all_features,"locked":rust.locked},
                    "rust_toolchain":build::TOOLCHAIN,"rustc_version":image.version,
                    "llvm_hints":rust.llvm_hints,
                    "mir_inlined_callees":callees(&dir.join("inlined.tsv"))?,
                    "mir_direct_callees":callees(&dir.join("mir-calls.tsv"))?,
                });
                (
                    image,
                    targets,
                    layouts,
                    mir,
                    unsupported,
                    report,
                    rust.no_mir_hints,
                )
            }
            Frontend::Clang(clang) => {
                let image = clang::compile(clang, !args.no_source_trace, dir, target)?;
                let struct_parameters = c_types::struct_parameters(&image.image, target);
                let signed_word = abi::Int::signed_word(target);
                let unsigned_word = abi::Int::unsigned_word(target);
                let mut targets = TextMap::new();
                let mut layouts = BTreeMap::new();
                let mut unsupported = Unsupported::new();
                for name in &args.function {
                    if let Some(layout) = image.llvm_hints.entry_layouts.get(name) {
                        targets.insert(name.clone(), name.clone());
                        let mut layout = layout.clone();
                        // A pointer to a complete struct names an object of that type.
                        if let Some(params) = struct_parameters
                            .get(name)
                            .map(|p| source_parameters(&image.llvm_hints, name, p))
                        {
                            for (index, arg) in layout.args.iter_mut().enumerate() {
                                if *arg == abi::Arg::Int(signed_word)
                                    && let Some(Some(word @ abi::Arg::Int(_))) = params.get(index)
                                {
                                    *arg = word.clone();
                                    continue;
                                }
                                if *arg == abi::Arg::Ptr
                                    && let Some(Some(borrow @ abi::Arg::Ref { .. })) =
                                        params.get(index)
                                {
                                    let mut borrow = borrow.clone();
                                    if let abi::Arg::Ref { permission, .. } = &mut borrow
                                        && image
                                            .llvm_hints
                                            .read_only
                                            .get(name)
                                            .is_some_and(|set| set.contains(&index))
                                    {
                                        *permission = abi::Permission::ReadOnly;
                                    }
                                    *arg = borrow;
                                }
                            }
                        }
                        if let Some(texts) = image.annotations.get(name) {
                            let params = image
                                .llvm_hints
                                .parameter_names
                                .get(name)
                                .cloned()
                                .unwrap_or_default();
                            let requirements = source_annotations::parse(texts, &params);
                            // A byte count in a borrow is a nonnegative machine word.
                            for borrow in requirements.borrows.values() {
                                for input in borrow.bytes.terms.keys() {
                                    if let contract_ir::Input::Value(index) = *input
                                        && layout.args.get(index).is_some_and(|a| a.int().is_some())
                                    {
                                        layout.args[index] = abi::Arg::Int(unsigned_word);
                                    }
                                }
                            }
                            source_requirements.insert(name.clone(), requirements);
                        }
                        if let Some(regions) = image.llvm_hints.loop_regions.get(name) {
                            for region in regions.values() {
                                // The generated entry contract describes this register
                                // as a nonnegative machine count.
                                layout.args[region.count_argument] = abi::Arg::Int(unsigned_word);
                            }
                        }
                        layouts.insert(name.clone(), layout);
                    } else {
                        let kind = if image.llvm_hints.defined.contains(name) {
                            abi::Unsupported::Argument
                        } else {
                            abi::Unsupported::NotFound
                        };
                        let isa = target.display_name();
                        let reason = match image.llvm_hints.layout_unsupported.get(name) {
                            Some(reason) => format!("unsupported {isa} entry ABI: {reason}"),
                            None => {
                                format!(
                                    "no LLVM definition with a supported {isa} integer/pointer ABI"
                                )
                            }
                        };
                        unsupported.insert(name.clone(), (kind, reason));
                    }
                }
                let report = json!({
                    "frontend":"clang", "target":image.target_triple, "clang_version":image.version,
                    "source":clang.source, "llvm_ir_file":"clang.ll", "llvm_hints":true,
                });
                (
                    image,
                    targets,
                    layouts,
                    Default::default(),
                    unsupported,
                    report,
                    true,
                )
            }
        };
    let build_ms = build_started.elapsed().as_millis();
    let elf_sha256 = elf_digest(&image.image)?;
    if let Some(path) = &args.deployment_elf
        && elf_digest(path)? != elf_sha256
    {
        return Err(format!(
            "deployment ELF differs from the proof input: {}",
            path.display()
        )
        .into());
    }
    if targets.keys().any(|key| unsupported.contains_key(key))
        || targets.len() + unsupported.len() != args.function.len()
        || args
            .function
            .iter()
            .any(|name| !targets.contains_key(name) && !unsupported.contains_key(name))
    {
        return Err("compiler capture did not uniquely identify the requested functions".into());
    }
    let trace = if args.no_source_trace {
        json!({})
    } else {
        build::trace(
            &args.symbolizer,
            &image.image,
            &image.symbols,
            &targets,
            target,
        )?
    };
    let global: BTreeSet<_> = image
        .assembly
        .lines()
        .filter_map(|line| directive(line, ".globl").or_else(|| directive(line, ".weak")))
        .collect();
    let mut selected: BTreeSet<_> = targets
        .values()
        .filter(|name| image.symbols.contains_key(*name) && global.contains(name.as_str()))
        .cloned()
        .collect();
    let (mut body, found) = select(&image.assembly, &selected, target);
    if found != selected {
        return Err(format!(
            "no assembly body for {}",
            selected
                .difference(&found)
                .cloned()
                .collect::<Vec<_>>()
                .join(", ")
        )
        .into());
    }
    if target == Target::Thumb {
        // `thumb::parse` rejects the whole file on any unsupported instruction (such as `umull`
        // or predicated `IT`-block mnemonics). Filter out unparseable selected functions here so
        // sibling functions in the same run are still analyzed and checked.
        let mut unparseable = BTreeMap::new();
        for sym in selected.clone() {
            let single = BTreeSet::from([sym.clone()]);
            let (snippet, _) = select(&image.assembly, &single, target);
            if let Err(err) = nocompiler_typed::thumb::parse::parse(&snippet) {
                unparseable.insert(sym, err.msg);
            }
        }
        if !unparseable.is_empty() {
            for (path, sym) in &targets {
                if let Some(msg) = unparseable.get(sym) {
                    unsupported.insert(path.clone(), (abi::Unsupported::Instruction, msg.clone()));
                }
            }
            selected.retain(|sym| !unparseable.contains_key(sym));
            let (filtered, _) = select(&image.assembly, &selected, target);
            body = filtered;
        }
    }
    let mut funcs = arch::Program::parse_selected(&body, &selected, target);
    let declared_externs = match &args.extern_contracts {
        Some(path) => extern_contracts(&fs::read_to_string(path)?)?,
        None => BTreeMap::new(),
    };
    // Dependency callees without a contract are checked with the selection.
    let closure = closure::close(
        &funcs,
        |name| {
            selected.contains(name)
                || declared_externs.contains_key(name)
                || args.opaque.iter().any(|o| o == name)
                || heap::operation(name).is_some()
                || image.noreturn.contains(name)
        },
        &image.symbols,
        &image.dependencies,
        target,
    );
    let mut closure = closure;
    if !closure.callees.is_empty() {
        selected.extend(closure.callees.iter().map(|(symbol, _)| symbol.clone()));
        layouts.extend(closure.layouts.clone());
        body.push_str(&closure.assembly);
        funcs = arch::Program::parse_selected(&body, &selected, target);
    }
    // Callees in the same LLVM module with a supported layout are checked too.
    if matches!(frontend, Frontend::Clang(_)) {
        let struct_parameters = c_types::struct_parameters(&image.image, target);
        let signed_word = abi::Int::signed_word(target);
        for _ in 0..64 {
            let mut next = BTreeSet::new();
            // With the callees a `blx` may reach (`thumb_data::indirect`).
            let indirect: Vec<&str> = selected
                .iter()
                .filter_map(|caller| image.indirect.get(caller))
                .flatten()
                .map(String::as_str)
                .collect();
            let calls = funcs.all_calls();
            for callee in calls.iter().map(|(callee, _)| *callee).chain(indirect) {
                // A `noreturn` callee is assumed, except on Thumb, where one defined in the
                // module is checked as a `partial … ensures false` function.
                if selected.contains(callee)
                    || declared_externs.contains_key(callee)
                    || args.opaque.iter().any(|o| o == callee)
                    || (image.noreturn.contains(callee) && target != Target::Thumb)
                    || heap::operation(callee).is_some()
                    || !image.llvm_hints.defined.contains(callee)
                {
                    continue;
                }
                let parse_error = (target == Target::Thumb)
                    .then(|| {
                        let single = BTreeSet::from([callee.to_owned()]);
                        let (snippet, _) = select(&image.assembly, &single, target);
                        nocompiler_typed::thumb::parse::parse(&snippet).err()
                    })
                    .flatten();
                let reason = if let Some(error) = parse_error {
                    // As for the selection: a callee outside the Thumb parser's profile is not
                    // checked, so its callers are rejected [call-sig] rather than the whole run.
                    Some(format!("outside the Thumb-2 profile: {}", error.msg))
                } else if !global.contains(callee) && target != Target::Thumb {
                    // On Thumb an internal callee is checked against the contract of its final
                    // IR signature (after LLVM's interprocedural rewrites); a mismatch rejects
                    // the callee or its caller, never accepts one.
                    Some("internal linkage: LLVM may specialize its calling convention".to_owned())
                } else if !image.symbols.contains_key(callee) {
                    Some("not in the linked image".to_owned())
                } else if let Some(reason) = image.llvm_hints.layout_unsupported.get(callee) {
                    Some(reason.clone())
                } else if !image.llvm_hints.entry_layouts.contains_key(callee) {
                    Some(format!(
                        "no supported {} integer/pointer entry layout",
                        target.display_name()
                    ))
                } else {
                    None
                };
                match reason {
                    Some(reason) => {
                        closure.unsupported.insert(callee.to_owned(), reason);
                    }
                    None => {
                        next.insert(callee.to_owned());
                    }
                }
            }
            if next.is_empty() {
                break;
            }
            for callee in next {
                let mut layout = image.llvm_hints.entry_layouts[&callee].clone();
                // Unsigned word parameters by their C type, as for the selection.
                if let Some(params) = struct_parameters
                    .get(&callee)
                    .map(|p| source_parameters(&image.llvm_hints, &callee, p))
                {
                    for (arg, param) in layout.args.iter_mut().zip(params.iter()) {
                        if *arg == abi::Arg::Int(signed_word)
                            && let Some(word @ abi::Arg::Int(_)) = param
                        {
                            *arg = word.clone();
                        }
                    }
                }
                layouts.insert(callee.clone(), layout);
                closure.callees.push((callee.clone(), callee.clone()));
                selected.insert(callee);
            }
            let (main, _) = select(&image.assembly, &selected, target);
            body = main + &closure.assembly;
            funcs = arch::Program::parse_selected(&body, &selected, target);
        }
    }
    let contract_symbols: Vec<String> = args
        .function
        .iter()
        .filter_map(|path| targets.get(path).cloned())
        .chain(closure.callees.iter().map(|(symbol, _)| symbol.clone()))
        .collect();
    let raw: BTreeMap<_, _> = selected
        .iter()
        .map(|name| (name.clone(), contracts::pointers(&layouts[name], target)))
        .collect();
    // Thumb: a parameter passed on to an assumed callee is lent what that callee borrows there.
    let callee_borrows: BTreeMap<String, Vec<thumb_arch::CalleeBorrow>> = if target == Target::Thumb
    {
        declared_externs
            .iter()
            .map(|(name, (text, _))| (name.clone(), thumb_arch::callee_borrows(text)))
            .filter(|(_, borrows)| !borrows.is_empty())
            .collect()
    } else {
        BTreeMap::new()
    };
    let (requirements, chc_refinement) =
        funcs.requirements(&raw, args.chc_solver.as_deref(), &callee_borrows);
    // Nested borrows start at any pointer parameter: a raw one, or a reference to a complete type
    // (a struct whose pointer fields the function reads).
    let pointer_params: BTreeMap<_, _> = selected
        .iter()
        .map(|name| {
            let pointers = layouts[name]
                .registers_for(target)
                .filter(|(_, arg, _)| matches!(arg, abi::Arg::Ptr | abi::Arg::Ref { .. }))
                .map(|(_, _, register)| {
                    (
                        nocompiler_typed::language::Reg(register),
                        nocompiler_logic::integer::checked::lin::Var(register.into()),
                    )
                })
                .collect::<BTreeMap<_, _>>();
            (name.clone(), pointers)
        })
        .collect();
    let mut nested = funcs.nested_requirements(&pointer_params, &requirements, &callee_borrows);
    if target == Target::Thumb && matches!(frontend, Frontend::Clang(_)) {
        nested_from_types(
            &mut nested,
            &c_types::pointer_fields(&image.image, target),
            &source_requirements,
            &layouts,
        )?;
    }
    let shim_names: BTreeSet<_> = image
        .symbols
        .keys()
        .filter(|name| heap::operation(name).is_some())
        .cloned()
        .collect();
    // Parse shims independently. An unselected allocator body may use instructions
    // outside the checker profile, and only transparent forwarding is relevant here.
    let shims = arch::Program::parse_shims(&image.assembly, &shim_names, target);
    let mut specs =
        funcs.discover_allocators(&shims, image.symbols.keys(), args.global_allocator_stack);
    if let Some(path) = &args.allocator_contracts {
        let overrides: heap::Specs = serde_json::from_str(&fs::read_to_string(path)?)?;
        specs.extend(overrides);
    }
    let heap::AllocatorContracts {
        annotations: mut external,
        mut budgets,
    } = heap::contracts(&specs, &image.symbols, &selected, target)?;
    let mut heap_users: BTreeSet<_> = external
        .keys()
        .filter(|name| specs[*name]["operation"] != "rust_no_alloc_shim_is_unstable_v2")
        .cloned()
        .collect();
    heap_users.extend(
        selected
            .iter()
            .filter(|name| contracts::owned(&layouts[*name]))
            .cloned(),
    );
    let heap_users = heap::propagate(&funcs, heap_users);
    let diverging = noreturn::contracts(
        &funcs,
        &image.noreturn,
        &image.symbols,
        &selected,
        &external
            .iter()
            .chain(declared_externs.iter().map(|(k, (v, _))| (k, v)))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect(),
        args.noreturn_stack,
        target,
    );
    for (name, contract) in &diverging {
        external.insert(name.clone(), contract.clone());
        budgets.insert(name.clone(), i128::from(args.noreturn_stack));
    }
    for (name, (contract, stack)) in &declared_externs {
        external.insert(name.clone(), contract.clone());
        budgets.insert(name.clone(), *stack);
    }
    if target == Target::Thumb {
        // A function that calls an assumed callee is lent the fixed-address data and device
        // blocks that the callee's contract borrows (e.g. the System Control Space of a reset
        // handler), as it is lent those of a checked callee; the checker then checks each call
        // against these loans.
        let mut uses = image.data.clone();
        let mut added = false;
        for (name, contract) in &external {
            let lent = thumb_data::literal_borrows(contract);
            if !lent.is_empty() {
                uses.entry(name.clone()).or_default().extend(lent);
                added = true;
            }
        }
        if added {
            let externs = external.keys().map(String::as_str).collect();
            image.data = thumb_data::reached(
                &uses,
                &thumb_data::with_indirect(
                    thumb_data::calls_to(&image.assembly, &externs),
                    &image.indirect,
                ),
            );
        }
    }
    let declared: contracts::Rules = if let Some(path) = &args.invariants {
        serde_json::from_str(&fs::read_to_string(path)?)?
    } else {
        BTreeMap::new()
    };
    let candidates = if args.infer_type_invariants {
        let mut candidates =
            contracts::invariant_candidates(selected.iter().map(|name| &layouts[name]), target);
        candidates.retain(|ty, _| !declared.contains_key(ty));
        candidates
    } else {
        contracts::Rules::new()
    };
    let inferred_report = funcs.discover_invariants(&layouts);
    let symbolic = funcs.symbolic_requirements(&layouts);
    let stack = funcs.stack(&requirements, budgets, target);
    // Thumb: the static objects that a callee (assumed, or of this unit) borrows together with
    // a pointer argument, by caller (`statics_apart`).
    let apart_needed: BTreeMap<String, BTreeSet<String>> = if target == Target::Thumb {
        let externs: BTreeSet<&str> = external.keys().map(String::as_str).collect();
        thumb_data::calls_to(&image.assembly, &externs)
            .into_iter()
            .map(|(caller, callees)| {
                let mut statics = BTreeSet::new();
                for callee in &callees {
                    if let Some(text) = external.get(callee) {
                        let borrows = byte_borrows(text);
                        if borrows.iter().any(|(base, _, _)| !base.starts_with("0x")) {
                            statics.extend(
                                borrows
                                    .into_iter()
                                    .filter(|(base, _, _)| base.starts_with("0x"))
                                    .map(|(base, _, _)| base),
                            );
                        }
                    } else if layouts.get(callee).is_some_and(has_pointer_arg)
                        && let Some(globals) = image.data.get(callee)
                    {
                        // an in-unit callee with a pointer argument and static data (its own or
                        // its callees'): the machine requirements may not name the pointer
                        statics.extend(globals.iter().map(|g| format!("0x{:x}", g.address)));
                    }
                }
                (caller, statics)
            })
            .collect()
    } else {
        BTreeMap::new()
    };
    // Contracts and annotations for every checked function under the type invariants `declared`.
    let generate = |declared: &contracts::Rules| -> Result<Generated> {
        let mut signatures = TextMap::new();
        let mut llvm_fallbacks = TextMap::new();
        let mut annotations = BTreeMap::new();
        let mut baseline_annotations = BTreeMap::new();
        let mut source_contracts = BTreeMap::new();
        for name in &contract_symbols {
            let layout = &layouts[name];
            let summary = mir.get(name);
            let empty = contract_ir::Summary::default();
            let candidate = contracts::infer_source(layout, summary.unwrap_or(&empty), target)
                .labeled("mir-accesses");
            let mut source = contracts::source_report(layout, summary, &candidate, target);
            let machine_ir =
                contracts::infer_source(layout, symbolic.get(name).unwrap_or(&empty), target)
                    .labeled("machine-accesses");
            let mut ir = candidate.with_machine_raw(machine_ir, !no_mir_hints);
            if matches!(frontend, Frontend::Clang(_))
                && let Some(regions) = image.llvm_hints.pointer_regions.get(name)
            {
                ir.add_llvm_regions(regions);
                source["llvm_pointer_regions"] = json!(regions);
            }
            if matches!(frontend, Frontend::Clang(_))
                && let Some(regions) = image.llvm_hints.loop_regions.get(name)
            {
                ir.add_llvm_loop_regions(regions);
                source["llvm_loop_regions"] = json!(regions);
            }
            if let Some(requirements) = source_requirements.get(name) {
                let alignments = image
                    .llvm_hints
                    .pointer_regions
                    .get(name)
                    .cloned()
                    .unwrap_or_default();
                ir.add_source_requirements(requirements, &alignments);
                source["source_annotations"] = json!({
                    "borrows": requirements.borrows.iter().map(|(argument, borrow)| (argument.to_string(),
                        json!({"bytes": borrow.bytes.render(contracts::input_name),
                               "access": if borrow.write { "rw" } else { "ro" }}))).collect::<serde_json::Map<_, _>>(),
                    "errors": requirements.errors,
                });
            }
            let types = if matches!(frontend, Frontend::Clang(_)) {
                "c-pointee-type"
            } else {
                "rust-type"
            };
            source["provenance"] = ir.provenance(layout, requirements.get(name), types, target);
            let llvm_trips = image
                .llvm_hints
                .trips
                .get(name)
                .map(Vec::as_slice)
                .unwrap_or_default();
            let llvm_range = image.llvm_hints.ranges.get(name).copied();
            let llvm_result = image
                .llvm_hints
                .affine_results
                .get(name)
                .filter(|_| layout.args.iter().all(|a| a.is_exact_int_for(target)));
            let build_contract = |llvm| {
                contracts::build(
                    name,
                    layout,
                    requirements.get(name),
                    Some(&ir),
                    llvm,
                    declared,
                    heap_users.contains(name) || contracts::owned(layout),
                    target,
                )
            };
            // Thumb: the static data the function and its callees address (`thumb_data`).
            let mut data = image
                .data
                .get(name)
                .map(thumb_data::borrow_clause)
                .unwrap_or_default();
            // A parameter borrow that does not overlap a static object (`nocompiler.disjoint p
            // SYMBOL`): an entry condition with the object's address and size in the image.
            if let Some(requirements) = source_requirements.get(name) {
                let mut apart = vec![];
                for (argument, other) in &requirements.disjoint {
                    let source_annotations::Other::Symbol(symbol) = other else {
                        continue;
                    };
                    let global = image.globals.get(symbol).ok_or_else(|| {
                        format!("{name}: disjoint: no data symbol {symbol} in the image")
                    })?;
                    let bytes = requirements.borrows.get(argument).ok_or_else(|| {
                        format!("{name}: disjoint: parameter {argument} has no borrow")
                    })?;
                    let length = bytes.bytes.render(contracts::input_name);
                    apart.push(format!(
                        "(p{argument} + ({length}) <= {address} || {address} + {size} <= p{argument})",
                        address = global.address,
                        size = global.size
                    ));
                }
                if !apart.is_empty() {
                    data.push_str(&format!(" requires {}", apart.join(", ")));
                }
            }
            let build_contract = |llvm| {
                build_contract(llvm).map(|mut contract: contracts::Contract| {
                    let apart = statics_apart(
                        &contract.text,
                        &data,
                        apart_needed.get(name.as_str()).unwrap_or(&BTreeSet::new()),
                    );
                    contract.text.push_str(&data);
                    contract.text.push_str(&apart);
                    if let Some(nested) = nested.get(name.as_str()) {
                        contract.text = nested_borrows(
                            &contract.text,
                            nested,
                            apart_needed.get(name.as_str()).unwrap_or(&BTreeSet::new()),
                        );
                    }
                    contract
                })
            };
            let mut contract = build_contract((llvm_range, llvm_result))?;
            if (llvm_range.is_some() || llvm_result.is_some()) && selected.contains(name) {
                let mut baseline = build_contract((None, None))?;
                if baseline.text != contract.text {
                    let mut reviews = reviewed
                        .iter()
                        .flat_map(|entries| entries.iter())
                        .filter(|(path, _)| targets.get(*path) == Some(name))
                        .map(|(_, signature)| signature.as_str())
                        .peekable();
                    if reviews.peek().is_none() {
                        if !args.no_infer_loops
                            && let Some(points) = funcs.annotate_loops(
                                name,
                                &baseline.state,
                                &mut baseline.names,
                                &baseline.slices,
                                None,
                            )
                        {
                            let mut points = points;
                            // The source loop facts hold under either contract.
                            if let Some(requirements) = source_requirements.get(name)
                                && !requirements.invariants.is_empty()
                                && let Err(error) = source_annotations::conjoin_invariants(
                                    &mut points,
                                    &requirements.invariants,
                                    &contracts::source_names(layout, &requirements.params),
                                )
                            {
                                eprintln!("{name}: nocompiler.{error}; not used");
                            }
                            baseline_annotations.insert(name.clone(), points);
                        }
                        llvm_fallbacks.insert(name.clone(), baseline.text);
                    } else if reviews.all(|signature| {
                        baseline.text.strip_prefix(&format!("#: fn {name} ")) == Some(signature)
                    }) {
                        contract = baseline;
                    }
                }
            }
            signatures.insert(name.clone(), contract.text.clone());

            let ret0 = target.ret_reg_name(0);
            if let Some(value) = llvm_result {
                source["llvm_affine_result"] =
                    json!({"register": ret0, "expression": value.render(contracts::input_name)});
            }
            if let Some(range) = llvm_range {
                source["llvm_result_range"] =
                    json!({"register": ret0, "lower": range.lower, "upper_exclusive": range.upper});
            }
            if !llvm_trips.is_empty() {
                let candidates: Vec<_> = llvm_trips
                    .iter()
                    .map(|trip| {
                        json!({
                            "iterations": trip.iterations.map(|n| n.to_string()),
                            "header": trip.header,
                            "count_arg_register": trip.count_arg.map(|reg| target.reg_name(reg)),
                        })
                    })
                    .collect();
                source["llvm_loop_trip"] = candidates[0].clone();
                source["llvm_loop_trips"] = json!(candidates);
            }
            if let Some(frame) = image.llvm_hints.frames.get(name) {
                source["llvm_stack"] = json!({"frame_size": frame.size as u64, "slots":
                frame.slots.iter().map(|&(a, b)| [a as u64, b as u64]).collect::<Vec<_>>()});
            }
            if let Some(values) = image.llvm_hints.affine_values.get(name)
                && let Some(locations) =
                    funcs.affine_locations(name, &contract.state, values, target)
            {
                source["llvm_affine_locations"] = json!(locations);
            }
            if let Some(summary) = summary {
                source["mir_resolved_callees"] = json!(summary.callees);
            }
            source_contracts.insert(name.clone(), source);
            if selected.contains(name)
                && !args.no_infer_loops
                && let Some(points) = funcs.annotate_loops(
                    name,
                    &contract.state,
                    &mut contract.names,
                    &contract.slices,
                    contract.ensures.as_deref(),
                )
            {
                let mut points = points;
                // Source loop facts (`nocompiler.inv`), conjoined and then checked as usual.
                if let Some(requirements) = source_requirements.get(name)
                    && !requirements.invariants.is_empty()
                {
                    // A wrong loop number leaves the generated invariants as they are.
                    if let Err(error) = source_annotations::conjoin_invariants(
                        &mut points,
                        &requirements.invariants,
                        &contracts::source_names(layout, &requirements.params),
                    ) {
                        eprintln!("{name}: nocompiler.{error}; not used");
                    }
                }
                annotations.insert(name.clone(), points);
            }
        }
        Ok(Generated {
            signatures,
            llvm_fallbacks,
            annotations,
            baseline_annotations,
            source_contracts,
        })
    };
    let render_contracts = |selected_only: bool, signatures: &TextMap| -> String {
        let mut text = String::from(target.header_directive());
        for name in &contract_symbols {
            if (!selected_only || selected.contains(name))
                && let Some(sig) = signatures.get(name)
            {
                let frame = stack.get(name).map(String::as_str).unwrap_or("stack 0");
                text.push_str(&format!("{sig} {frame}\n"));
            }
        }
        text.extend(external.values().map(String::as_str));
        text
    };
    // `--assume-rejected-callees`: functions whose generated contract is assumed, not checked.
    let assumed_names: std::cell::RefCell<BTreeSet<String>> = Default::default();
    let assemble = |signatures: &TextMap,
                    annotations: &BTreeMap<String, BTreeMap<usize, String>>| {
        let mut marked;
        let signatures = if target == Target::Thumb {
            marked = thumb_partial(
                signatures,
                annotations,
                &image.noreturn,
                &external,
                |name| {
                    funcs
                        .calls_of(name)
                        .into_iter()
                        .map(|(callee, _)| callee.to_owned())
                        .chain(image.indirect.get(name).into_iter().flatten().cloned())
                        .collect()
                },
            );
            // After the partial marking: a callee that may run forever stays partial.
            for name in assumed_names.borrow().iter() {
                if let Some(sig) = marked.get_mut(name) {
                    *sig = assumed_contract(sig);
                }
            }
            &marked
        } else {
            signatures
        };
        let mut text = render_contracts(true, signatures);
        let points: BTreeMap<_, _> = annotations
            .values()
            .flat_map(|items| items.iter())
            .collect();
        for (index, line) in body.split_inclusive('\n').enumerate() {
            if let Some(annotation) = points.get(&(index + 1)) {
                text.push_str(annotation);
            }
            text.push_str(line);
        }
        text
    };
    let lean = args
        .lean_dir
        .clone()
        .unwrap_or_else(nocompiler_proof::lean_dir::default_lean_dir);
    let (rules, invariant_report) = refine_invariants(
        &declared,
        candidates,
        &generate,
        &assemble,
        &layouts,
        &selected,
        dir,
        &args.checker(),
        &image.image,
        &lean,
        target,
    )?;
    let Generated {
        mut signatures,
        mut llvm_fallbacks,
        mut annotations,
        mut baseline_annotations,
        source_contracts,
    } = generate(&rules)?;
    let mut llvm_result_fallbacks = BTreeMap::new();
    let get_entries = |signatures: &TextMap| -> Result<TextMap> {
        targets
            .iter()
            .map(|(path, name)| {
                let signature = signatures[name]
                    .strip_prefix(&format!("#: fn {name} "))
                    .ok_or("generated contract has an unexpected signature")?;
                Ok((path.clone(), signature.trim().to_owned()))
            })
            .collect()
    };
    let entry_contracts = get_entries(&signatures)?;
    let changed: BTreeSet<_> = reviewed
        .iter()
        .flat_map(|entries| entries.iter())
        .filter(|(name, signature)| entry_contracts.get(*name) != Some(*signature))
        .map(|(name, _)| name.as_str())
        .collect();
    // Test arithmetic entry conditions, including the resolved ABI register ranges.
    // The test does not establish that the required runtime memory exists.
    let mut arithmetic = BTreeMap::new();
    let contract_sigs = match target {
        Target::Riscv64 => parse(&render_contracts(true, &signatures))?.sigs,
        Target::Aarch64 => {
            nocompiler_typed::a64::parse::parse(&render_contracts(true, &signatures))
                .map_err(|err| format!("contract line {}: {}", err.line, err.msg))?
                .sigs
        }
        Target::Thumb => {
            nocompiler_typed::thumb::parse::parse(&render_contracts(true, &signatures))
                .map_err(|err| format!("contract line {}: {}", err.line, err.msg))?
                .sigs
        }
    };
    for (surface, line) in contract_sigs {
        if selected.contains(&surface.name) {
            let result = arithmetic_entry_status(&surface, line, target)?;
            arithmetic.insert(surface.name, result);
        }
    }
    let contradictory = arithmetic.values().any(|value| *value == "contradictory");
    let should_check = changed.is_empty() && !contradictory && !selected.is_empty();
    let mut report = json!({"checker":null,"functions":[],"global_errors":[]});
    let mut status = 0;
    let mut checker_attempts_ms = Vec::new();
    // The checker's stdout of the last attempt: the per-function verdicts.
    let mut checker_stdout = String::new();
    let theorem_map = theorem_renames(&targets);
    // `--assume-rejected-callees`: the first verdict of each function whose generated contract
    // its callers now assume.
    let mut assumed_rejected: BTreeMap<String, Value> = BTreeMap::new();
    if should_check {
        let annotated = dir.join("annotated.s");
        let checker = args.checker();
        loop {
            fs::write(&annotated, assemble(&signatures, &annotations))?;
            let checker_started = std::time::Instant::now();
            let mut command = checker.command();
            let unified = checker.prefix.is_some();
            command
                .arg(if unified && mode.prove {
                    "prove"
                } else {
                    "check"
                })
                .arg(&annotated);
            if target != Target::Riscv64 {
                command.args(["--target", target.as_str()]);
            }
            command.arg("--image").arg(&image.image);
            if mode.prove {
                if !unified {
                    command.arg("--prove");
                }
                if target.prove_uses_certs() {
                    command.arg("--certs");
                }
            }
            if mode.prove || target.requires_image_for_ledger() {
                command.arg("--lean-dir").arg(&lean);
            }
            let stderr_cfg = if target == Target::Thumb {
                Stdio::piped()
            } else {
                Stdio::inherit()
            };
            let (output, attempt) = checker_attempt(command.stderr(stderr_cfg), dir, mode.prove)?;
            let attempt_ledger = attempt.path().join("ledger.json");
            status = output.status.code().unwrap_or(2);
            checker_stdout = String::from_utf8_lossy(&output.stdout).into_owned();
            let checker_stderr = String::from_utf8_lossy(&output.stderr);
            if target == Target::Thumb && !checker_stderr.is_empty() {
                eprint!("{checker_stderr}");
            }
            checker_attempts_ms.push(checker_started.elapsed().as_millis());
            if target == Target::Thumb
                && status == 1
                && !attempt_ledger.is_file()
                && let Some((synthesized, stdout_line)) =
                    parse_thumb_rejection(&checker_stderr, &annotated)
            {
                write_json(&attempt_ledger, &synthesized)?;
                checker_stdout.push_str(&stdout_line);
            }
            if !matches!(status, 0 | 1) || !attempt_ledger.is_file() {
                return Err(
                    format!("checker exited with status {status} without a usable ledger").into(),
                );
            }
            report = serde_json::from_str(&fs::read_to_string(&attempt_ledger)?)?;
            if target == Target::Thumb
                && status == 1
                && selected.len() > 1
                && report["functions"]
                    .as_array()
                    .is_some_and(|fns| fns.len() < selected.len())
            {
                // `thumb/cli.rs` exits on the first rejected function without checking remaining
                // functions in the file. Check independent remaining functions individually so
                // every selected function receives its own verdict.
                let checked_names: BTreeSet<String> = report["functions"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(|item| item["name"].as_str().map(str::to_owned))
                    .collect();
                let mut merged = report["functions"].as_array().cloned().unwrap_or_default();
                for sym in &selected {
                    if checked_names.contains(sym)
                        || assumed_rejected.contains_key(sym)
                        || merged.iter().any(|seen| seen["name"].as_str() == Some(sym))
                    {
                        continue;
                    }
                    let mut single_sigs = TextMap::new();
                    if let Some(sig) = signatures.get(sym) {
                        single_sigs.insert(sym.clone(), sig.clone());
                    } else {
                        continue;
                    }
                    // With its callees checked in this run (transitively, `blx` targets
                    // included), which are checked again with it.
                    let mut pending = vec![sym.clone()];
                    while let Some(caller) = pending.pop() {
                        let direct = funcs.calls_of(&caller);
                        let indirect = image.indirect.get(&caller).into_iter().flatten();
                        for callee in direct
                            .iter()
                            .map(|(callee, _)| *callee)
                            .chain(indirect.map(String::as_str))
                        {
                            if !single_sigs.contains_key(callee)
                                && let Some(sig) = signatures.get(callee)
                            {
                                single_sigs.insert(callee.to_owned(), sig.clone());
                                pending.push(callee.to_owned());
                            }
                        }
                    }
                    let single_file = dir.join(format!("single-{sym}.s"));
                    fs::write(&single_file, assemble(&single_sigs, &annotations))?;
                    let mut sub = checker.command();
                    sub.arg("check")
                        .arg(&single_file)
                        .args(["--target", target.as_str()])
                        .arg("--image")
                        .arg(&image.image)
                        .arg("--lean-dir")
                        .arg(&lean)
                        .stderr(Stdio::piped());
                    let (sub_out, sub_attempt) = checker_attempt(&mut sub, dir, false)?;
                    let sub_ledger = sub_attempt.path().join("ledger.json");
                    let sub_stdout = String::from_utf8_lossy(&sub_out.stdout);
                    let sub_stderr = String::from_utf8_lossy(&sub_out.stderr);
                    if !sub_stdout.is_empty() {
                        checker_stdout.push_str(&sub_stdout);
                    }
                    if sub_out.status.code() == Some(1)
                        && !sub_ledger.is_file()
                        && let Some((syn, line)) = parse_thumb_rejection(&sub_stderr, &single_file)
                    {
                        write_json(&sub_ledger, &syn)?;
                        checker_stdout.push_str(&line);
                    }
                    if sub_ledger.is_file()
                        && let Ok(sub_rep) =
                            serde_json::from_str::<Value>(&fs::read_to_string(&sub_ledger)?)
                        && let Some(arr) = sub_rep["functions"].as_array()
                    {
                        // One verdict per function: a callee checked again keeps its first.
                        // Error lines are lines of the kept `single-SYM.s`.
                        let file = format!("single-{sym}.s");
                        for item in arr {
                            let name = item["name"].as_str();
                            if !merged.iter().any(|seen| seen["name"].as_str() == name) {
                                let mut item = item.clone();
                                if item["error"].is_object() {
                                    item["error"]["file"] = json!(file);
                                }
                                merged.push(item);
                            }
                        }
                        // Only a callee was rejected: the function is rejected for it.
                        if !arr.iter().any(|item| item["name"].as_str() == Some(sym))
                            && let Some(callee) = arr.iter().find(|item| {
                                item["status"] == "rejected"
                                    && single_sigs
                                        .contains_key(item["name"].as_str().unwrap_or_default())
                            })
                        {
                            let callee_name = callee["name"].as_str().unwrap_or_default();
                            let line = callee["error"]["line"].as_u64().unwrap_or(0);
                            let msg = format!("callee {callee_name} is rejected");
                            checker_stdout.push_str(&format!(
                                "{sym}: REJECTED {}:{line}: [call-sig] {msg}\n",
                                single_file.display()
                            ));
                            merged.push(json!({
                                "name": sym,
                                "status": "rejected",
                                "error": {"rule": "call-sig", "line": line, "msg": msg,
                                          "file": format!("single-{sym}.s")},
                            }));
                        }
                    }
                }
                report["functions"] = json!(merged);
            }
            if args.assume_rejected_callees && target == Target::Thumb {
                let called: BTreeSet<String> = selected
                    .iter()
                    .flat_map(|caller| {
                        funcs
                            .calls_of(caller)
                            .into_iter()
                            .map(|(callee, _)| callee.to_owned())
                            .chain(image.indirect.get(caller).into_iter().flatten().cloned())
                    })
                    .collect();
                let fresh: Vec<(String, Value)> = report["functions"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter(|item| item["status"] == "rejected" && !rejected_for_callee(item))
                    .filter_map(|item| {
                        let name = item["name"].as_str()?;
                        (called.contains(name)
                            && !assumed_rejected.contains_key(name)
                            && signatures.contains_key(name))
                        .then(|| (name.to_owned(), item.clone()))
                    })
                    .collect();
                if !fresh.is_empty() {
                    for (name, item) in fresh {
                        assumed_names.borrow_mut().insert(name.clone());
                        assumed_rejected.insert(name, item);
                    }
                    continue;
                }
            }
            if llvm_fallbacks.is_empty()
                || report["global_errors"]
                    .as_array()
                    .is_none_or(|errors| !errors.is_empty())
            {
                retain_checker_artifacts(attempt.path(), dir, &mut report, &theorem_map)?;
                break;
            }
            let functions = report["functions"]
                .as_array()
                .ok_or("invalid checker ledger")?;
            let mut retry = false;
            for item in functions {
                let Some(name) = item["name"].as_str() else {
                    continue;
                };
                let reason = match item["status"].as_str() {
                    Some("rejected") if item["error"]["rule"] == "ret-out" => "ret-out",
                    Some("checked") if report["proof_attempt"]["status"] == "failed" => {
                        "lean_unproved"
                    }
                    _ => continue,
                };
                if let Some(baseline) = llvm_fallbacks.remove(name) {
                    signatures.insert(name.to_owned(), baseline);
                    if let Some(points) = baseline_annotations.remove(name) {
                        annotations.insert(name.to_owned(), points);
                    }
                    llvm_result_fallbacks.insert(name.to_owned(), reason);
                    retry = true;
                }
            }
            if !retry {
                retain_checker_artifacts(attempt.path(), dir, &mut report, &theorem_map)?;
                break;
            }
        }
    }
    if let Some(functions) = report["functions"].as_array_mut() {
        // An error without a file is at a line of the run's `annotated.s`.
        for item in functions.iter_mut() {
            if item["error"].is_object() && item["error"]["file"].is_null() {
                item["error"]["file"] = json!("annotated.s");
            }
        }
        // Its own first verdict, not the `external` of the reruns that assumed its contract.
        functions.retain(|seen| {
            seen["name"]
                .as_str()
                .is_none_or(|name| !assumed_rejected.contains_key(name))
        });
        functions.extend(assumed_rejected.values().cloned());
        // Per accepted function, every assumed contract it rests on, through the callees
        // checked here: `assumed_contracts` (extern, noreturn and rejected callees' contracts)
        // and, of those, `assumed_rejected_callees`.
        let accepted: BTreeSet<&str> = functions
            .iter()
            .filter(|item| {
                matches!(
                    item["status"].as_str(),
                    Some("checked" | "proved" | "proved_assuming")
                )
            })
            .filter_map(|item| item["name"].as_str())
            .collect();
        let callees: BTreeMap<&str, Vec<&str>> = functions
            .iter()
            .filter_map(|item| {
                let name = item["name"].as_str()?;
                let direct = item["assumed_callee_contracts"].as_array()?;
                accepted.contains(name).then(|| {
                    (
                        name,
                        direct.iter().filter_map(Value::as_str).collect::<Vec<_>>(),
                    )
                })
            })
            .collect();
        let mut rests: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
        loop {
            let mut grew = false;
            for (&name, direct) in &callees {
                let mut set = rests.get(name).cloned().unwrap_or_default();
                let before = set.len();
                for &callee in direct {
                    if accepted.contains(callee) {
                        set.extend(rests.get(callee).into_iter().flatten().copied());
                    } else {
                        set.insert(callee);
                    }
                }
                grew |= set.len() != before;
                rests.insert(name, set);
            }
            if !grew {
                break;
            }
        }
        let rests: BTreeMap<String, Vec<String>> = rests
            .into_iter()
            .filter(|(_, set)| !set.is_empty())
            .map(|(name, set)| {
                (
                    name.to_owned(),
                    set.into_iter().map(str::to_owned).collect(),
                )
            })
            .collect();
        for item in functions.iter_mut() {
            if let Some(all) = item["name"].as_str().and_then(|name| rests.get(name)) {
                let rejected: Vec<&String> = all
                    .iter()
                    .filter(|n| assumed_rejected.contains_key(*n))
                    .collect();
                if !rejected.is_empty() {
                    item["assumed_rejected_callees"] = json!(rejected);
                }
                item["assumed_contracts"] = json!(all);
                if item["status"] == "proved" {
                    item["status"] = json!("proved_assuming");
                }
            }
        }
    }
    fs::write(
        dir.join("contracts.s"),
        render_contracts(false, &signatures),
    )?;
    write_json(
        &dir.join("contracts.json"),
        &json!({
            "schema_version": 1,
            "mir_hints_enabled": !no_mir_hints,
            "functions": source_contracts,
        }),
    )?;
    write_json(
        &dir.join("entry-contracts.json"),
        &json!(get_entries(&signatures)?),
    )?;
    if elf_digest(&image.image)? != elf_sha256 {
        return Err("proof input ELF changed during verification".into());
    }
    if let Some(path) = &args.deployment_elf
        && elf_digest(path)? != elf_sha256
    {
        return Err(format!(
            "deployment ELF changed during verification: {}",
            path.display()
        )
        .into());
    }
    let functions = report["functions"]
        .as_array()
        .ok_or("invalid checker ledger")?;
    let mut results = BTreeMap::new();
    let mut not_checked = Vec::new();
    let mut failed = status != 0
        || report["global_errors"]
            .as_array()
            .is_some_and(|e| !e.is_empty());
    for name in &args.function {
        let arithmetic_status = targets
            .get(name)
            .and_then(|symbol| arithmetic.get(symbol))
            .copied();
        let mut entry = if changed.contains(name.as_str()) {
            json!({"status":"entry_contract_mismatch","reason":"generated contract differs from reviewed contract or is unavailable"})
        } else if !changed.is_empty() {
            json!({"status":"not_checked","reason":"a reviewed entry contract did not match"})
        } else if arithmetic_status == Some("contradictory") {
            json!({"status":"contradictory_entry_contract","reason":"entry arithmetic constraints cannot hold"})
        } else if contradictory {
            json!({"status":"not_checked","reason":"a requested entry contract is contradictory"})
        } else if let Some((kind, reason)) = unsupported.get(name) {
            json!({"status":"unsupported","reason":reason,"reason_code":kind.code()})
        } else {
            let symbol = &targets[name];
            if !image.symbols.contains_key(symbol) {
                json!({"name":symbol,"status":"missing_linked_symbol"})
            } else if !selected.contains(symbol) {
                json!({"name":symbol,"status":"unsupported","reason":"no external linkage in optimized assembly, so the entry ABI may differ",
                       "reason_code":abi::Unsupported::InternalLinkage.code()})
            } else {
                functions
                    .iter()
                    .find(|item| item["name"] == *symbol)
                    .cloned()
                    .unwrap_or_else(|| json!({"name":symbol,"status":"checker_error"}))
            }
        };
        entry["entry_contract"] = json!({
            "role": "requested_entry",
            "review": if changed.contains(name.as_str()) { "mismatch" }
                else if !entry_contracts.contains_key(name) { "unavailable" }
                else if reviewed.is_some() { "reviewed" } else { "generated" },
            "arithmetic": arithmetic_status,
        });
        if let Some(failure) = failure::classify(&entry, &image.symbols, &external)
            && !(entry["status"] == "checked" && !mode.prove)
        {
            entry["failure"] = failure;
        }
        let verdict = entry["status"].as_str().unwrap_or("checker_error");
        let accepted = if mode.prove {
            verdict == "proved" || (args.allow_assumptions && verdict == "proved_assuming")
        } else {
            verdict == "checked"
        };
        failed |= !accepted;
        let detail = entry["reason"]
            .as_str()
            .map(|r| format!(" ({r})"))
            .unwrap_or_default();
        if !reached_checker(verdict) {
            // The checker printed nothing for this function.
            not_checked.push(format!("{name}: not checked [{verdict}]{detail}"));
        }
        results.insert(name, entry);
    }
    {
        // `safe check`'s lines, with the requested Rust paths for their linker symbols and
        // readable theorem names for mangled per-function theorems.
        let paths: BTreeMap<_, _> = targets
            .iter()
            .filter(|(path, symbol)| path != symbol)
            .map(|(path, symbol)| (format!("{symbol}: "), format!("{path}: ")))
            .collect();
        for line in checker_stdout.lines() {
            let line = if line.starts_with("prove: ") {
                replace_lean_idents(line, &theorem_map)
            } else {
                line.to_owned()
            };
            match paths
                .iter()
                .find(|(symbol, _)| line.starts_with(symbol.as_str()))
            {
                Some((symbol, path)) => println!("{path}{}", &line[symbol.len()..]),
                None => println!("{line}"),
            }
        }
        for line in &not_checked {
            println!("{line}");
        }
    }
    let inferred_raw: Value = Value::Object(
        requirements
            .iter()
            .filter(|(_, r)| !r.is_empty())
            .map(|(name, r)| {
                (
                    name.clone(),
                    Value::Object(
                        r.iter()
                            .map(|(reg, region)| {
                                (
                                    target.reg_name(*reg).to_owned(),
                                    json!({"bytes":u64::try_from(region.bytes).ok(),"alignment":u64::try_from(region.alignment).ok(),"access":region.mode()}),
                                )
                            })
                            .collect(),
                    ),
                )
            })
            .collect(),
    );
    let mut final_report = json!({
        "schema_version":1,"elf_file":"linked.elf","elf_sha256":elf_sha256,
        "verification_scope":"selected_functions","kernel_proof_requested":mode.prove,
        "deployment_elf_matched":args.deployment_elf.is_some(),
        "entry_contract_file":"entry-contracts.json",
        "reviewed_entries":reviewed.as_ref().map(|entries| entries.keys().collect::<Vec<_>>()),
        "checker":report["checker"],
        "proof_attempt":report["proof_attempt"],
        "timing_ms":{"build_and_capture":build_ms,"checker_attempts":checker_attempts_ms},
        "llvm_result_fallbacks":llvm_result_fallbacks,
        "checker_exit_code": should_check.then_some(status),
        "contract_file":"contracts.s","contract_ir_file":"contracts.json","mir_hints":!no_mir_hints,"infer_loops":!args.no_infer_loops,"functions":results,
        "chc_solver_enabled":args.chc_solver.is_some(),"chc_pruned_edges":chc_refinement,
        "declared_type_invariants":declared,"type_invariants":invariant_report,"inferred_type_invariants":inferred_report,"allocator_assumptions":specs,
        "assumed_rejected_callees":assumed_rejected.keys().collect::<Vec<_>>(),
        "declared_extern_contracts":declared_externs.iter().map(|(name, (_, stack))| (name.clone(), json!({"stack": stack}))).collect::<serde_json::Map<_, _>>(),
        "noreturn_assumptions":diverging.keys().map(|name| (name.clone(), json!({"stack": args.noreturn_stack}))).collect::<serde_json::Map<_, _>>(),
        "static_call_scope":scope::report(&targets, &funcs, &image.symbols, &external),
        "dependency_callees":closure.callees.iter().map(|(symbol, path)| {
            let result = functions.iter().find(|item| item["name"] == *symbol);
            json!({"symbol": symbol, "path": path,
                   "status": result.map_or(json!("checker_error"), |r| r["status"].clone()),
                   "error": result.map(|r| r["error"].clone())})
        }).collect::<Vec<_>>(),
        "dependency_callees_unsupported":closure.unsupported,
        "dwarf_inline_ranges":trace,"inferred_raw_pointer_requirements":inferred_raw,"global_errors":report["global_errors"]
    });
    final_report
        .as_object_mut()
        .unwrap()
        .extend(frontend_report.as_object().unwrap().clone());
    write_json(&dir.join("report.json"), &final_report)?;
    Ok(u8::from(failed))
}
/// Parse `thumb::cli`'s stderr rejection line (`NAME: rejected [RULE] at line N: MSG`),
/// which exits 1 without writing a ledger file.
fn parse_thumb_rejection(stderr: &str, annotated: &Path) -> Option<(Value, String)> {
    for line in stderr.lines() {
        let Some((name, rest)) = line.split_once(": rejected [") else {
            continue;
        };
        let Some((rule, rest)) = rest.split_once("] at line ") else {
            continue;
        };
        let Some((line_no, msg)) = rest.split_once(": ") else {
            continue;
        };
        let line_no: usize = line_no.trim().parse().ok()?;
        let ledger = json!({
            "schema_version": 1,
            "target": "thumb",
            "checker_status": "rejected",
            "status": "checker-rejected",
            "functions": [{
                "name": name,
                "status": "rejected",
                "error": {"rule": rule, "line": line_no, "msg": msg},
            }],
            "global_errors": [],
        });
        let stdout_line = format!(
            "{name}: REJECTED {}:{line_no}: [{rule}] {msg}\n",
            annotated.display()
        );
        return Some((ledger, stdout_line));
    }
    None
}

/// Function selectors are file and table keys, so they must be unique single lines.
fn check_function_names(args: &Args) -> Result<()> {
    let names: BTreeSet<_> = args.function.iter().collect();
    if names.len() != args.function.len()
        || names
            .iter()
            .any(|s| s.trim().is_empty() || s.contains(['\t', '\r', '\n']))
    {
        return Err("function paths must be unique and contain no tabs or newlines".into());
    }
    Ok(())
}
#[cfg(test)]
mod tests {
    #[test]
    fn statics_apart_pairs_parameter_and_static_borrows() {
        let contract = "#: fn f [p0, x1] in r0: int(p0), r1: int(x1) borrow p0 |-> bytes[4*x1] rw where 4 | p0";
        let data = " borrow 0x800e148 |-> bytes[4] ro, 0x20000078 |-> bytes[4] ro {0: i32(5)}";
        let needed = std::collections::BTreeSet::from(["0x20000078".to_owned()]);
        // only the static that a callee borrows with a pointer argument
        assert_eq!(
            super::statics_apart(contract, data, &needed),
            " requires (p0 + (4*x1) <= 0x20000078 || 0x20000078 + 4 <= p0)"
        );
        // two read-only borrows may overlap
        let ro = contract.replace(" rw", " ro");
        assert_eq!(super::statics_apart(&ro, data, &needed), "");
    }

    #[test]
    fn nested_borrows_name_the_stored_pointer() {
        use crate::memory::Region;
        use nocompiler_typed::language::Reg;
        let nested = |bytes, writable| {
            crate::thumb_arch::Nested::from([(
                (Reg(0), 20),
                Region {
                    bytes,
                    alignment: 4,
                    writable,
                },
            )])
        };
        let none = std::collections::BTreeSet::new();
        // a read-only struct gets the field
        let ro = "#: fn f [p0] in r0: int(p0) borrow p0 |-> bytes[24] ro where 4 | p0 out r0: int";
        assert_eq!(
            super::nested_borrows(ro, &nested(16, false), &none),
            "#: fn f [p0, p0_f20] in r0: int(p0) borrow p0 |-> bytes[24] ro {20: i32(p0_f20)} \
             where 4 | p0 out r0: int borrow p0_f20 |-> bytes[16] ro requires p0_f20 < \
             2147483648, 4 | p0_f20"
        );
        // a writable struct too (a store over the word drops the fact); a writable pointee is
        // apart from it
        let rw = ro.replace(" ro ", " rw ");
        assert_eq!(
            super::nested_borrows(&rw, &nested(16, true), &none),
            "#: fn f [p0, p0_f20] in r0: int(p0) borrow p0 |-> bytes[24] rw {20: i32(p0_f20)} \
             where 4 | p0 out r0: int borrow p0_f20 |-> bytes[16] rw requires p0_f20 < \
             2147483648, 4 | p0_f20, (p0 + (24) <= p0_f20 || p0_f20 + 16 <= p0)"
        );
    }

    #[test]
    fn nested_borrows_apart_from_each_other() {
        use crate::memory::Region;
        use nocompiler_typed::language::Reg;
        let region = |bytes, writable| Region {
            bytes,
            alignment: 4,
            writable,
        };
        // `mbedtls_md_free`: a read-only `md_info` and a writable `md_ctx` (a caller lends both)
        let nested = crate::thumb_arch::Nested::from([
            ((Reg(0), 0), region(8, false)),
            ((Reg(0), 4), region(368, true)),
        ]);
        let text = "#: fn f [p0] in r0: int(p0) borrow p0 |-> bytes[12] rw where 4 | p0";
        let out = super::nested_borrows(text, &nested, &std::collections::BTreeSet::new());
        assert!(
            out.ends_with(
                "borrow p0_f4 |-> bytes[368] rw requires p0_f4 < 2147483648, 4 | p0_f4, (p0 + \
                 (12) <= p0_f4 || p0_f4 + 368 <= p0), (p0_f0 + 8 <= p0_f4 || p0_f4 + 368 <= p0_f0)"
            ),
            "{out}"
        );
    }

    #[test]
    fn pointer_arguments_of_a_layout() {
        use crate::abi::{Arg, Int, Layout, Ret};
        let int = Arg::Int(Int {
            bits: 32,
            signed: false,
        });
        let layout = |args| Layout {
            output: Ret::Void,
            args,
            is_unsafe: false,
        };
        assert!(!super::has_pointer_arg(&layout(vec![int.clone()])));
        assert!(super::has_pointer_arg(&layout(vec![int, Arg::Ptr])));
    }

    #[test]
    fn assumed_contracts_keep_partiality() {
        assert_eq!(
            super::assumed_contract("#: fn f [x] in r0: int(x) out r0: int"),
            "#: extern fn f [x] in r0: int(x) out r0: int"
        );
        assert_eq!(
            super::assumed_contract("#: fn g [] in r0: int out r0: int partial ensures false"),
            "#: partial extern fn g [] in r0: int out r0: int ensures false"
        );
        let own = serde_json::json!({"error": {"msg": "load is not covered"}});
        let callee = serde_json::json!({"error": {"msg": "callee h is rejected"}});
        let missing = serde_json::json!({"error": {"message": "callee h has no Thumb contract"}});
        assert!(!super::rejected_for_callee(&own));
        assert!(super::rejected_for_callee(&callee));
        assert!(!super::rejected_for_callee(&missing));
    }

    #[test]
    fn extern_contracts_accept_partial_callees() {
        let contracts = super::extern_contracts(
            "// a comment\n\
             #: extern fn HAL_GetTick [] out r0: int stack 16\n\
             #: partial extern fn Error_Handler [] out r0: int where false stack 0\n",
        )
        .unwrap();
        assert_eq!(contracts["HAL_GetTick"].1, 16);
        assert!(
            contracts["Error_Handler"]
                .0
                .starts_with("#: partial extern fn")
        );
        assert!(super::extern_contracts("#: unsafe fn f [] stack 0\n").is_err());
    }

    #[cfg(unix)]
    #[test]
    fn checker_retry_cannot_read_the_previous_ledger() {
        let dir = tempfile::tempdir().unwrap();
        let first = checker_attempt(
            Command::new("sh").args(["-c", r#"echo '{}' > "$2""#, "first"]),
            dir.path(),
            false,
        )
        .unwrap();
        let second = checker_attempt(
            Command::new("sh").args(["-c", "exit 2", "second"]),
            dir.path(),
            false,
        )
        .unwrap();
        assert!(first.0.status.success());
        assert!(first.1.path().join("ledger.json").is_file());
        assert_eq!(second.0.status.code(), Some(2));
        assert_ne!(first.1.path(), second.1.path());
        assert!(!second.1.path().join("ledger.json").exists());
    }

    use super::*;

    #[test]
    fn entry_contradiction_uses_register_range_and_ignores_output_constraints() {
        for (text, expected) in [
            (
                "#: fn test [x] in a0: u64(x) where x < 0 out a0: int stack 0",
                "contradictory",
            ),
            (
                "#: fn test [x] in a0: u64(x) out a0: int(y) where y < 0, y >= 0 stack 0",
                "satisfiable",
            ),
        ] {
            let program = parse(text).unwrap();
            let (signature, line) = &program.sigs[0];
            assert_eq!(
                arithmetic_entry_status(signature, *line, Target::Riscv64).unwrap(),
                expected
            );
        }
    }

    #[test]
    fn thumb_stderr_rejection_synthesizes_ledger() {
        let stderr = "too_small: rejected [mem-bounds] at line 12: access outside capability\n";
        let (ledger, line) =
            parse_thumb_rejection(stderr, Path::new("/tmp/out/annotated.s")).unwrap();
        assert_eq!(ledger["target"], "thumb");
        assert_eq!(ledger["functions"][0]["name"], "too_small");
        assert_eq!(ledger["functions"][0]["status"], "rejected");
        assert_eq!(ledger["functions"][0]["error"]["rule"], "mem-bounds");
        assert_eq!(ledger["functions"][0]["error"]["line"], 12);
        assert!(line.contains("too_small: REJECTED /tmp/out/annotated.s:12: [mem-bounds]"));
    }

    #[test]
    fn readable_theorem_names_rewrite_mangled_rust_theorems() {
        let targets = BTreeMap::from([
            (
                "thumb_ops::write_first".to_owned(),
                "_RNvCs53jZNGLlFHK_9thumb_ops11write_first".to_owned(),
            ),
            ("a::b_c".to_owned(), "_RNvCs0_1a3b_c".to_owned()),
            ("a_b::c".to_owned(), "_RNvCs0_3a_b1c".to_owned()),
            ("plain_c".to_owned(), "plain_c".to_owned()),
        ]);
        let renames = theorem_renames(&targets);
        assert_eq!(
            renames["meets__RNvCs53jZNGLlFHK_9thumb_ops11write_first"],
            "meets_thumb_ops_write_first"
        );
        assert_eq!(renames["meets__RNvCs0_1a3b_c"], "meets_a_b_c");
        assert_eq!(renames["meets__RNvCs0_3a_b1c"], "meets_a_b_c_2");
        assert!(!renames.contains_key("meets_plain_c"));

        let lean = "theorem meets__RNvCs53jZNGLlFHK_9thumb_ops11write_first (T : TokEnv32) : True := trivial\n\
                    #print axioms meets__RNvCs53jZNGLlFHK_9thumb_ops11write_first\n";
        let rewritten = replace_lean_idents(lean, &renames);
        assert!(rewritten.contains("theorem meets_thumb_ops_write_first (T : TokEnv32)"));
        assert!(rewritten.contains("#print axioms meets_thumb_ops_write_first"));

        let line = "prove: NoCompiler.ISA.Armv7EM.Export.annotated.meets__RNvCs53jZNGLlFHK_9thumb_ops11write_first (axioms: propext)";
        assert_eq!(
            replace_lean_idents(line, &renames),
            "prove: NoCompiler.ISA.Armv7EM.Export.annotated.meets_thumb_ops_write_first (axioms: propext)"
        );
    }
}
