//! `nocompiler compile`: C, C++ and Rust source in, type-checked (or proved) RV64 code out.
//!
//! The command line is defined here, next to the implementation (docs/guides/compile.md,
//! "One command for source code"); `nocompiler compile ARGS` calls `main` with ARGS.
use crate::{Args, Frontend, Mode, RustArgs, clang::ClangArgs, target::Target};
use clap::{CommandFactory, FromArgMatches, parser::ValueSource};
use std::{
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
};

/// Exit codes shared with the rest of `nocompiler`.
pub mod exit {
    pub const OK: u8 = 0;
    /// A requested function was rejected, not checked, or (with `--prove`) not proved.
    pub const FAILED: u8 = 1;
    pub const USAGE: u8 = 2;
    pub const BAD_INPUT: u8 = 3;
}

const ABOUT: &str = "Build C, C++ or Rust source for RV64, AArch64 or Thumb-2, generate its annotations and type-check the linked code";

const LONG_ABOUT: &str = "\
Build C, C++ or Rust source for RV64 (riscv64), AArch64 (aarch64) or Thumb-2 (thumb), generate \
the annotations from the compiler (MIR, LLVM IR) and the machine code, and type-check the linked \
code with the checker of `nocompiler safe check`. With --prove the Lean kernel also proves the \
checked functions.

Input:
  FILE.c                        C
  FILE.cpp, FILE.cc, FILE.cxx   C++ (several files are linked into one LLVM module)
  --bin NAME [--manifest-path Cargo.toml]
                                a binary of a Cargo project (Rust)

Output directory (-o DIR; default: nocompiler-out/ next to the first source file or the
Cargo.toml). The files below are in DIR/current/:
  linked.elf          the linked ELF the checker read
  annotated.s           the annotated assembly the checker read;
                        `nocompiler safe check DIR/current/annotated.s --image DIR/current/linked.elf`
                        checks it again
  report.json           per-function results, assumptions and the build record
  contracts.s, contracts.json, entry-contracts.json
                        the generated contracts and where each condition came from
  ledger.json           the checker's ledger
  Proof.lean, Proof.lean.certs.lean
                        with --prove: the Lean record and (RV64/AArch64) the certificate module
Each completed run is retained in DIR/runs/. DIR/current points to the latest published
run. Pin the path printed as Artifacts when consuming multiple files concurrently.
Build failures and checker crashes preserve the previous current generation.

Stdout: the per-function lines of `nocompiler safe check` (a Rust function under the path
given to --function), then `NAME: not checked [STATUS] (REASON)` for each requested function
that did not reach the checker. With --prove, the `prove:` line of the kernel check.

Exit codes: 0 every requested function checked (with --prove: proved); 1 a function was
rejected, not checked or not proved; 2 bad usage; 3 bad input (an unreadable source, a failed
build or a failed checker run).";

#[derive(clap::Parser)]
#[command(name = "nocompiler compile", about = ABOUT, long_about = LONG_ABOUT)]
pub struct CompileCli {
    /// C or C++ translation units; repeat for several.
    #[arg(value_name = "FILE")]
    inputs: Vec<PathBuf>,
    /// Write the artifacts to DIR (see above). `--artifacts DIR` is the same.
    #[arg(short = 'o', long, value_name = "DIR", conflicts_with = "artifacts")]
    output: Option<PathBuf>,
    /// Also prove the checked functions in the Lean kernel.
    #[arg(long)]
    prove: bool,
    /// The target architecture (`riscv64`, `aarch64`, or `thumb`).
    #[arg(long, value_name = "ARCH", default_value = "riscv64",
          value_parser = clap::builder::PossibleValuesParser::new(["riscv64", "aarch64", "thumb"]))]
    target: String,
    #[command(flatten, next_help_heading = "Rust input (Cargo)")]
    rust: RustArgs,
    #[command(flatten, next_help_heading = "C and C++ input")]
    clang: ClangArgs,
    #[command(flatten, next_help_heading = "Annotations and checking")]
    common: Args,
}

/// Flags that only apply to one kind of input, by clap id.
const RUST_ONLY: &[&str] = &[
    "manifest_path",
    "package",
    "features",
    "no_default_features",
    "all_features",
    "locked",
    "profile",
    "no_mir_hints",
    "llvm_hints",
];
const CLANG_ONLY: &[&str] = &[
    "link",
    "compiler",
    "include",
    "define",
    "cpu",
    "cmse",
    "device_regions",
    "opt_level",
];

fn command() -> clap::Command {
    // `Args` makes `--bin` and `--source` required; here the input decides.
    CompileCli::command()
        .mut_arg("bin", |arg| {
            arg.required(false)
                .default_value("")
                .hide_default_value(true)
                .help("The Cargo binary target that contains the functions (selects Rust input)")
        })
        .mut_arg("source", |arg| {
            arg.required(false)
                .help("Same as a FILE argument")
        })
        .mut_arg("artifacts", |arg| arg.help("Same as -o DIR"))
        .mut_arg("checker", |arg| {
            arg.help("The typed checker (default: `nocompiler-typed`, else `nocompiler safe`, next to nocompiler)")
        })
        .mut_arg("lean_dir", |arg| arg.help("The Lean project for --prove (default: the checkout's or the installed one)"))
}

#[derive(Debug, PartialEq)]
pub enum Kind {
    C,
    Cpp,
    Rust,
}

const ACCEPTED: &str = "accepted inputs: FILE.c (C), FILE.cpp, FILE.cc or FILE.cxx (C++), \
                        or --bin NAME [--manifest-path Cargo.toml] (a Cargo project)";

/// The kind of one source file, by extension.
pub fn source_kind(path: &Path) -> Result<Kind, String> {
    let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
    match ext {
        "c" => Ok(Kind::C),
        "cpp" | "cc" | "cxx" => Ok(Kind::Cpp),
        "s" | "S" => Err(format!(
            "{}: assembly is checked with `nocompiler safe check FILE.s`; {ACCEPTED}",
            path.display()
        )),
        "rs" => Err(format!(
            "{}: Rust is compiled from its Cargo project: --bin NAME [--manifest-path Cargo.toml]; {ACCEPTED}",
            path.display()
        )),
        _ => Err(format!(
            "{}: unknown input kind; {ACCEPTED}",
            path.display()
        )),
    }
}

/// The input kind of a command line: source files, or a Cargo project when `--bin` or
/// `--manifest-path` is given, but not both.
pub fn input_kind(sources: &[PathBuf], bin: bool, manifest: bool) -> Result<Kind, String> {
    match (sources.is_empty(), bin || manifest) {
        (true, false) => Err(format!("no input; {ACCEPTED}")),
        (false, true) => Err(format!(
            "both source files and a Cargo project (--bin/--manifest-path) are given; {ACCEPTED}"
        )),
        (true, true) if !bin => Err(format!(
            "a Cargo project needs --bin NAME, the binary to build; {ACCEPTED}"
        )),
        (true, true) => Ok(Kind::Rust),
        (false, false) => {
            let kinds = sources
                .iter()
                .map(|path| source_kind(path))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(if kinds.contains(&Kind::Cpp) {
                Kind::Cpp
            } else {
                Kind::C
            })
        }
    }
}

const RUNS: &str = "runs";
const CURRENT: &str = "current";

fn prepare_runs(dir: &Path) -> std::io::Result<PathBuf> {
    let runs = dir.join(RUNS);
    match fs::create_dir(&runs) {
        Ok(()) => {}
        Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
        Err(error) => return Err(error),
    }
    if !fs::symlink_metadata(&runs)?.is_dir() {
        return Err(std::io::Error::other(format!(
            "{} must be a real directory",
            runs.display()
        )));
    }
    Ok(runs)
}

fn check_current(dir: &Path) -> std::io::Result<()> {
    let current = dir.join(CURRENT);
    match fs::read_link(&current) {
        Ok(target) => {
            if target.parent() == Some(Path::new(RUNS))
                && target
                    .file_name()
                    .and_then(|name| name.to_str())
                    .is_some_and(|name| name.starts_with("run-"))
                && fs::symlink_metadata(dir.join(&target)).is_ok_and(|info| info.is_dir())
            {
                return Ok(());
            }
        }
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(_) => {}
    }
    Err(std::io::Error::other(format!(
        "{} conflicts with the output link; choose another -o directory",
        current.display()
    )))
}

fn prepare_publication(
    stage: tempfile::TempDir,
    dir: &Path,
) -> std::io::Result<(tempfile::TempDir, PathBuf)> {
    check_current(dir)?;
    let pending = tempfile::tempdir_in(dir)?;
    let link = pending.path().join(CURRENT);
    let target = Path::new(RUNS).join(stage.path().file_name().expect("run directory name"));
    #[cfg(unix)]
    std::os::unix::fs::symlink(target, &link)?;
    #[cfg(windows)]
    std::os::windows::fs::symlink_dir(target, &link)?;
    // Keep the complete generation before publishing it. Readers can pin its path.
    Ok((pending, stage.keep()))
}

fn publish(stage: tempfile::TempDir, dir: &Path) -> std::io::Result<PathBuf> {
    let (pending, generation) = prepare_publication(stage, dir)?;
    // All visible publication is a single atomic rename. No publisher lock is needed.
    fs::rename(pending.path().join(CURRENT), dir.join(CURRENT))?;
    Ok(generation)
}

/// `nocompiler compile ARGS`; `args` are the arguments after `compile`.
pub fn main(args: Vec<OsString>) -> u8 {
    match execute(args) {
        Ok(code) => code,
        Err((code, message)) => {
            eprintln!("nocompiler compile: {message}");
            code
        }
    }
}

fn execute(args: Vec<OsString>) -> Result<u8, (u8, String)> {
    let matches = command()
        .try_get_matches_from(std::iter::once(OsString::from("nocompiler compile")).chain(args))
        .unwrap_or_else(|error| error.exit());
    let given = |id: &str| matches.value_source(id) == Some(ValueSource::CommandLine);
    let mut cli =
        CompileCli::from_arg_matches(&matches).map_err(|e| (exit::USAGE, e.to_string()))?;
    let usage = |message: String| (exit::USAGE, message);
    let mut sources = std::mem::take(&mut cli.inputs);
    sources.append(&mut cli.clang.source);
    let kind = input_kind(&sources, given("bin"), given("manifest_path")).map_err(usage)?;
    let (others, label) = if kind == Kind::Rust {
        (CLANG_ONLY, "C and C++")
    } else {
        (RUST_ONLY, "Cargo")
    };
    if let Some(id) = others.iter().find(|id| given(id)) {
        let flag = command()
            .get_arguments()
            .find(|arg| arg.get_id() == *id)
            .map(|arg| match (arg.get_long(), arg.get_short()) {
                (Some(long), _) => format!("--{long}"),
                (None, Some(short)) => format!("-{short}"),
                (None, None) => id.to_string(),
            })
            .unwrap_or_default();
        return Err(usage(format!("{flag} applies to {label} input only")));
    }
    let target = Target::parse(&cli.target)
        .ok_or_else(|| usage(format!("unsupported target {}", cli.target)))?;
    if target != Target::Thumb {
        for (id, flag) in [
            ("cpu", "--cpu"),
            ("cmse", "--cmse"),
            ("device_regions", "--device-regions"),
            ("assume_rejected_callees", "--assume-rejected-callees"),
        ] {
            if given(id) {
                return Err(usage(format!("{flag} applies to --target thumb only")));
            }
        }
    }
    if cli.clang.cmse && cli.clang.cpu != "cortex-m33" {
        return Err(usage("--cmse needs --cpu cortex-m33 (ARMv8-M)".into()));
    }
    crate::check_function_names(&cli.common).map_err(|e| usage(e.to_string()))?;
    let input = if kind == Kind::Rust {
        cli.rust.manifest_path.clone()
    } else {
        sources[0].clone()
    };
    for path in sources.iter().chain((kind == Kind::Rust).then_some(&input)) {
        if !path.is_file() {
            return Err((exit::BAD_INPUT, format!("{}: no such file", path.display())));
        }
    }
    let dir = match cli.output.take().or_else(|| cli.common.artifacts.take()) {
        Some(dir) => dir,
        None => input
            .parent()
            .map(Path::to_path_buf)
            .unwrap_or_default()
            .join("nocompiler-out"),
    };
    let bad = |error: std::io::Error| (exit::BAD_INPUT, error.to_string());
    fs::create_dir_all(&dir).map_err(bad)?;
    let dir = dir.canonicalize().map_err(bad)?;
    check_current(&dir).map_err(bad)?;
    let runs = prepare_runs(&dir).map_err(bad)?;
    let stage = tempfile::Builder::new()
        .prefix("run-")
        .tempdir_in(runs)
        .map_err(bad)?;
    let frontend = if kind == Kind::Rust {
        Frontend::Rust(cli.rust)
    } else {
        cli.clang.source = sources;
        Frontend::Clang(cli.clang)
    };
    let mode = Mode { prove: cli.prove };
    match crate::run(&frontend, &cli.common, stage.path(), mode, target) {
        Ok(code @ (exit::OK | exit::FAILED)) => {
            let generation = publish(stage, &dir).map_err(bad)?;
            eprintln!("Artifacts: {}", generation.display());
            Ok(code)
        }
        // The checker failed without a verdict.
        Ok(_) => Ok(exit::BAD_INPUT),
        Err(error) => Err((exit::BAD_INPUT, error.to_string())),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn command_line_is_consistent() {
        command().debug_assert();
    }

    #[test]
    fn input_kind_from_the_arguments() {
        let p = |names: &[&str]| names.iter().map(PathBuf::from).collect::<Vec<_>>();
        assert_eq!(input_kind(&p(&["a.c"]), false, false), Ok(Kind::C));
        assert_eq!(input_kind(&p(&["a.c", "b.c"]), false, false), Ok(Kind::C));
        for cpp in ["a.cpp", "a.cc", "a.cxx"] {
            assert_eq!(input_kind(&p(&[cpp]), false, false), Ok(Kind::Cpp));
        }
        assert_eq!(
            input_kind(&p(&["a.c", "b.cc"]), false, false),
            Ok(Kind::Cpp)
        );
        assert_eq!(input_kind(&[], true, false), Ok(Kind::Rust));
        assert_eq!(input_kind(&[], true, true), Ok(Kind::Rust));
        for (sources, bin, manifest, needle) in [
            (p(&[]), false, false, "no input"),
            (p(&["a.c"]), true, false, "both"),
            (p(&["a.c"]), false, true, "both"),
            (p(&[]), false, true, "needs --bin"),
            (p(&["a.rs"]), false, false, "Cargo project"),
            (p(&["a.s"]), false, false, "nocompiler safe check"),
            (p(&["a.c", "b.txt"]), false, false, "unknown input kind"),
            (p(&["Makefile"]), false, false, "unknown input kind"),
        ] {
            let error = input_kind(&sources, bin, manifest).unwrap_err();
            assert!(error.contains(needle), "{error}");
            assert!(error.contains("accepted inputs"), "{error}");
        }
    }

    #[cfg(unix)]
    #[test]
    fn output_switches_generations_and_preserves_inputs() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let runs = prepare_runs(root).unwrap();
        let make_run = || {
            tempfile::Builder::new()
                .prefix("run-")
                .tempdir_in(&runs)
                .unwrap()
        };
        let reviewed = root.join("reviewed.json");
        fs::write(&reviewed, "reviewed").unwrap();
        fs::write(root.join(".nocompiler-compile"), "legacy marker").unwrap();
        fs::write(root.join("report.json"), "legacy report").unwrap();
        let first = make_run();
        fs::write(first.path().join("report.json"), "first").unwrap();
        fs::create_dir(first.path().join("target")).unwrap();
        fs::write(first.path().join("Proof.lean"), "edited proof").unwrap();
        let first = publish(first, root).unwrap();
        assert_eq!(
            fs::canonicalize(root.join(CURRENT)).unwrap(),
            first.canonicalize().unwrap()
        );
        assert!(root.join("current/target").is_dir());

        let failed = make_run();
        fs::write(failed.path().join("report.json"), "partial").unwrap();
        drop(failed);
        assert_eq!(
            fs::read_to_string(root.join("current/report.json")).unwrap(),
            "first"
        );

        let next = make_run();
        fs::write(next.path().join("report.json"), "second").unwrap();
        let next = publish(next, root).unwrap();
        assert_eq!(
            fs::canonicalize(root.join(CURRENT)).unwrap(),
            next.canonicalize().unwrap()
        );
        assert_eq!(
            fs::read_to_string(root.join("current/report.json")).unwrap(),
            "second"
        );
        assert_eq!(fs::read_to_string(reviewed).unwrap(), "reviewed");
        assert_eq!(
            fs::read_to_string(root.join("report.json")).unwrap(),
            "legacy report"
        );
        assert_eq!(
            fs::read_to_string(first.join("Proof.lean")).unwrap(),
            "edited proof"
        );
        assert!(!root.join("current/Proof.lean").exists());
    }

    #[cfg(unix)]
    #[test]
    fn killed_publisher_preserves_current_and_allows_next_run() {
        const CHILD_DIR: &str = "NOCOMPILER_TEST_PUBLICATION_DIR";
        fn stage(dir: &Path, report: &str) -> tempfile::TempDir {
            let stage = tempfile::Builder::new()
                .prefix("run-")
                .tempdir_in(prepare_runs(dir).unwrap())
                .unwrap();
            fs::write(stage.path().join("report.json"), report).unwrap();
            stage
        }
        if let Some(dir) = std::env::var_os(CHILD_DIR) {
            let dir = PathBuf::from(dir);
            let _pending = prepare_publication(stage(&dir, "interrupted"), &dir).unwrap();
            fs::write(dir.join("ready"), "").unwrap();
            loop {
                std::thread::park();
            }
        }

        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let original = publish(stage(root, "original"), root).unwrap();
        let mut child = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "compile::tests::killed_publisher_preserves_current_and_allows_next_run",
            ])
            .env(CHILD_DIR, root)
            .stdout(std::process::Stdio::null())
            .spawn()
            .unwrap();
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
        while !root.join("ready").is_file() && std::time::Instant::now() < deadline {
            assert!(child.try_wait().unwrap().is_none());
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        child.kill().unwrap();
        use std::os::unix::process::ExitStatusExt;
        assert_eq!(child.wait().unwrap().signal(), Some(9));
        assert!(root.join("ready").is_file());
        assert_eq!(
            fs::canonicalize(root.join(CURRENT)).unwrap(),
            original.canonicalize().unwrap()
        );
        let next = publish(stage(root, "next"), root).unwrap();
        assert_eq!(
            fs::canonicalize(root.join(CURRENT)).unwrap(),
            next.canonicalize().unwrap()
        );
    }

    #[test]
    fn output_preflight_rejects_unmanaged_paths() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join(CURRENT), "user file").unwrap();
        fs::write(dir.path().join(RUNS), "user file").unwrap();
        assert!(check_current(dir.path()).is_err());
        assert!(prepare_runs(dir.path()).is_err());
    }

    #[test]
    fn flags_of_the_other_input_kind_are_usage_errors() {
        for (args, needle) in [
            (
                &["a.c", "--function", "f", "--profile", "dev"][..],
                "--profile",
            ),
            (
                &["a.c", "--function", "f", "--llvm-hints"][..],
                "--llvm-hints",
            ),
            (&["--bin", "x", "--function", "f", "-I", "inc"][..], "-I"),
            (
                &["--bin", "x", "--function", "f", "--link", "l.a"][..],
                "--link",
            ),
        ] {
            let (code, message) = execute(args.iter().map(OsString::from).collect()).unwrap_err();
            assert_eq!(code, exit::USAGE, "{message}");
            assert!(message.contains(needle), "{message}");
        }
    }
}
