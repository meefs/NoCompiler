//! Runs every file of tests/corpus/typed and compares each function's verdict with the
//! `#! expect NAME: accept | assumed | external | reject RULE` lines in the file.

use nocompiler_typed::{rv64::asm, rv64::check};
use std::path::PathBuf;

fn corpus_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/corpus/typed")
}

#[test]
fn corpus() {
    let mut files: Vec<PathBuf> = walk(&corpus_dir());
    files.sort();
    assert!(!files.is_empty(), "no corpus files");
    let mut failures = Vec::new();
    let mut n = 0;
    for path in files {
        let src = std::fs::read_to_string(&path).unwrap();
        let name = path
            .strip_prefix(corpus_dir())
            .unwrap()
            .display()
            .to_string();
        let parse_expects = |tag: &str| -> Vec<(String, String)> {
            src.lines()
                .filter_map(|l| l.trim().strip_prefix(tag))
                .filter_map(|l| {
                    l.split_once(':')
                        .map(|(a, b)| (a.trim().to_string(), b.trim().to_string()))
                })
                .collect()
        };
        let expects = parse_expects("#! expect ");
        // the interval rule (S2 as first written, `--loops interval`), kept for comparison
        let expects_interval = parse_expects("#! expect-interval ");
        if expects.is_empty() {
            failures.push(format!("{name}: no '#! expect' line"));
            continue;
        }
        use nocompiler_typed::target::Target;
        match Target::detect(&src) {
            Some(Target::Aarch64) => {
                n += expects.len();
                failures.extend(a64_verdicts(&name, &src, &expects));
                continue;
            }
            Some(Target::Thumb) => {
                n += expects.len();
                failures.extend(thumb_verdicts(&name, &path, &expects));
                continue;
            }
            _ => {}
        }
        let prog = match asm::parse(&src) {
            Ok(p) => p,
            Err(e) => {
                for (f, want) in &expects {
                    n += 1;
                    if want != "reject syntax" {
                        failures.push(format!(
                            "{name}: {f}: expected {want}, got syntax error line {}: {}",
                            e.line, e.msg
                        ));
                    }
                }
                continue;
            }
        };
        let (ck, rep) = check::check_program(&prog, false);
        if !expects_interval.is_empty() {
            let (_, ri) = check::check_program_opts(
                &prog,
                check::Options {
                    record: false,
                    natural_loops: false,
                },
            );
            for (f, want) in &expects_interval {
                n += 1;
                let got = match ri
                    .funcs
                    .iter()
                    .find(|r| r.name == *f)
                    .and_then(|r| r.error.as_ref())
                {
                    Some(e) => format!("reject {}", e.rule.as_str()),
                    None => "accept".into(),
                };
                if got != *want {
                    failures.push(format!(
                        "{name}: {f} (interval): expected {want}, got {got}"
                    ));
                }
            }
        }
        for (f, want) in &expects {
            n += 1;
            let got = if let Some(g) = rep
                .global
                .iter()
                .find(|g| g.msg.contains(&format!("'{f}'")))
            {
                format!("reject {}", g.rule.as_str())
            } else if let Some(r) = rep.funcs.iter().find(|r| r.name == *f) {
                match (&r.error, r.kind) {
                    (Some(e), _) => format!("reject {}", e.rule.as_str()),
                    (None, Some(nocompiler_typed::language::syntax::FnKind::Safe)) => {
                        "accept".into()
                    }
                    (None, Some(nocompiler_typed::language::syntax::FnKind::Unsafe)) => {
                        "assumed".into()
                    }
                    (None, _) => "external".into(),
                }
            } else {
                match ck.sigs.get(f).map(|s| s.kind) {
                    Some(nocompiler_typed::language::syntax::FnKind::Unsafe) => "assumed".into(),
                    Some(nocompiler_typed::language::syntax::FnKind::Extern) => "external".into(),
                    _ => "missing".into(),
                }
            };
            if got != *want {
                let detail = rep
                    .funcs
                    .iter()
                    .find(|r| r.name == *f)
                    .and_then(|r| r.error.as_ref())
                    .map(|e| format!(" (line {}: {})", e.line, e.msg.lines().next().unwrap_or("")))
                    .unwrap_or_default();
                failures.push(format!("{name}: {f}: expected {want}, got {got}{detail}"));
            }
        }
    }
    assert!(
        failures.is_empty(),
        "{} of {n} corpus verdicts differ:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

fn walk(d: &std::path::Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for e in std::fs::read_dir(d).unwrap() {
        let p = e.unwrap().path();
        if p.is_dir() {
            out.extend(walk(&p));
        } else if p.extension().is_some_and(|x| x == "s") {
            out.push(p);
        }
    }
    out
}

/// An AArch64 corpus file: the same `#! expect` lines, through the AArch64 checker.
fn a64_verdicts(name: &str, src: &str, expects: &[(String, String)]) -> Vec<String> {
    use nocompiler_typed::a64;
    let mut out = Vec::new();
    let prog = match a64::parse::parse(src) {
        Ok(p) => p,
        Err(e) => {
            for (f, want) in expects {
                if want != "reject syntax" {
                    out.push(format!(
                        "{name}: {f}: expected {want}, got syntax error line {}: {}",
                        e.line, e.msg
                    ));
                }
            }
            return out;
        }
    };
    let rep = a64::check::check_program(&prog);
    for (f, want) in expects {
        let got = if let Some(g) = rep
            .global
            .iter()
            .find(|g| g.msg.contains(&format!("'{f}'")))
        {
            format!("reject {}", g.rule.as_str())
        } else {
            match rep.funcs.iter().find(|r| r.name == *f) {
                Some(r) => match (&r.error, r.kind) {
                    (Some(e), _) => format!("reject {}", e.rule.as_str()),
                    (None, nocompiler_typed::language::syntax::FnKind::Safe) => "accept".into(),
                    (None, nocompiler_typed::language::syntax::FnKind::Unsafe) => "assumed".into(),
                    (None, _) => "external".into(),
                },
                // a contract without a body: `extern` is external, `unsafe` assumed
                None => match prog.sigs.iter().find(|(s, _)| s.name == *f) {
                    Some((s, _))
                        if s.kind == nocompiler_typed::language::syntax::FnKind::Unsafe =>
                    {
                        "assumed".into()
                    }
                    Some((s, _)) if s.kind != nocompiler_typed::language::syntax::FnKind::Safe => {
                        "external".into()
                    }
                    _ => "missing".into(),
                },
            }
        };
        if got != *want {
            out.push(format!("{name}: {f}: expected {want}, got {got}"));
        }
    }
    out
}

/// Run the Thumb assembly route without an image so this part of the corpus
/// checks Rust verdicts without launching Lean.
fn thumb_verdicts(name: &str, path: &std::path::Path, expects: &[(String, String)]) -> Vec<String> {
    let run = std::process::Command::new(env!("CARGO_BIN_EXE_nocompiler-typed"))
        .arg("check")
        .arg(path)
        .output()
        .expect("run the typed checker");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    expects
        .iter()
        .filter_map(|(function, want)| {
            let rejected = format!("{function}: rejected [");
            let accepted = format!("{function}: checked ");
            // `checked` lines are printed only once every function that is checked has passed;
            // a function left out by the parser makes the exit status 1 on its own.
            let got = if stdout.lines().any(|line| line.starts_with(&accepted)) {
                "accept".into()
            } else {
                stderr
                    .lines()
                    .find_map(|line| {
                        let (rule, _) = line.strip_prefix(&rejected)?.split_once(']')?;
                        Some(format!("reject {rule}"))
                    })
                    .unwrap_or_else(|| "missing".into())
            };
            (got != *want)
                .then(|| format!("{name}: {function}: expected {want}, got {got} ({stderr})"))
        })
        .collect()
}
