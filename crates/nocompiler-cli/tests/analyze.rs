//! Binary analysis is available through the analyze namespace.

use std::io::Write;
use std::process::{Command, Stdio};

#[test]
fn analyze_help_lists_toolkit_commands() {
    let help = Command::new(env!("CARGO_BIN_EXE_nocompiler"))
        .args(["analyze", "--help"])
        .output()
        .unwrap();
    assert!(help.status.success());
    let stdout = String::from_utf8(help.stdout).unwrap();
    for command in ["info", "funcs", "disasm", "decompile", "diff", "project"] {
        assert!(
            stdout
                .lines()
                .any(|line| line.split_whitespace().next() == Some(command)),
            "{command}: {stdout}"
        );
    }
    for command in ["safe", "equiv", "verify", "compile"] {
        assert!(
            !stdout
                .lines()
                .any(|line| { line.split_whitespace().next() == Some(command) }),
            "{command}: {stdout}"
        );
    }
}

#[test]
fn top_level_help_contains_only_top_level_commands() {
    let output = run(&["--help"]);
    assert!(output.status.success());
    let help = String::from_utf8(output.stdout).unwrap();
    let commands: Vec<_> = help
        .split_once("Commands:\n")
        .unwrap()
        .1
        .lines()
        .take_while(|line| !line.is_empty())
        // a wrapped description continues on a deeper-indented line
        .filter(|line| line.starts_with("  ") && !line.starts_with("   "))
        .filter_map(|line| line.split_whitespace().next())
        .collect();
    assert_eq!(
        commands,
        [
            "safe",
            "equiv",
            "proof",
            "typed",
            "compile",
            "analyze",
            "archive-check",
            "completions",
            "manpage",
            "help"
        ]
    );
}

#[test]
fn analysis_commands_require_the_namespace() {
    let bin = "/bin/true";
    assert_eq!(run(&["info", bin, "--json"]).status.code(), Some(2));
    assert_eq!(run(&["project", "list"]).status.code(), Some(2));
    let output = run(&["analyze", "info", bin, "--json"]);
    assert!(output.status.success(), "{:?}", output.stderr);
    assert_eq!(json(&output)["schema"], "nocompiler/1");
}

#[test]
fn repl_parses_analysis_commands_without_repeating_the_namespace() {
    let mut repl = Command::new(env!("CARGO_BIN_EXE_nocompiler"))
        .args(["analyze", "repl", "/bin/true"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    repl.stdin
        .take()
        .unwrap()
        .write_all(b"info --json\nquit\n")
        .unwrap();
    let output = repl.wait_with_output().unwrap();
    assert!(output.status.success(), "{:?}", output.stderr);
    assert_eq!(json(&output)["schema"], "nocompiler/1");
}

fn run(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_nocompiler"))
        .args(args)
        .output()
        .unwrap()
}

fn json(output: &std::process::Output) -> serde_json::Value {
    serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", String::from_utf8_lossy(&output.stdout)))
}

#[test]
fn batch_serializes_nested_text_results_and_errors() {
    let output = run(&[
        "analyze",
        "batch",
        "/bin/true",
        "--command",
        "info",
        "--command",
        "sig create",
        "--command",
        "notes list --json",
    ]);
    assert!(output.status.success(), "{:?}", output.stderr);
    let report = json(&output);
    let rows = report["results"].as_array().unwrap();
    assert_eq!(rows.len(), 3);
    assert_eq!(rows[0]["output"]["schema"], "nocompiler/1");
    assert_eq!(rows[1]["status"], 0);
    assert!(
        rows[1]["output"]
            .as_str()
            .unwrap()
            .starts_with("# nocompiler signatures v1")
    );
    assert_eq!(rows[2]["status"], 0);

    let output = run(&[
        "analyze",
        "batch",
        "/bin/true",
        "--command",
        "repl",
        "--command",
        "completions bash",
        "--command",
        "info",
    ]);
    assert_eq!(output.status.code(), Some(2));
    let report = json(&output);
    assert_eq!(report["results"][0]["status"], 2);
    assert_eq!(report["results"][1]["status"], 2);
    assert_eq!(report["results"][2]["status"], 0);
}

#[test]
fn batch_options_are_defaults_and_entry_options_override_them() {
    let output = run(&[
        "analyze",
        "batch",
        "/bin/true",
        "--limit",
        "0",
        "--command",
        "disasm all",
        "--command",
        "disasm all --limit 1 --json",
        "--command",
        "query -- functions",
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report = json(&output);
    assert_eq!(report["results"][0]["output"]["count"], 0);
    assert_eq!(report["results"][1]["output"]["count"], 1);
    assert_eq!(report["results"][2]["status"], 0);
}

#[test]
fn listing_budgets_validate_and_report_only_real_truncation() {
    for (command, invalid) in [
        ("decompile", "--budget=-1"),
        ("disasm", "--budget=NaN"),
        ("disasm", "--budget=inf"),
        ("decompile", "--budget=1e100"),
    ] {
        let output = run(&["analyze", command, "/bin/true", "all", invalid]);
        assert_eq!(output.status.code(), Some(2), "{command} {invalid}");
        assert!(String::from_utf8_lossy(&output.stderr).contains("nonnegative duration"));
    }
    for command in ["disasm", "decompile"] {
        for (option, count, reason) in [
            ("--budget=0", 0, "out of time"),
            ("--limit=1", 1, "out of items"),
        ] {
            let args = ["analyze", command, "/bin/true", "all", option];
            let text = run(&args);
            assert!(text.status.success());
            assert!(String::from_utf8_lossy(&text.stderr).contains(reason));
            let output = run(&[&args[..], &["--json"]].concat());
            assert!(output.status.success());
            let report = json(&output);
            assert_eq!(report["schema"], "nocompiler/1");
            assert_eq!(report["count"], count);
            assert_eq!(report["items"].as_array().unwrap().len(), count);
            assert_eq!(report["truncation"]["reason"], reason);
            assert_eq!(report["truncation"]["done"], count);
            assert!(report["truncation"]["total"].as_u64().unwrap() > count as u64);
        }
        let complete = run(&[
            "analyze",
            command,
            "/bin/true",
            "all",
            "--json",
            "--limit=1000",
        ]);
        assert!(complete.status.success());
        assert!(json(&complete).get("truncation").is_none());
    }
}

#[test]
fn generated_bash_completes_analysis_namespace_and_options() {
    let output = Command::new("bash")
        .args([
            "-c",
            r#"
            source <("$1" completions bash)
            COMP_WORDS=(nocompiler dec)
            COMP_CWORD=1
            _nocompiler
            [[ "${COMPREPLY[*]}" != *decompile* ]] || exit 1
            COMP_WORDS=(nocompiler analyze dec)
            COMP_CWORD=2
            _nocompiler
            [[ "${COMPREPLY[*]}" == decompile ]] || exit 1
            COMP_WORDS=(nocompiler analyze disasm /bin/true all --bud)
            COMP_CWORD=5
            _nocompiler
            [[ "${COMPREPLY[*]}" == --budget ]]
        "#,
            "bash",
            env!("CARGO_BIN_EXE_nocompiler"),
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let zsh = String::from_utf8(run(&["completions", "zsh"]).stdout).unwrap();
    assert!(zsh.contains("analyze)"));
    assert!(zsh.contains("commands=(") && zsh.contains("'decompile'"));
    let fish = String::from_utf8(run(&["completions", "fish"]).stdout).unwrap();
    assert!(fish.contains("completion_path 1 analyze' -a 'decompile'"));
    let man = String::from_utf8(run(&["manpage"]).stdout).unwrap();
    assert!(man.contains(".B analyze decompile\n"));
}
