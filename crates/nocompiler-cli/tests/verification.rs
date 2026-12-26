use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

fn nc(args: &[&str], code: i32) -> Output {
    let output = Command::new(env!("CARGO_BIN_EXE_nocompiler"))
        .args(args)
        .env("REL_MEM", "4G")
        .env("KERNEL_MEM", "4G")
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(code),
        "{args:?}\n{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

fn report(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout).unwrap()
}

struct Temp(PathBuf);

impl Temp {
    fn new(name: &str) -> Self {
        static NEXT_DIR: AtomicUsize = AtomicUsize::new(0);
        loop {
            let sequence = NEXT_DIR.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!(
                "nocompiler-cli-{name}-{}-{sequence}",
                std::process::id()
            ));
            match std::fs::create_dir(&dir) {
                Ok(()) => return Self(dir),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("create {}: {error}", dir.display()),
            }
        }
    }

    fn path(&self, name: &str) -> String {
        self.0.join(name).into_os_string().into_string().unwrap()
    }
}

impl Drop for Temp {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn verification_usage_is_checked_before_inputs_are_opened() {
    for name in ["safe", "equiv"] {
        let output = nc(&[name, "--help"], 0);
        let help = String::from_utf8(output.stdout).unwrap();
        assert!(help.contains("check") && help.contains("prove"), "{help}");
        assert!(
            String::from_utf8(nc(&[name, "prove", "-h"], 0).stdout)
                .unwrap()
                .contains("--mem")
        );
    }
    // A linked proof needs both --image and --export-lean.
    nc(&["safe", "prove", "missing.s", "--image", "a.elf"], 2);
    nc(
        &[
            "safe",
            "prove",
            "missing.s",
            "--image",
            "a.elf",
            "--export-lean",
            "A.lean",
            "--mem",
            "4G",
        ],
        2,
    );
    nc(&["safe", "prove", "missing.s", "--certs"], 2);
    nc(
        &["safe", "prove", "missing.s", "--ledger-from", "rows.jsonl"],
        2,
    );
    nc(
        &[
            "safe",
            "prove",
            "missing.s",
            "--mem",
            "99999999999999999999G",
        ],
        2,
    );
    nc(&["equiv", "prove", "l.s", "r.s", "--strategy=nonsense"], 2);
    nc(&["equiv", "prove", "l.s", "r.s", "--timeout", "--keep"], 2);
    nc(&["equiv", "dev", "solvers", "extra"], 2);
    nc(&["equiv", "dev", "link", "l.s", "dir", "../tag"], 2);
    nc(
        &[
            "equiv",
            "cert",
            "convert",
            "--to",
            "text",
            "file",
            "--labels-right",
        ],
        2,
    );
    nc(
        &[
            "equiv", "cert", "explore", "c", "--elf", "e", "--side", "Left",
        ],
        2,
    );
    let pair = [
        "equiv",
        "dev",
        "check-ranges",
        "--left=missing:0:4",
        "--right=missing:0:4",
    ];
    for flag in [
        "--outs=10,nonsense",
        "--outs=32",
        "--range=a0:0:5:extra",
        "--bound=oops",
    ] {
        nc(&[&pair[..], &[flag]].concat(), 2);
    }
    nc(&pair, 3);
    nc(
        &[
            "equiv",
            "cert",
            "infer",
            "--left=missing:0xfffffffffffffff0:32",
            "--right=missing:0:4",
        ],
        2,
    );
    let result = report(&nc(
        &["equiv", "prove", "missing.s:f", "other.s", "--target=rv64"],
        3,
    ));
    assert_eq!(result["status"], "invalid-input");
}

/// The command groups and their verbs; the old spellings are usage errors.
#[test]
fn regrouped_commands_and_their_aliases() {
    let help = |args: &[&str]| String::from_utf8(nc(args, 0).stdout).unwrap();
    for (group, verbs) in [
        ("safe", &["check", "prove"][..]),
        ("equiv", &["check", "prove", "cert"]),
        ("proof", &["export", "check", "inspect"]),
        (
            "typed",
            &["skeleton", "annotate", "verify-text", "image-proof"],
        ),
    ] {
        let text = help(&[group, "--help"]);
        for verb in verbs {
            assert!(text.contains(verb), "{group}: {verb}\n{text}");
        }
    }
    let top = help(&["--help"]);
    assert!(!top.contains("\n  verify "), "{top}");
    let equiv = help(&["equiv", "prove", "--help"]);
    for option in ["--scope", "--property", "--function"] {
        assert!(equiv.contains(option), "{option}\n{equiv}");
    }
    let cert = help(&["equiv", "cert", "--help"]);
    for verb in ["infer", "explore", "replay", "explain", "convert", "refute"] {
        assert!(cert.contains(verb), "{verb}\n{cert}");
    }
    // The developer tools are hidden, and there.
    assert!(!help(&["equiv", "--help"]).contains("\n  dev "));
    help(&["equiv", "dev", "solvers", "--help"]);
    // The old spellings are gone: each is a usage error, not a silent rewrite.
    for old in [
        &["verify", "--help"][..],
        &["replace", "prove", "--help"],
        &["replace", "export", "--help"],
        &["safe", "link", "--help"],
        &["safe", "skeleton", "--help"],
        &["safe", "annotate", "--help"],
        &["safe", "verify-text", "--help"],
        &["safe", "image-proof", "--help"],
        &["equiv", "l4", "--help"],
        &["equiv", "verify", "--help"],
        &["equiv", "infer", "--help"],
        &["equiv", "export", "--help"],
        &["export", "--help"],
        &["equiv", "check", "l.s", "r.s", "--prove"],
        &["equiv", "prove", "l.s", "r.s", "--dag"],
        &["equiv", "prove", "l.s", "r.s", "--no-dag"],
        &["equiv", "prove", "l.s", "r.s", "--bv"],
        &[
            "equiv",
            "prove",
            "a.elf",
            "c.s",
            "--function",
            "f",
            "--hot-patch",
        ],
        &["equiv", "cert", "to-lean", "f"],
        &["safe", "check", "a.s", "--prove"],
    ] {
        nc(old, 2);
    }
    // `safe check` over a group: single-file options are refused there.
    nc(&["safe", "check", "a.s", "b.s", "--ledger", "l.json"], 2);
    // A proof command never succeeds without a checked proof: bad targets are invalid input,
    // `--for` needs the candidate, `inspect` needs a theorem.
    let result = report(&nc(&["proof", "export", "a.elf"], 3));
    assert_eq!(result["status"], "not-established");
    let result = report(&nc(&["proof", "export", "missing.elf:f", "c.s"], 3));
    assert_eq!(result["reason"], "invalid-input");
    // `proof export -o` writes one Lean file, from a readable ELF.
    let result = report(&nc(
        &["proof", "export", "missing.elf:f", "-o", "Gen.lean"],
        3,
    ));
    assert_eq!(result["reason"], "invalid-input");
    let result = report(&nc(
        &["proof", "export", "missing.elf:f", "-o", "1x.lean"],
        3,
    ));
    assert_eq!(result["reason"], "invalid-input");
    nc(
        &["proof", "export", "a.elf:f", "-o", "G.lean", "--modules"],
        2,
    );
    // a function option at program scope, a program option for two functions: usage errors
    nc(
        &[
            "equiv",
            "prove",
            "a.elf",
            "c.s",
            "--function",
            "f",
            "--outs",
            "a1",
        ],
        2,
    );
    nc(&["equiv", "check", "l.s", "r.s", "--scope", "program"], 2);
    nc(
        &[
            "proof",
            "check",
            "P.lean",
            "--theorem",
            "T",
            "--for",
            "a.elf:f",
        ],
        2,
    );
    nc(
        &[
            "proof",
            "check",
            "P.lean",
            "--theorem",
            "T",
            "--candidate",
            "c.s",
        ],
        2,
    );
    nc(&["proof", "inspect", "P.lean"], 2);
    let result = report(&nc(
        &[
            "proof",
            "check",
            "P.lean",
            "--theorem",
            "T",
            "--for",
            "missing.elf:f",
            "--candidate",
            "c.s",
        ],
        3,
    ));
    assert_eq!(result["reason"], "invalid-input");
    // `equiv prove` requires the theorem, `equiv check` never asks for one; with a missing
    // input both stop before any checker runs.
    let result = report(&nc(&["equiv", "check", "missing.s:f", "other.s"], 3));
    assert_eq!(result["status"], "invalid-input");
    let result = report(&nc(&["equiv", "prove", "missing.s:f", "other.s"], 3));
    assert_eq!(result["status"], "invalid-input");
}

/// Whether `lake` runs and the Lean library is built. Tests that ask Lean skip without them
/// (the Rust-only `test` CI job), unless NOCOMPILER_REQUIRE_LEAN or
/// NOCOMPILER_REQUIRE_SAFETY_ORACLES is set: a job with Lean must not skip.
fn lean_ready(test: &str) -> bool {
    let lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let lake = Command::new("lake")
        .current_dir(&lean)
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    let built = lean.join(".lake/build/lib/lean/NoCompiler.olean").is_file();
    let reason = match (lake, built) {
        (true, true) => return true,
        (false, _) => "cannot run lake --version",
        (true, false) => "the Lean library is not built",
    };
    assert!(
        std::env::var_os("NOCOMPILER_REQUIRE_LEAN").is_none()
            && std::env::var_os("NOCOMPILER_REQUIRE_SAFETY_ORACLES").is_none(),
        "{test}: {reason}"
    );
    eprintln!("SKIPPED {test}: {reason}");
    false
}

/// `proof check` reports `proved` only for a theorem Lean accepts with the standard axioms.
#[test]
fn proof_check_audits_axioms() {
    if !lean_ready("proof_check_audits_axioms") {
        return;
    }
    let dir = Temp::new("proof-check");
    let good = dir.path("Good.lean");
    std::fs::write(&good, "theorem good : 1 + 1 = 2 := rfl\n").unwrap();
    let r = report(&nc(&["proof", "check", &good, "--theorem", "good"], 0));
    assert_eq!(r["status"], "proved");
    assert_eq!(r["proof"]["axioms"], serde_json::json!([]));
    assert!(r["artifacts"].to_string().contains("sha256"), "{r}");
    // `#exit` ends only the proof's own module; the audit runs on its own.
    let exit = dir.path("Exit.lean");
    std::fs::write(
        &exit,
        "theorem early : True := trivial\n#exit\nthis is not Lean\n",
    )
    .unwrap();
    assert_eq!(
        report(&nc(&["proof", "check", &exit, "--theorem", "early"], 0))["status"],
        "proved"
    );

    let bad = dir.path("Bad.lean");
    std::fs::write(
        &bad,
        "theorem holey : 1 = 1 := by sorry\n\
         axiom cheat : False\n\
         theorem bogus : 1 = 2 := cheat.elim\n\
         def notThm : Nat := 0\n",
    )
    .unwrap();
    for theorem in ["holey", "bogus", "notThm", "missing"] {
        let r = report(&nc(&["proof", "check", &bad, "--theorem", theorem], 1));
        assert_eq!(r["status"], "not-established", "{theorem}: {r}");
        if matches!(theorem, "holey" | "bogus") {
            assert_eq!(r["reason"], "audit-failed", "{theorem}: {r}");
        }
    }
    // A file that does not compile is not established either.
    let broken = dir.path("Broken.lean");
    std::fs::write(&broken, "theorem t : 1 = 2 := rfl\n").unwrap();
    let r = report(&nc(&["proof", "check", &broken, "--theorem", "t"], 1));
    assert_eq!(r["reason"], "build-failed");
    // `inspect` reports what the audit found, without a verdict.
    let inspected = report(&nc(&["proof", "inspect", &bad, "--theorem", "bogus"], 0));
    assert_eq!(inspected["status"], "inspected");
    assert!(
        inspected["audit"]["axioms"].to_string().contains("cheat"),
        "{inspected}"
    );
}

/// A vacuous precondition is accepted, and said to be vacuous.
#[test]
fn safe_check_warns_about_an_unsatisfiable_precondition() {
    let dir = Temp::new("vacuous");
    let source = dir.path("vacuous.s");
    std::fs::write(
        &source,
        "#: fn f [x] in a0: int(x) where x < 3, 5 < x out a0: int stack 0\n\
         #: extern fn g [] stack 0\n\
         \t.text\n\t.globl f\nf:\n\tret\n",
    )
    .unwrap();
    let stderr = String::from_utf8(nc(&["safe", "check", &source], 0).stderr).unwrap();
    assert!(
        stderr.contains("precondition of `f` is unsatisfiable"),
        "{stderr}"
    );
    assert!(stderr.contains("assumed, not checked: g"), "{stderr}");
}

#[test]
fn thumb_safe_check_accept_reject_and_prove() {
    if !lean_ready("thumb_safe_check_accept_reject_and_prove") {
        return;
    }
    let dir = Temp::new("thumb-safe");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let example = root.join("examples/typed/thumb/copy_pair.lean");
    let elf = root.join("tests/fixtures/armv7em/kernels-cortex-m7.elf");

    // Accept via Lean checker against the linked Cortex-M7 ELF32 image (target auto-detected from ELF32).
    let ledger = dir.path("copy_pair.json");
    nc(
        &[
            "safe",
            "check",
            example.to_str().unwrap(),
            "--image",
            elf.to_str().unwrap(),
            "--ledger",
            &ledger,
        ],
        0,
    );
    let result: Value = serde_json::from_slice(&std::fs::read(&ledger).unwrap()).unwrap();
    assert_eq!(result["schema_version"], 1);
    assert_eq!(result["target"], "thumb");
    assert_eq!(result["checker_status"], "accepted");
    assert_eq!(result["status"], "checker-accepted");

    // Negative case: source borrow one byte short (7 instead of 8) -> Lean Fn.check rejects (exit 1).
    let bad_lean = dir.path("bad_short.lean");
    let bad_src = std::fs::read_to_string(&example)
        .unwrap()
        .replace("bytes 1 8 .ro", "bytes 1 7 .ro");
    std::fs::write(&bad_lean, bad_src).unwrap();
    let bad_ledger = dir.path("bad_short.json");
    nc(
        &[
            "safe",
            "check",
            &bad_lean,
            "--target",
            "thumbv7em",
            "--image",
            elf.to_str().unwrap(),
            "--ledger",
            &bad_ledger,
        ],
        1,
    );
    let bad_res: Value = serde_json::from_slice(&std::fs::read(&bad_ledger).unwrap()).unwrap();
    assert_eq!(bad_res["target"], "thumb");
    assert_eq!(bad_res["checker_status"], "rejected");
    assert_eq!(bad_res["status"], "checker-rejected");

    // End-to-end Lean kernel proof (`Fn.check_sound`, standard axioms) against the real Cortex-M7 ELF32.
    let export = dir.path("copy_pair_out.lean");
    let proved_ledger = dir.path("copy_pair_proved.json");
    nc(
        &[
            "safe",
            "prove",
            example.to_str().unwrap(),
            "--image",
            elf.to_str().unwrap(),
            "--export-lean",
            &export,
            "--ledger",
            &proved_ledger,
        ],
        0,
    );
    let proved: Value = serde_json::from_slice(&std::fs::read(&proved_ledger).unwrap()).unwrap();
    assert_eq!(proved["target"], "thumb");
    assert_eq!(proved["status"], "proved");
    assert_eq!(proved["functions"][0]["status"], "proved");
}

#[test]
fn thumb_safe_link_exports_kernel_point_certificates() {
    if !lean_ready("thumb_safe_link_exports_kernel_point_certificates") {
        return;
    }
    let dir = Temp::new("thumb-link");
    let caller = dir.path("caller.s");
    let callee = dir.path("callee.s");
    let elf = dir.path("linked.elf");
    let export = dir.path("Linked.lean");
    let declaration = "#: fn inc [x] in r0: int(x) out r0: int(x + 1) stack 0";
    std::fs::write(
        &caller,
        format!(
            "{declaration}\n#: fn call_inc [x] in r0: int(x) out r0: int(x + 1) stack 8
\
         .syntax unified
.thumb
.globl call_inc
.thumb_func
.type call_inc,%function
\
         call_inc:
push {{r4, lr}}
bl inc
pop {{r4, pc}}
.size call_inc, .-call_inc
"
        ),
    )
    .unwrap();
    std::fs::write(
        &callee,
        format!(
            "{declaration}
.syntax unified
.thumb
.globl inc
.thumb_func
.type inc,%function
inc:
adds r0, #1
bx lr
.size inc, .-inc
"
        ),
    )
    .unwrap();

    let mut objects = Vec::new();
    for (source, name) in [(&caller, "caller"), (&callee, "callee")] {
        let assembly = dir.path(&format!("{name}-untyped.s"));
        let contents = std::fs::read_to_string(source).unwrap();
        let assembly_text = contents
            .lines()
            .filter(|line| !line.starts_with("#:"))
            .collect::<Vec<_>>()
            .join(
                "
",
            );
        std::fs::write(&assembly, assembly_text).unwrap();
        let object = dir.path(&format!("{name}.o"));
        let output = Command::new("clang")
            .args(["--target=armv7em-none-eabi", "-c", &assembly, "-o", &object])
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        objects.push(object);
    }
    let output = Command::new("ld.lld")
        .args(["--entry=call_inc", "-Ttext=0x10000", "-o", &elf])
        .args(&objects)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );

    let report = nc(
        &[
            "safe",
            "prove",
            &caller,
            &callee,
            "--image",
            &elf,
            "--certs",
            "--export-lean",
            &export,
        ],
        0,
    );
    let stdout = String::from_utf8(report.stdout).unwrap();
    assert!(stdout.contains(".program_ok (axioms:"));
    let certificate = std::fs::read_to_string(format!("{export}.certs.lean")).unwrap();
    assert!(certificate.contains("cert_fn_call_inc : fn_call_inc.check"));
    assert!(certificate.contains("by nocompiler_check"));
    assert!(certificate.contains("cert_call_1"));
    assert!(certificate.contains("Prog.check_sound program"));
    assert!(
        !std::fs::read_to_string(&export)
            .unwrap()
            .contains("by decide +kernel")
    );

    let different = std::fs::read_to_string(&caller).unwrap().replacen(
        "int(x + 1) stack 0",
        "int(x + 2) stack 0",
        1,
    );
    std::fs::write(&caller, different).unwrap();
    let rejected = nc(&["safe", "check", "--target", "thumb", &caller, &callee], 1);
    let diagnostic = String::from_utf8(rejected.stderr).unwrap();
    assert!(diagnostic.contains("multiple signatures for 'inc'"));
}

#[test]
fn thumb_equiv_prove_elf32_and_asm() {
    if !lean_ready("thumb_equiv_prove_elf32_and_asm") {
        return;
    }
    let dir = Temp::new("thumb-equiv");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let m4 = root.join("tests/fixtures/armv7em/kernels-cortex-m4.elf");
    let m7 = root.join("tests/fixtures/armv7em/kernels-cortex-m7.elf");

    // Linked ELF32 straight-line pair (Cortex-M4 vs Cortex-M7 `init_pair`), kernel-proved.
    let res = report(&nc(
        &[
            "equiv",
            "prove",
            &format!("{}:init_pair", m4.display()),
            &format!("{}:init_pair", m7.display()),
            "--outs",
            "r0,r1,r2,r3,r12,lr",
            "--zone",
            "0",
            "--kernel-only",
        ],
        0,
    ));
    assert_eq!(res["target"], "thumb");
    assert_eq!(res["status"], "proved");
    assert_eq!(res["mode"], "kernel");
    assert_eq!(res["verdict"], "accept");

    // Linked ELF32 loop pair (`sum_words`) with `--infer lean`, `--kernel-only`.
    let res = report(&nc(
        &[
            "equiv",
            "prove",
            &format!("{}:sum_words", m4.display()),
            &format!("{}:sum_words", m7.display()),
            "--outs",
            "r0",
            "--zone",
            "0",
            "--infer",
            "lean",
            "--kernel-only",
        ],
        0,
    ));
    assert_eq!(res["target"], "thumb");
    assert_eq!(res["status"], "proved");
    assert_eq!(res["mode"], "kernel");
    assert_eq!(res["nodes"], 1);

    // Negative ELF32 pair (`sat_add` vs `mac16`): rejected.
    let res = report(&nc(
        &[
            "equiv",
            "prove",
            &format!("{}:sat_add", m4.display()),
            &format!("{}:mac16", m7.display()),
            "--outs",
            "r0",
            "--zone",
            "0",
        ],
        1,
    ));
    assert_eq!(res["target"], "thumb");
    assert_eq!(res["verdict"], "reject");

    // Thumb assembly pair assembled via clang + ld.lld and kernel-proved.
    let left_s = dir.path("left.s");
    let right_s = dir.path("right.s");
    std::fs::write(
        &left_s,
        ".syntax unified\n.thumb\n.globl add2\n.thumb_func\nadd2:\n  adds r0, r0, r1\n  adds r0, r0, #1\n  bx lr\n",
    )
    .unwrap();
    std::fs::write(
        &right_s,
        ".syntax unified\n.thumb\n.globl add2\n.thumb_func\nadd2:\n  adds r0, r0, #1\n  adds r0, r0, r1\n  bx lr\n",
    )
    .unwrap();
    let res = report(&nc(
        &[
            "equiv",
            "prove",
            &format!("{left_s}:add2"),
            &format!("{right_s}:add2"),
            "--target",
            "thumb",
            "--outs",
            "r0",
            "--zone",
            "0",
            "--kernel-only",
        ],
        0,
    ));
    assert_eq!(res["target"], "thumb");
    assert_eq!(res["status"], "proved");
    assert_eq!(res["mode"], "kernel");
}

/// Native mode on a typed AArch64 pair: the sampled certificate's entry facts (buffer no-wrap
/// bounds) are not implied by the signatures, so it is minimized before Stage 2 and the total
/// theorem holds with only the per-part `native_decide` axioms (it failed at `pre_ok` before).
#[test]
fn a64_typed_equiv_native_minimizes_entry_facts() {
    if !lean_ready("a64_typed_equiv_native_minimizes_entry_facts") {
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let res = report(&nc(
        &[
            "equiv",
            "prove",
            root.join("examples/equivalence/a64/sum.s")
                .to_str()
                .unwrap(),
            root.join("examples/equivalence/a64/sum_idx.s")
                .to_str()
                .unwrap(),
            "--outs",
            "x0",
        ],
        0,
    ));
    assert_eq!(res["target"], "aarch64");
    assert_eq!(res["mode"], "native");
    assert_eq!(res["status"], "proved");
    assert_eq!(res["proof"], "total-left");
    for ax in res["axioms"].as_array().unwrap() {
        let ax = ax.as_str().unwrap();
        assert!(
            ["propext", "Classical.choice", "Quot.sound"].contains(&ax)
                || ax.contains("._native.native_decide."),
            "{ax}"
        );
    }
}

/// SDOT by element on bytes loaded whole against SDOT on LD1R broadcasts: the bytes of a lane
/// LD1R loaded (a masked 32-bit load) meet the same bytes loaded by `ldr d` (`cutT`). The same
/// pair with the wrong element is not proved.
#[test]
fn a64_dot_by_element_meets_ld1r_broadcast() {
    if !lean_ready("a64_dot_by_element_meets_ld1r_broadcast") {
        return;
    }
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/equivalence/a64");
    let left = format!("{}:f", dir.join("dot_bcast_l.s").display());
    for (right, code, status) in [
        ("dot_elem_r.s", 0, "proved"),
        ("dot_elem_wrong.s", 1, "unknown"),
    ] {
        let right = format!("{}:f", dir.join(right).display());
        let res = report(&nc(
            &["equiv", "prove", &left, &right, "--target", "aarch64"],
            code,
        ));
        assert_eq!(res["status"], status, "{right}");
    }
}

#[test]
fn checker_ledgers_share_the_result_envelope() {
    let dir = Temp::new("ledger");
    let ledger = dir.path("ledger.json");
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/typed");
    for (source, alias, target) in [
        ("sum.s", "rv64", "riscv64"),
        ("a64/sum.s", "arm64", "aarch64"),
    ] {
        let source = examples.join(source);
        nc(
            &[
                "safe",
                "check",
                source.to_str().unwrap(),
                "--target",
                alias,
                "--ledger",
                &ledger,
            ],
            0,
        );
        let result: Value = serde_json::from_slice(&std::fs::read(&ledger).unwrap()).unwrap();
        assert_eq!(result["schema_version"], 1);
        assert_eq!(result["target"], target);
        assert_eq!(result["checker_status"], "accepted");
        assert_eq!(result["status"], "checker-accepted");
        assert!(result.get("proof_attempt").is_none());
    }
}

#[test]
fn safe_prove_reports_missing_input_and_output_errors() {
    let dir = Temp::new("prove-input");
    let missing = dir.path("missing.s");
    let result = report(&nc(&["safe", "prove", &missing], 3));
    assert_eq!(result["result"], "invalid-input");
    nc(
        &[
            "safe",
            "prove",
            &missing,
            "--out",
            &dir.path("absent/rows.jsonl"),
        ],
        3,
    );
    let rows = dir.path("rows.jsonl");
    std::fs::write(&rows, "{invalid}\n").unwrap();
    nc(
        &[
            "safe",
            "prove",
            &missing,
            "--ledger-from",
            &rows,
            "--ledger",
            &dir.path("ledger.json"),
        ],
        3,
    );
}

#[test]
fn linked_ranges_and_relational_reports() {
    if !["clang", "ld.lld"].iter().all(|tool| {
        Command::new(tool)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
    }) {
        eprintln!("SKIPPED: clang or ld.lld unavailable");
        return;
    }
    let dir = Temp::new("relational");
    let rv = dir.path("one.s");
    let different = dir.path("two.s");
    let arm = dir.path("arm.s");
    std::fs::write(
        &rv,
        ".text\n.globl f\n.type f,@function\nf:\naddi a0, zero, 1\nret\n.size f, .-f\n",
    )
    .unwrap();
    std::fs::write(
        &different,
        ".text\n.globl f\n.type f,@function\nf:\naddi a0, zero, 2\nret\n.size f, .-f\n",
    )
    .unwrap();
    std::fs::write(
        &arm,
        ".text\n.globl f\n.type f,@function\nf:\nmov x0, #1\nret\n.size f, .-f\n",
    )
    .unwrap();
    for (source, target) in [(&rv, "riscv64"), (&arm, "aarch64")] {
        let spec = format!("{source}:f");
        let result = report(&nc(
            &[
                "equiv",
                "check",
                &spec,
                &spec,
                "--sides",
                "--keep",
                &dir.path(target),
            ],
            0,
        ));
        assert_eq!(result["target"], target);
        assert_eq!(result["status"], "sides");
        assert!(result["sides"]["L"]["entry"].is_number());
        let elf = result["sides"]["L"]["elf"].as_str().unwrap();
        let wrong_target = if target == "riscv64" { "arm64" } else { "rv64" };
        let mismatch = nc(
            &[
                "safe",
                "check",
                source,
                "--image",
                elf,
                "--target",
                wrong_target,
            ],
            3,
        );
        assert!(String::from_utf8_lossy(&mismatch.stderr).contains("expected"));
    }
    let link = |source: &str, tag: &str| {
        let out = nc(
            &[
                "equiv",
                "dev",
                "link",
                &format!("{source}:f"),
                &dir.path("linked"),
                tag,
            ],
            0,
        );
        String::from_utf8(out.stdout).unwrap().trim().to_owned()
    };
    let left = link(&rv, "left");
    let right = link(&different, "right");
    let check = |right: &str, code| {
        report(&nc(
            &[
                "equiv",
                "dev",
                "check-ranges",
                "--left",
                &left,
                "--right",
                right,
                "--outs=a0",
                "--json",
            ],
            code,
        ))
    };
    assert_eq!(check(&left, 0)["status"], "checker-accepted");
    assert_eq!(check(&right, 1)["status"], "unknown");
    let sampled = report(&nc(
        &[
            "equiv", "cert", "infer", "--left", &left, "--right", &right, "--json",
        ],
        1,
    ));
    assert_eq!(sampled["status"], "sampled-divergence");
    assert!(
        sampled["sampled_divergence"]
            .as_str()
            .unwrap()
            .contains("differs on")
    );
}

struct SafetyOracle {
    lean: PathBuf,
    dir: Temp,
    target: &'static str,
}

impl SafetyOracle {
    fn new(target: &'static str, checker: &str) -> Option<Self> {
        let lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
        let tools = ["clang", "ld.lld", "lake"];
        let missing = tools.iter().find(|tool| {
            !Command::new(tool)
                .current_dir(&lean)
                .arg("--version")
                .output()
                .is_ok_and(|o| o.status.success())
        });
        let library = lean.join(format!(
            ".lake/build/lib/lean/NoCompiler/{checker}/Soundness/Prog.olean"
        ));
        let unavailable = missing
            .map(|tool| format!("cannot run {tool} --version"))
            .or_else(|| (!library.is_file()).then(|| format!("missing {}", library.display())));
        if let Some(reason) = unavailable {
            assert!(
                std::env::var_os("NOCOMPILER_REQUIRE_SAFETY_ORACLES").is_none(),
                "{reason}"
            );
            eprintln!("SKIPPED {target} safety oracle: {reason}");
            return None;
        }
        Some(Self {
            lean,
            dir: Temp::new(target),
            target,
        })
    }

    fn source(&self) -> String {
        self.dir.path("case.s")
    }

    fn link(&self, asm: &str) {
        let target = self.target;
        let source = self.source();
        let object = self.dir.path("case.o");
        let elf = self.dir.path("case.elf");
        std::fs::write(&source, asm).unwrap();
        let march = if target == "riscv64" {
            "-march=rv64im"
        } else {
            "-march=armv8-a"
        };
        for output in [
            Command::new("clang")
                .args(["-target", target, march, "-c", &source, "-o", &object])
                .output()
                .unwrap(),
            Command::new("ld.lld")
                .args(["--no-relax", "--entry=0", "-o", &elf, &object])
                .output()
                .unwrap(),
        ] {
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }

    fn prove(&self, certs: bool, exit: i32) -> Value {
        let source = self.source();
        let elf = self.dir.path("case.elf");
        let export = self.dir.path("Case.lean");
        let ledger = self.dir.path("ledger.json");
        let mut args = vec![
            "safe",
            "prove",
            &source,
            "--target",
            self.target,
            "--image",
            &elf,
            "--export-lean",
            &export,
            "--ledger",
            &ledger,
            "--lean-dir",
            self.lean.to_str().unwrap(),
        ];
        if certs {
            args.push("--certs");
        }
        nc(&args, exit);
        serde_json::from_slice(&std::fs::read(&ledger).unwrap()).unwrap()
    }
}

fn safety_evidence<'a>(
    report: &'a Value,
    name: &str,
    kind: &str,
    theorem: &str,
    statement: &str,
) -> &'a Value {
    let f = report["functions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["name"] == name)
        .unwrap();
    assert_eq!(f["status"], "proved");
    let e = &f["evidence"];
    assert_eq!(e["kind"], kind);
    assert!(e["theorem"].as_str().unwrap().ends_with(theorem), "{e}");
    // The proof mode's policy: the standard axioms, plus the native ones unless kernel-only.
    let axioms: Vec<String> = e["axioms"]
        .as_array()
        .unwrap()
        .iter()
        .map(|a| a.as_str().unwrap().to_owned())
        .collect();
    assert!(nocompiler_proof::axioms::accepted(&axioms), "{axioms:?}");
    let module = std::fs::read_to_string(e["lean_module"].as_str().unwrap()).unwrap();
    assert!(module.contains(&format!("theorem {theorem} ")), "{module}");
    assert!(module.contains(statement), "{module}");
    e
}

#[test]
fn rv64_safety_proof_excludes_a_call_without_a_contract() {
    let Some(oracle) = SafetyOracle::new("riscv64", "ISA/RV64/Typed/Checker") else {
        return;
    };
    let source = "#: partial fn f [x] in a0: int(x) stack 0\n\
        .text\n.globl f\n.type f,@function\nf:\n\
        beq a0, a0, .Lreturn\ncall panic_without_contract\n\
        .Lreturn:\nret\n.size f, .-f\n\
        .section .text.panic,\"ax\"\npanic_without_contract:\nret\n";
    oracle.link(source);
    for certs in [false, true] {
        let report = oracle.prove(certs, 0);
        let evidence = safety_evidence(&report, "f", "partial", "meets_f", "MeetsP code");
        assert_eq!(evidence["assumes"], serde_json::json!([]));
    }

    oracle.link(&source.replace("beq a0, a0", "bne a0, a0"));
    let report = oracle.prove(false, 1);
    assert_eq!(report["functions"][0]["status"], "rejected");
    assert!(report["functions"][0]["evidence"].is_null());
}

#[test]
fn safety_oracles_rv64() {
    let Some(oracle) = SafetyOracle::new("riscv64", "ISA/RV64/Typed/Checker") else {
        return;
    };
    // The only instruction jumps to itself.
    let spin = "#: partial fn spin [n] in a0: int(n) stack 0\n\
        .text\n.globl spin\n.type spin,@function\nspin:\n\
        .Lspin: #: inv a0: int\n    j .Lspin\n.size spin, .-spin\n";
    let returning = "#: partial fn answer [] out a0: int(7) stack 0\n\
        .text\n.globl answer\n.type answer,@function\nanswer:\n\
        addi a0, zero, 7\nret\n.size answer, .-answer\n";
    let invalid = "#: partial fn bad [] stack 0\n\
        .text\n.globl bad\n.type bad,@function\nbad:\n\
        ld a0, 0(zero)\nret\n.size bad, .-bad\n";

    oracle.link(&format!("{spin}{returning}"));
    for certs in [false, true] {
        let report = oracle.prove(certs, 0);
        assert_eq!(report["proof_attempt"]["status"], "proved");
        for name in ["spin", "answer"] {
            let statement = if certs {
                "MeetsP code [(fnc_"
            } else {
                "MeetsP code [(fn_"
            };
            let evidence = safety_evidence(
                &report,
                name,
                "partial",
                &format!("meets_{name}"),
                statement,
            );
            assert_eq!(evidence["assumes"], serde_json::json!([]));
            let path = if certs {
                "Case.lean.certs.lean"
            } else {
                "Case.lean"
            };
            assert_eq!(evidence["lean_module"], oracle.dir.path(path));
        }
    }

    oracle.link(invalid);
    let report = oracle.prove(false, 1);
    assert_eq!(report["proof_attempt"]["status"], "blocked");
    assert_eq!(report["functions"][0]["status"], "rejected");
    assert!(report["functions"][0]["evidence"].is_null());

    oracle.link(&format!("{returning}{invalid}"));
    let report = oracle.prove(false, 1);
    assert_eq!(report["status"], "checker-rejected");
    assert_eq!(report["functions"][1]["status"], "rejected");
    assert!(report["functions"][1]["evidence"].is_null());
    assert_eq!(report["proof_attempt"]["status"], "proved");
    safety_evidence(&report, "answer", "partial", "meets_answer", "MeetsP code");

    // Accepted annotations for which the linked image supplies no kernel evidence.
    // Keep the assembly accepted while substituting an invalid instruction in the image.
    let both = format!("{spin}{returning}");
    oracle.link(&both.replace("addi a0, zero, 7", "unimp"));
    std::fs::write(oracle.source(), &both).unwrap();
    for certs in [false, true] {
        let report = oracle.prove(certs, 1);
        assert_eq!(report["checker_status"], "accepted");
        assert_eq!(report["status"], "unknown");
        assert_eq!(report["proof_attempt"]["status"], "failed");
        let functions = report["functions"].as_array().unwrap();
        let answer = functions.iter().find(|f| f["name"] == "answer").unwrap();
        assert_eq!(answer["status"], "checked");
        assert!(answer["evidence"].is_null());
        let evidence = safety_evidence(&report, "spin", "partial", "meets_spin", "MeetsP code");
        let path = evidence["lean_module"].as_str().unwrap();
        assert!(path.contains(".leaf-"), "{path}");
        let standalone = std::fs::read_to_string(path).unwrap();
        assert!(!standalone.contains("theorem meets_answer"));
        assert!(!standalone.contains("theorem chk_answer"));
        let export = std::fs::read_to_string(oracle.dir.path("Case.lean")).unwrap();
        let code_line = |line: &&str| {
            line.starts_with("private def linkedCodeWords") || line.starts_with("def code :")
        };
        assert!(
            standalone
                .lines()
                .filter(code_line)
                .eq(export.lines().filter(code_line))
        );
    }

    oracle.link(&returning.replace("addi a0, zero, 7", "addi a0, zero, 8"));
    let report = oracle.prove(false, 1);
    assert_eq!(report["functions"][0]["status"], "rejected");
    assert!(report["functions"][0]["evidence"].is_null());

    oracle.link(spin);
    std::fs::write(oracle.source(), returning).unwrap();
    let report = oracle.prove(false, 1);
    assert_eq!(report["proof_attempt"]["status"], "blocked");
    assert!(
        report["proof_attempt"]["reason"]
            .as_str()
            .unwrap()
            .contains("absent")
    );

    let total = returning.replace("partial fn", "fn");
    oracle.link(&format!("{spin}{total}"));
    let report = oracle.prove(false, 1);
    assert_eq!(report["checker_status"], "accepted");
    assert_eq!(report["proof_attempt"]["status"], "blocked");
    assert!(
        report["proof_attempt"]["reason"]
            .as_str()
            .unwrap()
            .contains("mixed")
    );

    let callee = "#: unsafe fn g [] stack 0\n\
        .text\n.globl g\n.type g,@function\ng:\nret\n.size g, .-g\n";
    let caller = "#: partial fn f [] frame 16 slots 8 stack 16\n\
        .text\n.globl f\n.type f,@function\nf:\n\
        addi sp, sp, -16\nsd ra, 8(sp)\njal ra, g\nld ra, 8(sp)\n\
        addi sp, sp, 16\nret\n.size f, .-f\n";
    oracle.link(&format!("{callee}{caller}"));
    let report = oracle.prove(true, 1);
    assert_eq!(report["checker_status"], "accepted");
    assert_eq!(report["proof_attempt"]["status"], "blocked");
    assert!(
        report["proof_attempt"]["reason"]
            .as_str()
            .unwrap()
            .contains("f calls g")
    );

    oracle.link(&total);
    let report = oracle.prove(true, 0);
    assert_eq!(report["proof_attempt"]["status"], "proved");
    safety_evidence(&report, "answer", "total", "prog_meets", "Meets code");
}

#[test]
fn safety_oracles_aarch64() {
    let Some(oracle) = SafetyOracle::new("aarch64", "ISA/AArch64/Typed/Checker") else {
        return;
    };
    let spin = "#: partial fn spin [n] in x0: int(n) stack 0\n\
        .text\n.globl spin\n.type spin,@function\nspin:\n\
        .Lspin: #: inv x0: int\n    b .Lspin\n.size spin, .-spin\n";
    let returning = "#: partial fn answer [] out x0: int(7) stack 0\n\
        .text\n.globl answer\n.type answer,@function\nanswer:\n\
        mov x0, #7\nret\n.size answer, .-answer\n";
    let invalid = "#: partial fn bad [] in x0: int stack 0\n\
        .text\n.globl bad\n.type bad,@function\nbad:\n\
        ldr x0, [x0]\nret\n.size bad, .-bad\n";

    oracle.link(spin);
    let report = oracle.prove(false, 0);
    assert_eq!(report["proof_attempt"]["status"], "proved");
    safety_evidence(&report, "spin", "partial", "meets_spin", "MeetsFP code");

    for bad in [invalid, &returning.replace("mov x0, #7", "mov x0, #8")] {
        oracle.link(bad);
        let report = oracle.prove(false, 1);
        assert_eq!(report["proof_attempt"]["status"], "blocked");
        assert_eq!(report["functions"][0]["status"], "rejected");
        assert!(report["functions"][0]["evidence"].is_null());
    }

    oracle.link(returning);
    let report = oracle.prove(true, 0);
    assert_eq!(report["proof_attempt"]["status"], "proved");
    safety_evidence(&report, "answer", "partial", "meets_answer", "MeetsFP code");

    oracle.link(&returning.replace("partial fn", "fn"));
    let report = oracle.prove(false, 0);
    assert_eq!(report["proof_attempt"]["status"], "proved");
    safety_evidence(&report, "answer", "total", "meets_answer", "Meets code");
}

/// T3: `nocompiler proof export` writes one Lean file with the ELF binding, without any checker.
#[test]
fn export_writes_definitions_and_the_binding() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let elf = root.join("examples/deployment/rv64-add3_l.elf");
    let temp = Temp::new("export");
    let one = temp.0.join("Add3.lean");
    let r = report(&nc(
        &[
            "proof",
            "export",
            &format!("{}:add3", elf.display()),
            "-o",
            one.to_str().unwrap(),
        ],
        0,
    ));
    assert_eq!(r["status"], "exported");
    assert_eq!(r["binding"], "Add3.binding");
    let text = std::fs::read_to_string(&one).unwrap();
    assert!(text.starts_with("-- nocompiler-export: {"), "{text}");
    assert!(
        text.contains("def codeL : Code := ⟨0x100078#64, #["),
        "{text}"
    );
    assert!(
        text.contains("theorem binding : bindB imgL codeL = true"),
        "{text}"
    );
    // Without `:FUNC`: every function symbol, in its own namespace.
    let all = temp.0.join("All.lean");
    let r = report(&nc(
        &[
            "proof",
            "export",
            elf.to_str().unwrap(),
            "-o",
            all.to_str().unwrap(),
            "--namespace",
            "Add3All",
        ],
        0,
    ));
    assert_eq!(r["functions"][0]["namespace"], "Add3All.add3");
    let text = std::fs::read_to_string(&all).unwrap();
    assert!(text.contains("namespace add3"), "{text}");
}

#[test]
fn thumb_compile_rejects_incompatible_options() {
    for (target, flag, value, expected) in [
        (
            "aarch64",
            "--device-regions",
            Some("regions"),
            "--target thumb only",
        ),
        ("thumb", "--cmse", None, "--cpu cortex-m33"),
    ] {
        let mut args = vec![
            "compile",
            "input.c",
            "--function",
            "f",
            "--target",
            target,
            flag,
        ];
        args.extend(value);
        let output = nc(&args, 2);
        let message = String::from_utf8_lossy(&output.stderr);
        assert!(
            message.contains(flag) && message.contains(expected),
            "{message}"
        );
    }
}

/// `compile --cpu cortex-m33`: an ARMv8-M Mainline build with the SY barriers is checked and
/// proved (barriers step like `nop`); the same code with a store past its borrow is rejected,
/// barriers or not.
#[test]
fn thumb_compile_cortex_m33_barriers() {
    if !lean_ready("thumb_compile_cortex_m33_barriers") {
        return;
    }
    let dir = Temp::new("thumb-m33");
    let lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let source = dir.path("publish.c");
    std::fs::write(
        &source,
        "#if !defined(__ARM_FEATURE_CMSE) || !(__ARM_FEATURE_CMSE & 2)\n\
         #error expected a secure build with -mcmse\n\
         #endif\n\
         void publish(volatile int *flag, int *data, int v) {\n\
           data[0] = v;\n\
           __builtin_arm_dmb(15);\n\
           *flag = 1;\n\
           __builtin_arm_dsb(15);\n\
           __builtin_arm_isb(15);\n\
         }\n\
         struct word { int w; };\n\
         void overrun(struct word *data, int v) {\n\
           __builtin_arm_dsb(15);\n\
           ((int *)data)[1] = v;\n\
           __builtin_arm_dmb(15);\n\
         }\n\
         unsigned clamp_tick(unsigned a, unsigned b) { return a > (b >> 6) ? 0u : a; }\n\
         int get_attr(unsigned item, unsigned *attr, volatile unsigned *reg) {\n\
           if (attr == 0) return 1;\n\
           *attr = ((~reg[0] & item) != 0u) ? 17u : 16u;\n\
           return 0;\n\
         }\n\
         unsigned pick(int sector, unsigned *out) {\n\
           unsigned v = (sector > 7) ? 8236u : 8200u;\n\
           *out = v;\n\
           return v;\n\
         }\n\
         ",
    )
    .unwrap();
    let out = dir.path("out");
    let run = |function: &str, code: i32| {
        nc(
            &[
                "compile",
                &source,
                "--target",
                "thumb",
                "--cpu",
                "cortex-m33",
                "--cmse",
                "--function",
                function,
                "-o",
                &out,
                "--lean-dir",
                lean.to_str().unwrap(),
                "--prove",
            ],
            code,
        )
    };
    let accepted = run("publish", 0);
    let stdout = String::from_utf8_lossy(&accepted.stdout);
    assert!(stdout.contains("publish: checked (lean)"), "{stdout}");
    let report: Value =
        serde_json::from_slice(&std::fs::read(dir.path("out/current/report.json")).unwrap())
            .unwrap();
    assert_eq!(report["target"], "thumbv8m.main-none-eabi", "{report}");
    let assembly = std::fs::read_to_string(dir.path("out/current/annotated.s")).unwrap();
    for barrier in ["dmb\tsy", "dsb\tsy", "isb\tsy"] {
        assert!(assembly.contains(barrier), "{barrier}: {assembly}");
    }
    // `data` is lent one `struct word` (4 bytes): the store at `data + 4` is outside it.
    let rejected = run("overrun", 1);
    let stdout = String::from_utf8_lossy(&rejected.stdout);
    assert!(
        stdout.contains("overrun: REJECTED") && stdout.contains("[mem-write]"),
        "{stdout}"
    );
    // `cmp.w r0, r1, lsr #6` (HAL_GetTick at -Os): the flags are not tracked, both arms checked.
    let accepted = run("clamp_tick", 0);
    let stdout = String::from_utf8_lossy(&accepted.stdout);
    assert!(stdout.contains("clamp_tick: checked (lean)"), "{stdout}");
    let assembly = std::fs::read_to_string(dir.path("out/current/annotated.s")).unwrap();
    assert!(assembly.contains("cmp.w\tr0, r1, lsr #6"), "{assembly}");
    // `tst r2, r0` (HAL_PWR_GetConfigAttributes): flags not tracked.
    let accepted = run("get_attr", 0);
    let stdout = String::from_utf8_lossy(&accepted.stdout);
    assert!(stdout.contains("get_attr: checked (lean)"), "{stdout}");
    let assembly = std::fs::read_to_string(dir.path("out/current/annotated.s")).unwrap();
    assert!(assembly.contains("\ttst\t"), "{assembly}");
    // `movwgt` in an IT block (FLASH_Erase_Sector at -Os on cortex-m33).
    let accepted = run("pick", 0);
    let stdout = String::from_utf8_lossy(&accepted.stdout);
    assert!(stdout.contains("pick: checked (lean)"), "{stdout}");
    let assembly = std::fs::read_to_string(dir.path("out/current/annotated.s")).unwrap();
    assert!(assembly.contains("movwgt"), "{assembly}");
}

/// String literals and local constant arrays (LLVM private globals, `.L.str` / `.L__const.*`
/// in the assembly) resolve like named static data: a read-only loan of the literal's bytes.
/// Reading one byte past a literal, or lending a callee more than the literal, is rejected.
#[test]
fn thumb_compile_string_literals() {
    if !lean_ready("thumb_compile_string_literals") {
        return;
    }
    let dir = Temp::new("thumb-strings");
    let lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let source = dir.path("strings.c");
    std::fs::write(
        &source,
        "void log_msg(const char *s, unsigned n);\n\
         int at(unsigned i) { const char *s = \"hello\"; return i < 6 ? s[i] : -1; }\n\
         int past(unsigned i) { const char *s = \"hello\"; return i < 7 ? s[i] : -1; }\n\
         int weight(unsigned i) { const int t[5] = {7, 1, 8, 2, 8}; return i < 5 ? t[i] : 0; }\n\
         void hello(void) { log_msg(\"hello\", 6); }\n\
         void hello_long(void) { log_msg(\"hello\", 7); }\n",
    )
    .unwrap();
    let contracts = dir.path("log.contracts");
    std::fs::write(
        &contracts,
        "#: extern fn log_msg [s, n] in r0: int(s), r1: int(n) borrow s |-> bytes[n] ro \
         where s + n < 4294967296, 0 <= n stack 16\n",
    )
    .unwrap();
    let stub = dir.path("stub.s");
    std::fs::write(
        &stub,
        ".syntax unified\n.thumb\n.text\n.globl log_msg\n.thumb_func\n\
         .type log_msg,%function\nlog_msg:\n    bx lr\n",
    )
    .unwrap();
    let object = dir.path("stub.o");
    let output = Command::new("clang")
        .args([
            "--target=thumbv8m.main-none-eabi",
            "-c",
            &stub,
            "-o",
            &object,
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let out = dir.path("out");
    let run = |function: &str, code: i32| {
        nc(
            &[
                "compile",
                &source,
                "--target",
                "thumb",
                "--cpu",
                "cortex-m33",
                "--opt-level",
                "s",
                "--function",
                function,
                "--extern-contracts",
                &contracts,
                "--link",
                &object,
                "-o",
                &out,
                "--lean-dir",
                lean.to_str().unwrap(),
                "--prove",
                "--allow-assumptions",
            ],
            code,
        )
    };
    for function in ["at", "weight", "hello"] {
        let accepted = run(function, 0);
        let stdout = String::from_utf8_lossy(&accepted.stdout);
        assert!(
            stdout.contains(&format!("{function}: checked (lean")),
            "{stdout}"
        );
        let assembly = std::fs::read_to_string(dir.path("out/current/annotated.s")).unwrap();
        assert!(!assembly.contains(":lower16:"), "{assembly}");
        assert!(assembly.contains("|-> bytes["), "{assembly}");
    }
    for (function, rule) in [("past", "[mem-bounds]"), ("hello_long", "[call-cap]")] {
        let rejected = run(function, 1);
        let stdout = String::from_utf8_lossy(&rejected.stdout);
        assert!(
            stdout.contains(&format!("{function}: REJECTED")) && stdout.contains(rule),
            "{function}: {stdout}"
        );
    }
}

/// Functions that never return (OEMiROT's `Error_Handler` and `NVIC_SystemReset`) and a polling
/// loop: `partial` contracts (Lean `MeetsFP`), `ensures false` for the `noreturn` ones, and a
/// caller whose code after the call is unreachable (a trap). Each is checked in Lean.
/// `Error_Handler` is in a section of its own, as in OEMiROT (`.BL2_Error_Code`, after `.text`).
#[test]
fn thumb_compile_source_requires() {
    if !lean_ready("thumb_compile_source_requires") {
        return;
    }
    // `nocompiler.requires` adds an entry condition: the function is checked under it (it reads
    // A[0], so needs A_limbs >= 1) and each caller must establish it (`bad` may pass 0).
    let dir = Temp::new("thumb-requires");
    let lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let source = dir.path("requires.c");
    let body = "__attribute__((noinline)) unsigned first_le(unsigned min, const unsigned *A, unsigned A_limbs) {\n\
         if (A[0] < min) return 0;\n\
         for (unsigned i = 1; i < A_limbs; i++) if (A[i] != 0) return 1;\n\
         return 1;\n\
         }\n\
         unsigned buf[4];\n\
         unsigned good(unsigned m) { return first_le(m, buf, 4); }\n\
         unsigned bad(unsigned m, unsigned n) { return n <= 4 ? first_le(m, buf, n) : 0; }\n";
    let annotations = "#define NC(s) __attribute__((annotate(s)))\n\
         NC(\"nocompiler.borrow A 4*A_limbs ro\") NC(\"nocompiler.align A 4\")\n\
         NC(\"nocompiler.requires A_limbs >= 1\") NC(\"nocompiler.requires A_limbs <= 1024\")\n";
    std::fs::write(&source, format!("{annotations}{body}")).unwrap();
    let out = dir.path("out");
    let compile = |source: &str, out: &str, names: &[&str], code: i32| {
        let mut args = vec![
            "compile",
            source,
            "--target",
            "thumb",
            "--cpu",
            "cortex-m33",
            "--opt-level",
            "s",
            "-o",
            out,
            "--lean-dir",
            lean.to_str().unwrap(),
        ];
        for name in names {
            args.extend(["--function", name]);
        }
        String::from_utf8_lossy(&nc(&args, code).stdout).into_owned()
    };
    let stdout = compile(&source, &out, &["first_le", "good", "bad"], 1);
    assert!(stdout.contains("first_le: checked (lean)"), "{stdout}");
    assert!(stdout.contains("good: checked (lean)"), "{stdout}");
    assert!(
        stdout.contains("bad: REJECTED") && stdout.contains("[call-pre]"),
        "{stdout}"
    );
    let assembly = std::fs::read_to_string(dir.path("out/current/annotated.s")).unwrap();
    assert!(assembly.contains("(x2 >= 1), (x2 <= 1024)"), "{assembly}");
    // Without the requirement the load of A[0] is out of bounds when A_limbs = 0.
    let plain = dir.path("plain.c");
    std::fs::write(
        &plain,
        format!(
            "{}{body}",
            annotations.replace("NC(\"nocompiler.requires A_limbs >= 1\") ", "")
        ),
    )
    .unwrap();
    let stdout = compile(&plain, &dir.path("plain"), &["first_le"], 1);
    assert!(
        stdout.contains("first_le: REJECTED") && stdout.contains("[mem-bounds]"),
        "{stdout}"
    );
    // An unknown name is an error of the annotation, recorded with the contract; the formula is
    // not used (the function is then checked without it).
    let unknown = dir.path("unknown.c");
    std::fs::write(
        &unknown,
        format!(
            "{}{body}",
            annotations.replace("A_limbs <= 1024", "limbs <= 1024")
        ),
    )
    .unwrap();
    compile(&unknown, &dir.path("unknown"), &["first_le"], 0);
    let recorded = std::fs::read_to_string(dir.path("unknown/current/contracts.json")).unwrap();
    assert!(recorded.contains("unknown name limbs"), "{recorded}");
}

#[test]
fn thumb_compile_source_disjoint() {
    if !lean_ready("thumb_compile_source_disjoint") {
        return;
    }
    // `nocompiler.disjoint p SYMBOL`: the parameter's bytes and a static object are apart, an
    // entry condition with the object's address from the image. `memcpy` between them then
    // meets its callee's separation; without the annotation it does not.
    let dir = Temp::new("thumb-disjoint");
    let lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let body = "typedef unsigned char uint8_t;\n\
         __attribute__((noinline)) void *memcpy(void *d, const void *s, unsigned n)\n\
         { uint8_t *a = d; const uint8_t *b = s; while (n--) *a++ = *b++; return d; }\n\
         static uint8_t ImageValidHashRef[32];\n\
         ANN_GET int hash_get(uint8_t *hash_ref, uint8_t size, uint8_t image_index) {\n\
         if (size != 32 || image_index != 0) return -1;\n\
         memcpy(hash_ref, ImageValidHashRef, 32); return 0; }\n\
         ANN_SET int hash_set(uint8_t *hash_ref, uint8_t size, uint8_t image_index) {\n\
         if (size != 32 || image_index != 0) return -1;\n\
         memcpy(ImageValidHashRef, hash_ref, 32); return 0; }\n";
    let contracts = dir.path("mem.contracts");
    std::fs::write(
        &contracts,
        "#: extern fn memcpy [d, s, n] in r0: int(d), r1: int(s), r2: int(n) borrow d |-> bytes[n] rw, s |-> bytes[n] ro where d + n <= 4294967296, s + n <= 4294967296, 0 <= n out r0: int(d) stack 64\n",
    )
    .unwrap();
    let compile = |name: &str, get: &str, set: &str, code: i32| {
        let source = dir.path(&format!("{name}.c"));
        std::fs::write(
            &source,
            format!("#define ANN_GET {get}\n#define ANN_SET {set}\n{body}"),
        )
        .unwrap();
        let out = dir.path(name);
        let args = [
            "compile",
            &source,
            "--target",
            "thumb",
            "--cpu",
            "cortex-m33",
            "--opt-level",
            "s",
            "-o",
            &out,
            "--lean-dir",
            lean.to_str().unwrap(),
            "--extern-contracts",
            &contracts,
            "--function",
            "hash_get",
            "--function",
            "hash_set",
        ];
        String::from_utf8_lossy(&nc(&args, code).stdout).into_owned()
    };
    let nc_ann = |mode: &str| {
        format!(
            "__attribute__((annotate(\"nocompiler.borrow hash_ref size {mode}\"), annotate(\"nocompiler.disjoint hash_ref ImageValidHashRef\")))"
        )
    };
    let stdout = compile("apart", &nc_ann("rw"), &nc_ann("ro"), 0);
    assert!(
        stdout.contains("hash_get: checked (lean, assuming the contracts of memcpy)"),
        "{stdout}"
    );
    assert!(
        stdout.contains("hash_set: checked (lean, assuming the contracts of memcpy)"),
        "{stdout}"
    );
    let plain = |mode: &str| {
        format!("__attribute__((annotate(\"nocompiler.borrow hash_ref size {mode}\")))")
    };
    let stdout = compile("plain", &plain("rw"), &plain("ro"), 1);
    assert!(
        stdout.contains("hash_get: REJECTED") && stdout.contains("[call-cap]"),
        "{stdout}"
    );
}

#[test]
fn thumb_compile_source_loop_invariants() {
    if !lean_ready("thumb_compile_source_loop_invariants") {
        return;
    }
    // `nocompiler.inv <k> <facts>`: facts at the head of the k-th loop, over the parameters and
    // the registers there, conjoined with the generated invariant and checked with it. A true
    // fact is accepted and proved; a false one is rejected, not assumed.
    let dir = Temp::new("thumb-loop-inv");
    let lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let compile = |name: &str, inv: &str, prove: bool, code: i32| {
        let source = dir.path(&format!("{name}.c"));
        std::fs::write(
            &source,
            format!(
                "__attribute__((annotate(\"nocompiler.borrow a n rw\"), \
                 annotate(\"nocompiler.borrow b m ro\"), annotate(\"nocompiler.requires m <= n\"), \
                 annotate(\"nocompiler.inv {inv}\")))\n\
                 void head(unsigned char *a, unsigned n, const unsigned char *b, unsigned m)\n\
                 {{ for (unsigned i = 0; i < m; i++) a[i] = b[i]; }}\n"
            ),
        )
        .unwrap();
        let out = dir.path(name);
        let mut args = vec![
            "compile",
            &source,
            "--target",
            "thumb",
            "--cpu",
            "cortex-m33",
            "--opt-level",
            "s",
            "-o",
            &out,
            "--lean-dir",
            lean.to_str().unwrap(),
            "--function",
            "head",
        ];
        if prove {
            args.push("--prove");
        }
        let output = nc(&args, code);
        (
            String::from_utf8_lossy(&output.stdout).into_owned(),
            String::from_utf8_lossy(&output.stderr).into_owned(),
        )
    };
    let (stdout, _) = compile("true", "1 r3 <= n, r0 - a = r2 - b", true, 0);
    assert!(
        stdout.contains("prove: ") && stdout.contains("meets_head"),
        "{stdout}"
    );
    let assembly = std::fs::read_to_string(dir.path("true/current/annotated.s")).unwrap();
    let inv = assembly
        .lines()
        .find(|line| line.contains("#: inv"))
        .unwrap();
    assert!(inv.contains("(remaining) <= x1"), "{inv}");
    let (stdout, _) = compile("false", "1 r0 = a", false, 1);
    assert!(
        stdout.contains("head: REJECTED") && stdout.contains("[loop-inv]"),
        "{stdout}"
    );
    // A loop the function does not have: reported, and the generated invariants are used.
    let (stdout, stderr) = compile("missing", "2 r0 = a", false, 0);
    assert!(stdout.contains("head: checked (lean)"), "{stdout}");
    assert!(stderr.contains("the function has 1 loops"), "{stderr}");
}

#[test]
fn thumb_compile_indirect_calls() {
    if !lean_ready("thumb_compile_indirect_calls") {
        return;
    }
    // `blx` through function pointers in static data: each pointer word is lent read-only with
    // its value in the image (`ADDR |-> bytes[4] ro {0: i32(f + 1)}`), so the loaded register
    // resolves to one callee. Callers of such a function establish the same field, and the fact
    // survives calls that cannot write the word (a second call through the table).
    let dir = Temp::new("thumb-indirect");
    let lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let source = dir.path("indirect.c");
    std::fs::write(
        &source,
        "typedef struct { int (*read)(int); int (*write)(int, int); int calls; } drv_t;\n\
         static int my_read(int a) { return a & 0xff; }\n\
         static int my_write(int a, int b) { return (a & 0xff) - (b & 0xff); }\n\
         drv_t DRV = { my_read, my_write, 0 };\n\
         int use_read(int a) { return DRV.read(a); }\n\
         int use_both(int a, int b) { int r = DRV.read(a); return r + DRV.write(a, b); }\n\
         __attribute__((noinline)) int via(int a) { return DRV.read(a) + 1; }\n\
         int caller(int a) { return via(a) + via(a + 1); }\n\
         static int (*const volatile pick)(int) = my_read;\n\
         int use_const(int a) { return pick(a); }\n\
         int replace(int a) { DRV.read = my_read; return DRV.read(a); }\n\
         int callback(int (*cb)(int), int a) { return cb(a); }\n\
         void set_write(int (*w)(int, int)) { DRV.write = w; }\n",
    )
    .unwrap();
    let out = dir.path("out");
    let mut args = vec![
        "compile",
        &source,
        "--target",
        "thumb",
        "--cpu",
        "cortex-m33",
        "--opt-level",
        "s",
        "-o",
        &out,
        "--lean-dir",
        lean.to_str().unwrap(),
    ];
    for name in [
        "use_read",
        "use_both",
        "via",
        "caller",
        "use_const",
        "replace",
        "callback",
        "set_write",
    ] {
        args.extend(["--function", name]);
    }
    let output = nc(&args, 1);
    let stdout = String::from_utf8_lossy(&output.stdout);
    for name in [
        "use_read",
        "use_both",
        "via",
        "caller",
        "use_const",
        "my_read",
        "my_write",
        "set_write",
    ] {
        assert!(
            stdout.contains(&format!("{name}: checked (lean)")),
            "{name}: {stdout}"
        );
    }
    // A function that calls through a pointer word borrows it read-only, so it cannot also write
    // it (`replace`); a setter that never calls through it (`set_write`) borrows it writable.
    // Calling a pointer from an argument (no callee) is not accepted.
    assert!(!stdout.contains("replace: checked"), "{stdout}");
    assert!(
        stdout.contains("callback: REJECTED") && stdout.contains("[call-sig]"),
        "{stdout}"
    );
    let assembly = std::fs::read_to_string(dir.path("out/current/annotated.s")).unwrap();
    let caller = assembly
        .lines()
        .find(|line| line.starts_with("#: fn caller "))
        .unwrap();
    assert!(caller.contains("|-> bytes[4] ro {0: i32("), "{caller}");
    // The accepted functions, proved in Lean on their own.
    let proved = dir.path("proved");
    let mut args = vec![
        "compile",
        &source,
        "--target",
        "thumb",
        "--cpu",
        "cortex-m33",
        "--opt-level",
        "s",
        "-o",
        &proved,
        "--lean-dir",
        lean.to_str().unwrap(),
        "--prove",
    ];
    for name in ["use_read", "use_both", "caller", "use_const"] {
        args.extend(["--function", name]);
    }
    let output = nc(&args, 0);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("program_ok"), "{stdout}");
}

#[test]
fn thumb_compile_rechecks_callees_alone() {
    if !lean_ready("thumb_compile_rechecks_callees_alone") {
        return;
    }
    // One rejected function: the others get their verdicts from runs of their own, which
    // check the callees they call (here a static, noreturn one) with them.
    let dir = Temp::new("thumb-alone");
    let lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let source = dir.path("alone.c");
    std::fs::write(
        &source,
        "#define AIRCR (*(volatile unsigned *)0xE000ED0CUL)\n\
         static __attribute__((noreturn, noinline)) void nvic_reset(void) {\n\
           __builtin_arm_dsb(15);\n\
           AIRCR = (0x5FAUL << 16) | (AIRCR & (7UL << 8)) | (1UL << 2);\n\
           __builtin_arm_dsb(15);\n\
           for (;;) { __asm volatile (\"nop\"); }\n\
         }\n\
         void Error_Handler(void) { nvic_reset(); }\n\
         __attribute__((noinline)) int bad(int *p, int n) { int s = 0; for (int i = 0; i < n; i++) s += p[i * i]; return s; }\n\
         int user(int a) { if (a < 0) Error_Handler(); return a; }\n\
         int uses_bad(int *p) { return bad(p, 4) + 1; }\n",
    )
    .unwrap();
    let regions = dir.path("regions");
    std::fs::write(&regions, "SCS 0xe000e000 0x1000 rw\n").unwrap();
    let out = dir.path("out");
    let output = nc(
        &[
            "compile",
            &source,
            "--target",
            "thumb",
            "--cpu",
            "cortex-m33",
            "--opt-level",
            "s",
            "--device-regions",
            &regions,
            "--function",
            "Error_Handler",
            "--function",
            "bad",
            "--function",
            "user",
            "--function",
            "uses_bad",
            "-o",
            &out,
            "--lean-dir",
            lean.to_str().unwrap(),
        ],
        1,
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("bad: REJECTED"), "{stdout}");
    // A caller of the rejected function is rejected for it, with a verdict of its own.
    assert!(
        stdout.contains("uses_bad: REJECTED")
            && stdout.contains("[call-sig] callee bad is rejected"),
        "{stdout}"
    );
    for name in ["Error_Handler", "user", "nvic_reset"] {
        assert!(
            stdout.contains(&format!("{name}: checked (lean)")),
            "{name}: {stdout}"
        );
    }
    let ledger: serde_json::Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path("out/current/ledger.json")).unwrap(),
    )
    .unwrap();
    let names: Vec<&str> = ledger["functions"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|f| f["name"].as_str())
        .collect();
    assert_eq!(
        names.iter().filter(|n| **n == "nvic_reset").count(),
        1,
        "{names:?}"
    );
}

#[test]
fn thumb_compile_noreturn() {
    if !lean_ready("thumb_compile_noreturn") {
        return;
    }
    let dir = Temp::new("thumb-noreturn");
    let lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let source = dir.path("noreturn.c");
    std::fs::write(
        &source,
        "__attribute__((noreturn, noinline, section(\".BL2_Error_Code\")))\n\
         void Error_Handler(void) { while (1) { } }\n\
         int checked_add(int a, int b) {\n\
           if (a < 0 || b < 0) Error_Handler();\n\
           return a + b;\n\
         }\n\
         #define AIRCR (*(volatile unsigned *)0xE000ED0CUL)\n\
         __attribute__((noreturn)) void system_reset(void) {\n\
           __builtin_arm_dsb(15);\n\
           AIRCR = (0x5FAUL << 16) | (AIRCR & (7UL << 8)) | (1UL << 2);\n\
           __builtin_arm_dsb(15);\n\
           for (;;) { __asm volatile (\"nop\"); }\n\
         }\n\
         #define STATUS (*(volatile unsigned *)0xE000E010UL)\n\
         void wait_ready(void) { while ((STATUS & 0x10000u) == 0u) { } }\n\
         __attribute__((noinline)) void fih_panic_loop(void) {\n\
           __asm volatile (\"b fih_panic_loop\");\n\
           __asm volatile (\"b fih_panic_loop\");\n\
         }\n\
         static __attribute__((noreturn, noinline)) void nvic_reset(void) {\n\
           __builtin_arm_dsb(15);\n\
           AIRCR = (0x5FAUL << 16) | (AIRCR & (7UL << 8)) | (1UL << 2);\n\
           __builtin_arm_dsb(15);\n\
           for (;;) { __asm volatile (\"nop\"); }\n\
         }\n\
         void Error_Handler_prod(void) { nvic_reset(); }\n\
         ",
    )
    .unwrap();
    let regions = dir.path("regions");
    std::fs::write(&regions, "SCS 0xe000e000 0x1000 rw\n").unwrap();
    let out = dir.path("out");
    let output = nc(
        &[
            "compile",
            &source,
            "--target",
            "thumb",
            "--cpu",
            "cortex-m33",
            "--opt-level",
            "s",
            "--device-regions",
            &regions,
            "--function",
            "Error_Handler",
            "--function",
            "checked_add",
            "--function",
            "system_reset",
            "--function",
            "wait_ready",
            "--function",
            "fih_panic_loop",
            "--function",
            "Error_Handler_prod",
            "-o",
            &out,
            "--lean-dir",
            lean.to_str().unwrap(),
            "--prove",
        ],
        0,
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let ledger: Value =
        serde_json::from_slice(&std::fs::read(dir.path("out/current/ledger.json")).unwrap())
            .unwrap();
    let handler = ledger["functions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["name"] == "Error_Handler")
        .unwrap();
    assert_eq!(handler["evidence"]["kind"], "partial");
    // MCUboot's `fih_panic_loop`: inline `b` to its own entry, repeated (unreachable copies).
    for name in [
        "Error_Handler",
        "checked_add",
        "system_reset",
        "wait_ready",
        "fih_panic_loop",
        "Error_Handler_prod",
    ] {
        assert!(
            stdout.contains(&format!("{name}: checked (lean)")),
            "{name}: {stdout}"
        );
    }
    let assembly = std::fs::read_to_string(dir.path("out/current/annotated.s")).unwrap();
    assert!(
        assembly.contains("#: fn Error_Handler [] partial ensures false"),
        "{assembly}"
    );
    // the caller of a function that never returns is `partial`, and a trap (`udf #254`)
    // follows the call
    assert!(assembly.contains("bl\tError_Handler"), "{assembly}");
    assert!(assembly.contains(".inst.n\t0xdefe"), "{assembly}");
    // A `noreturn` callee in the same module (production `Error_Handler` -> `NVIC_SystemReset`)
    // is checked, not assumed.
    assert!(
        !stdout.contains("Error_Handler_prod: checked (lean, assuming"),
        "{stdout}"
    );
    let report: Value =
        serde_json::from_slice(&std::fs::read(dir.path("out/current/report.json")).unwrap())
            .unwrap();
    assert_eq!(
        report["noreturn_assumptions"],
        serde_json::json!({}),
        "{report}"
    );
    assert!(
        assembly.contains(
            "#: fn nvic_reset [] borrow 0xe000e000 |-> bytes[4096] rw partial ensures false"
        ),
        "{assembly}"
    );
}

/// A callee that never returns, defined in another object and given as an assumed contract
/// (`#: partial extern fn Error_Handler … where false`): its caller is proved `MeetsFP` under
/// `Fn.CalleesOkA`, and a checked `noreturn` leaf of the same run `MeetsFP` outright.
#[test]
fn thumb_compile_noreturn_assumed() {
    if !lean_ready("thumb_compile_noreturn_assumed") {
        return;
    }
    let dir = Temp::new("thumb-noreturn-assumed");
    let lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let source = dir.path("caller.c");
    std::fs::write(
        &source,
        "__attribute__((noreturn, noinline)) void spin(void) { while (1) { } }\n\
         __attribute__((noinline)) int increment(int x) { return x + 1; }\n\
         int twice(int x) { return increment(x) + 1; }\n\
         void Error_Handler(void);\n\
         int checked_add(int a, int b) { if (a < 0 || b < 0) Error_Handler(); return a + b; }\n\
         void stop(void) { spin(); }\n",
    )
    .unwrap();
    let stub = dir.path("stub.s");
    std::fs::write(
        &stub,
        ".syntax unified\n.thumb\n.text\n.globl Error_Handler\n.thumb_func\n\
         .type Error_Handler,%function\nError_Handler:\n    b Error_Handler\n",
    )
    .unwrap();
    let object = dir.path("stub.o");
    let output = Command::new("clang")
        .args([
            "--target=thumbv8m.main-none-eabi",
            "-c",
            &stub,
            "-o",
            &object,
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let contracts = dir.path("eh.contracts");
    std::fs::write(
        &contracts,
        // As OEMiROT's production Error_Handler (NVIC_SystemReset): it writes SCB->AIRCR, so
        // its contract borrows the System Control Space, which its callers are lent in turn.
        "#: partial extern fn Error_Handler [] borrow 0xe000e000 |-> bytes[4096] rw \
         out r0: int where false stack 0\n",
    )
    .unwrap();
    let out = dir.path("out");
    let output = nc(
        &[
            "compile",
            &source,
            "--target",
            "thumb",
            "--cpu",
            "cortex-m33",
            "--opt-level",
            "s",
            "--function",
            "spin",
            "--function",
            "increment",
            "--function",
            "twice",
            "--function",
            "checked_add",
            "--function",
            "stop",
            "--link",
            &object,
            "--extern-contracts",
            &contracts,
            "-o",
            &out,
            "--lean-dir",
            lean.to_str().unwrap(),
            "--prove",
            "--allow-assumptions",
        ],
        0,
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("checked_add: checked (lean, assuming the contracts of Error_Handler)"),
        "{stdout}"
    );
    assert!(stdout.contains("spin: checked (lean)"), "{stdout}");
    // A call to a function checked in the same run, in a run with an assumed callee: its own
    // theorem is stated under that callee's contract, and is proved.
    assert!(
        stdout.contains("stop: checked (lean, assuming the contracts of spin)")
            && stdout.contains("meets_stop "),
        "{stdout}"
    );
    let assembly = std::fs::read_to_string(dir.path("out/current/annotated.s")).unwrap();
    assert!(
        assembly
            .lines()
            .any(|line| line.starts_with("#: fn checked_add ")
                && line.contains("0xe000e000 |-> bytes[4096] rw")),
        "{assembly}"
    );
    let ledger: Value =
        serde_json::from_slice(&std::fs::read(dir.path("out/current/ledger.json")).unwrap())
            .unwrap();
    let function = |name: &str| {
        ledger["functions"]
            .as_array()
            .unwrap()
            .iter()
            .find(|f| f["name"] == name)
            .unwrap()
    };
    for (name, kind, status) in [
        ("spin", "partial", "proved"),
        ("checked_add", "partial", "proved_assuming"),
        ("increment", "total", "proved"),
        ("twice", "total", "proved_assuming"),
    ] {
        assert_eq!(function(name)["evidence"]["kind"], kind, "{name}");
        assert_eq!(function(name)["status"], status, "{name}");
    }
    assert_eq!(
        function("twice")["assumed_callee_contracts"],
        serde_json::json!(["increment"])
    );
    let proof = std::fs::read_to_string(dir.path("out/current/Proof.lean")).unwrap();
    assert!(
        proof.contains("Fn.check_soundP fn_checked_add")
            && proof.contains("Fn.check_soundFP fn_spin")
            && proof.contains("Fn.check_soundIn fn_twice"),
        "{proof}"
    );
}

/// A two-word struct returned through `sret` and passed by value as `[2 x i32]` (MCUboot's
/// `fih_int`): the callee borrows its 8-byte result, and the caller lends a slot of its own
/// frame for it and passes the copy back in r0, r1.
#[test]
fn thumb_compile_struct_by_value() {
    if !lean_ready("thumb_compile_struct_by_value") {
        return;
    }
    let dir = Temp::new("thumb-struct");
    let lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let source = dir.path("fih.c");
    std::fs::write(
        &source,
        "typedef struct { volatile int val; volatile int msk; } fih_int;\n\
         #define MASK 0x5a5a5a5a\n\
         __attribute__((noinline)) fih_int fih_make(int v) {\n\
           fih_int r; r.val = v; r.msk = v ^ MASK; return r;\n\
         }\n\
         __attribute__((noinline)) int fih_ok(fih_int x) { return x.val == (x.msk ^ MASK); }\n\
         int fih_round(int v) { fih_int r = fih_make(v); return fih_ok(r); }\n",
    )
    .unwrap();
    let out = dir.path("out");
    for function in ["fih_make", "fih_ok", "fih_round"] {
        let run = nc(
            &[
                "compile",
                &source,
                "--target",
                "thumb",
                "--cpu",
                "cortex-m33",
                "--opt-level",
                "s",
                "--function",
                function,
                "-o",
                &out,
                "--lean-dir",
                lean.to_str().unwrap(),
                "--prove",
            ],
            0,
        );
        let stdout = String::from_utf8_lossy(&run.stdout);
        assert!(
            stdout.contains(&format!("{function}: checked (lean)")),
            "{stdout}"
        );
        let assembly = std::fs::read_to_string(dir.path("out/current/annotated.s")).unwrap();
        match function {
            "fih_make" => assert!(assembly.contains("borrow p0 |-> bytes[8] rw"), "{assembly}"),
            "fih_ok" => assert!(
                assembly.contains("in r0: int(x0_0), r1: int(x0_1)"),
                "{assembly}"
            ),
            _ => assert!(assembly.contains("ldrd\tr0, r1, [sp]"), "{assembly}"),
        }
    }
}

/// AAPCS32 stacked arguments: a fifth argument is an `i32` field of the caller's argument
/// area at the entry `sp`, read only; a pointer passed there borrows its referent.
#[test]
fn thumb_compile_stack_arguments() {
    if !lean_ready("thumb_compile_stack_arguments") {
        return;
    }
    let dir = Temp::new("thumb-stack-args");
    let lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let source = dir.path("stack.c");
    std::fs::write(
        &source,
        "struct buf { int w[4]; };\n\
         int sum6(int a, int b, int c, int d, int e, int f) { return a + b + c + d + e + f; }\n\
         void put5(int a, int b, int c, int d, struct buf *out) { out->w[0] = a + d; out->w[3] = b + c; }\n\
         void bad5(int a, int b, int c, int d, struct buf *out) { ((int *)out)[4] = a; }\n",
    )
    .unwrap();
    let out = dir.path("out");
    let run = |function: &str, code: i32| {
        let run = nc(
            &[
                "compile",
                &source,
                "--target",
                "thumb",
                "--cpu",
                "cortex-m33",
                "--opt-level",
                "s",
                "--function",
                function,
                "-o",
                &out,
                "--lean-dir",
                lean.to_str().unwrap(),
                "--prove",
            ],
            code,
        );
        String::from_utf8_lossy(&run.stdout).into_owned()
    };
    for function in ["sum6", "put5"] {
        let stdout = run(function, 0);
        assert!(
            stdout.contains(&format!("{function}: checked (lean)")),
            "{stdout}"
        );
    }
    let assembly = std::fs::read_to_string(dir.path("out/current/annotated.s")).unwrap();
    assert!(
        assembly.contains("sp: int(sp_args)")
            && assembly.contains("sp_args |-> bytes[4] ro {0: i32(p4)}"),
        "{assembly}"
    );
    // `out` is one `struct buf` (16 bytes): the store at `out + 16` is outside it.
    let stdout = run("bad5", 1);
    assert!(
        stdout.contains("bad5: REJECTED") && stdout.contains("[mem-write]"),
        "{stdout}"
    );
}

#[test]
fn thumb_compile_rejected_contract_is_transitive() {
    if !lean_ready("thumb_compile_rejected_contract_is_transitive") {
        return;
    }
    let dir = Temp::new("thumb-assume-rejected");
    let source = dir.path("caller.c");
    std::fs::write(
        &source,
        r#"
        __attribute__((noinline)) int bad(int *p, int n) {
            int s = 0;
            for (int i = 0; i < n; i++) s += p[i * i];
            return s;
        }
        __attribute__((noinline)) int uses_bad(int *p) { return bad(p, 4) + 1; }
        int outer(int *p) { return uses_bad(p) + 2; }
    "#,
    )
    .unwrap();
    let lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    nc(
        &[
            "compile",
            &source,
            "--target",
            "thumb",
            "--cpu",
            "cortex-m33",
            "--opt-level",
            "s",
            "--function",
            "outer",
            "--function",
            "uses_bad",
            "--function",
            "bad",
            "--assume-rejected-callees",
            "--prove",
            "--lean-dir",
            lean.to_str().unwrap(),
            "-o",
            &dir.path("out"),
        ],
        1,
    );
    let report: Value =
        serde_json::from_slice(&std::fs::read(dir.path("out/current/report.json")).unwrap())
            .unwrap();
    assert_eq!(report["functions"]["bad"]["status"], "rejected");
    for name in ["outer", "uses_bad"] {
        let item = &report["functions"][name];
        assert_eq!(item["status"], "proved_assuming");
        assert_eq!(item["assumed_rejected_callees"], serde_json::json!(["bad"]));
    }
}
