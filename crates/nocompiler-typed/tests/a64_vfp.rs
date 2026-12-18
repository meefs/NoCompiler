//! The vector floating-point instructions added to the vendored Arm model (error-bounded
//! equivalence, docs/specification/equivalence.md): `FADD`/`FSUB`/`FMUL`/`FMLA`/`FMLS`/`FADDP`
//! (`.2s`/`.4s`/`.2d`), `FCVTN{2}`/`FCVTL{2}` (binary32/binary64),
//! `FMLA`/`FMLS`/`FMUL` by element, scalar `FADDP`, against QEMU.
//!
//! QEMU user mode (`-cpu max`, FPCR = 0 as the model assumes) runs a static program that loads all
//! 32 vector registers from a table, clears FPSR, executes one instruction, and writes the 32
//! registers and FPSR back; the trusted model's execution of the same word (`a64exec upexec`)
//! must give the same registers and FPSR, case by case. Lanes are drawn from
//! the cases that matter for IEEE arithmetic: ±0, ±∞, quiet and signalling NaNs with payloads,
//! the smallest and largest subnormals, the smallest normal, the largest finite value, values
//! whose sum or product overflows or underflows, and random bit patterns; every register number
//! 0 to 31 and aliased registers occur. The test has teeth: the next variant's semantics on the
//! same state must disagree with QEMU in all but a few cases.
//!
//! Needs clang, ld.lld, llvm-mc, qemu-aarch64(-static) and lake; prints SKIPPED without them
//! (fails instead with NOCOMPILER_REQUIRE_ORACLES=1).

mod oracle;

use std::collections::BTreeSet;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

fn qemu() -> Option<&'static str> {
    static Q: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    Q.get_or_init(oracle::qemu_aarch64).as_deref()
}
const MATTR: &str = "+v8a,+fp-armv8,+neon";

fn have(tool: &str) -> bool {
    Command::new(tool)
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n.max(1)
    }
}

fn setup() -> Option<PathBuf> {
    static BIN: std::sync::OnceLock<Option<PathBuf>> = std::sync::OnceLock::new();
    BIN.get_or_init(build_a64exec).clone()
}

fn build_a64exec() -> Option<PathBuf> {
    let lean = root().join("lean");
    for t in ["clang", "ld.lld", "llvm-mc", "lake"] {
        if !have(t) {
            return None;
        }
    }
    if qemu().is_none() || !lean.join(".lake/build").exists() {
        return None;
    }
    let built = Command::new("lake")
        .args(["build", "a64exec"])
        .current_dir(&lean)
        .output()
        .expect("lake runs");
    assert!(
        built.status.success(),
        "lake build a64exec failed:\n{}\n{}",
        String::from_utf8_lossy(&built.stdout),
        String::from_utf8_lossy(&built.stderr)
    );
    Some(lean.join(".lake/build/bin/a64exec"))
}

struct Driver {
    child: Child,
    stdin: ChildStdin,
    out: BufReader<ChildStdout>,
}

impl Driver {
    fn start(bin: &Path) -> Driver {
        let mut child = Command::new(bin)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("a64exec");
        let stdin = child.stdin.take().unwrap();
        let out = BufReader::new(child.stdout.take().unwrap());
        Driver { child, stdin, out }
    }
    fn send(&mut self, l: &str) {
        writeln!(self.stdin, "{l}").unwrap();
    }
    fn ask(&mut self, l: &str) -> String {
        self.send(l);
        self.stdin.flush().unwrap();
        let mut s = String::new();
        self.out.read_line(&mut s).unwrap();
        assert!(
            !s.starts_with("error") && !s.is_empty(),
            "a64exec: {s} (after {l})"
        );
        s.trim().to_string()
    }
    fn quit(mut self) {
        let _ = writeln!(self.stdin, "quit");
        let _ = self.stdin.flush();
        let _ = self.child.wait();
    }
}

type Regs = [u128; 32];

/// An instruction text from its registers `(d, n, m)`.
type Form = Box<dyn Fn(u8, u8, u8) -> String>;

/// The instruction texts: every form of every operation, registers at the extremes, aliased,
/// and random.
fn variants(rng: &mut Rng) -> Vec<String> {
    let mut forms: Vec<Form> = Vec::new();
    for op in ["fadd", "fsub", "fmul", "fmla", "fmls", "faddp"] {
        for t in ["2s", "4s", "2d"] {
            forms.push(Box::new(move |d, n, m| {
                format!("{op} v{d}.{t}, v{n}.{t}, v{m}.{t}")
            }));
        }
    }
    for op in ["fmla", "fmls", "fmul"] {
        for (t, e, k) in [("2s", "s", 4u8), ("4s", "s", 4), ("2d", "d", 2)] {
            for i in 0..k {
                forms.push(Box::new(move |d, n, m| {
                    format!("{op} v{d}.{t}, v{n}.{t}, v{m}.{e}[{i}]")
                }));
            }
        }
    }
    forms.push(Box::new(|d, n, _| format!("faddp d{d}, v{n}.2d")));
    forms.push(Box::new(|d, n, _| format!("faddp s{d}, v{n}.2s")));
    let fixed = [
        (0, 0, 0),
        (31, 31, 31),
        (31, 0, 31),
        (5, 5, 9),
        (7, 12, 7),
        (30, 31, 0),
    ];
    let mut out = Vec::new();
    for f in &forms {
        for &(d, n, m) in &fixed {
            out.push(f(d, n, m));
        }
        for _ in 0..4 {
            let r = |rng: &mut Rng| rng.below(32) as u8;
            let (d, n, m) = (r(rng), r(rng), r(rng));
            out.push(f(d, n, m));
        }
    }
    out
}

/// `llvm-mc`'s encoding of each line.
fn assemble(lines: &[String]) -> Vec<Option<u32>> {
    let mut child = Command::new("llvm-mc")
        .args([
            "--triple=aarch64",
            "-show-encoding",
            &format!("-mattr={MATTR}"),
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("llvm-mc");
    {
        let mut i = child.stdin.take().unwrap();
        for l in lines {
            writeln!(i, "{l}").unwrap();
        }
    }
    let out = child.wait_with_output().unwrap();
    let bad: BTreeSet<usize> = String::from_utf8_lossy(&out.stderr)
        .lines()
        .filter(|l| l.contains(": error:"))
        .filter_map(|l| l.split(':').nth(1)?.parse().ok())
        .collect();
    let mut encs = String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter_map(|l| {
            let e = l.split("encoding: [").nth(1)?.split(']').next()?;
            let b: Vec<u8> = e
                .split(',')
                .map(|t| u8::from_str_radix(t.trim().trim_start_matches("0x"), 16))
                .collect::<Result<_, _>>()
                .ok()?;
            Some(u32::from_le_bytes(b.try_into().ok()?))
        })
        .collect::<Vec<_>>()
        .into_iter();
    (1..=lines.len())
        .map(|n| if bad.contains(&n) { None } else { encs.next() })
        .collect()
}

/// A binary64 lane: a special value or random bits.
fn lane64(rng: &mut Rng) -> u64 {
    const S: [u64; 14] = [
        0x0000_0000_0000_0000, // +0
        0x8000_0000_0000_0000, // -0
        0x7ff0_0000_0000_0000, // +inf
        0xfff0_0000_0000_0000, // -inf
        0x7ff8_0000_0000_1234, // qNaN with payload
        0x7ff0_0000_0000_0001, // sNaN
        0x0000_0000_0000_0001, // smallest subnormal
        0x000f_ffff_ffff_ffff, // largest subnormal
        0x0010_0000_0000_0000, // smallest normal
        0x7fef_ffff_ffff_ffff, // largest finite
        0x3ff0_0000_0000_0000, // 1
        0xbff8_0000_0000_0000, // -1.5
        0x7fe0_0000_0000_0000, // 2^1023 (doubles overflow)
        0x0360_0000_0000_0000, // 2^-969 (products underflow)
    ];
    match rng.below(3) {
        0 => rng.next(),
        _ => S[rng.below(S.len() as u64) as usize] ^ (rng.below(2) << 63),
    }
}

/// A binary32 lane: a special value or random bits.
fn lane32(rng: &mut Rng) -> u32 {
    const S: [u32; 14] = [
        0x0000_0000,
        0x8000_0000,
        0x7f80_0000,
        0xff80_0000,
        0x7fc0_1234,
        0x7f80_0001,
        0x0000_0001,
        0x007f_ffff,
        0x0080_0000,
        0x7f7f_ffff,
        0x3f80_0000,
        0xbfc0_0000,
        0x7f00_0000,
        0x0d80_0000,
    ];
    match rng.below(3) {
        0 => rng.next() as u32,
        _ => S[rng.below(S.len() as u64) as usize] ^ ((rng.below(2) as u32) << 31),
    }
}

fn random_regs(rng: &mut Rng) -> Regs {
    let mut r = [0u128; 32];
    for v in r.iter_mut() {
        *v = if rng.below(2) == 0 {
            (lane64(rng) as u128) << 64 | lane64(rng) as u128
        } else {
            (0..4).fold(0u128, |a, k| a | (lane32(rng) as u128) << (32 * k))
        };
    }
    r
}

/// QEMU's registers and FPSR after each case's instruction.
fn qemu_run(tmp: &Path, words: &[u32], ins: &[Regs]) -> Vec<(Regs, u64)> {
    let mut s = String::from(
        "\t.text\n\t.globl _start\n_start:\n\tadrp x19, inbuf\n\tadd x19, x19, :lo12:inbuf\n\
         \tadrp x20, outbuf\n\tadd x20, x20, :lo12:outbuf\n",
    );
    let ld = |s: &mut String, op: &str, base: &str| {
        for g in 0..8 {
            let r: Vec<String> = (0..4).map(|k| format!("v{}.16b", 4 * g + k)).collect();
            s.push_str(&format!("\t{op} {{{}}}, [{base}], #64\n", r.join(", ")));
        }
    };
    for w in words {
        ld(&mut s, "ld1", "x19");
        s.push_str(&format!(
            "\tmsr fpsr, xzr\n\t.inst {w:#010x}\n\tmrs x21, fpsr\n"
        ));
        ld(&mut s, "st1", "x20");
        s.push_str("\tstr x21, [x20], #16\n");
    }
    let per = 512 + 16;
    let n = words.len() * per;
    s.push_str(&format!(
        "\tmov x0, #1\n\tadrp x1, outbuf\n\tadd x1, x1, :lo12:outbuf\n\tldr x2, ={n}\n\
         \tmov x8, #64\n\tsvc #0\n\tmov x0, #0\n\tmov x8, #93\n\tsvc #0\n\t.ltorg\n\
         \t.data\n\t.p2align 4\ninbuf:\n\t.incbin \"in.bin\"\n\t.bss\n\t.p2align 4\noutbuf:\n\t.zero {n}\n"
    ));
    let mut bin = Vec::new();
    for r in ins {
        for v in r {
            bin.extend_from_slice(&v.to_le_bytes());
        }
    }
    std::fs::write(tmp.join("in.bin"), &bin).unwrap();
    std::fs::write(tmp.join("vfp.s"), s).unwrap();
    let ok = |c: &mut Command| c.output().is_ok_and(|o| o.status.success());
    assert!(ok(Command::new("clang")
        .args([
            "--target=aarch64-linux-gnu",
            "-march=armv8-a",
            "-c",
            "vfp.s",
            "-o",
            "vfp.o"
        ])
        .current_dir(tmp)));
    assert!(ok(Command::new("ld.lld")
        .args(["-static", "-o", "vfp", "vfp.o"])
        .current_dir(tmp)));
    let out = Command::new(qemu().expect("QEMU checked by setup"))
        .args(["-cpu", "max", "./vfp"])
        .current_dir(tmp)
        .output()
        .unwrap();
    assert!(out.status.success(), "qemu failed: {:?}", out.status);
    assert_eq!(
        out.stdout.len(),
        n,
        "qemu wrote {} of {n} bytes",
        out.stdout.len()
    );
    out.stdout
        .chunks(per)
        .map(|c| {
            let mut r = [0u128; 32];
            for (k, v) in r.iter_mut().enumerate() {
                *v = u128::from_le_bytes(c[16 * k..16 * k + 16].try_into().unwrap());
            }
            (r, u64::from_le_bytes(c[512..520].try_into().unwrap()))
        })
        .collect()
}

/// The trusted model's registers and FPSR after one case.
fn lean_run(d: &mut Driver, w: u32, r: &Regs) -> (Regs, u64) {
    d.send("new");
    for (k, v) in r.iter().enumerate() {
        d.send(&format!("vreg {k:x} {v:x}"));
    }
    d.send("fpsr 0");
    let a = d.ask(&format!("upexec {w:x}"));
    assert_eq!(a, "ok", "upexec {w:08x}");
    let vs: Vec<u128> = d
        .ask("vregs")
        .split(' ')
        .skip(1)
        .map(|t| u128::from_str_radix(t, 16).unwrap())
        .collect();
    let f = d.ask("getfpsr");
    let f = u64::from_str_radix(f.trim_start_matches("fpsr "), 16).unwrap();
    (vs.try_into().unwrap(), f)
}

#[test]
fn a64_vfp_semantics_match_qemu() {
    let Some(bin) = setup() else {
        oracle::skipped("needs clang, ld.lld, llvm-mc, qemu-aarch64-static and a built lean/");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let texts = variants(&mut rng);
    let enc = assemble(&texts);
    let reps = 4;
    let mut names = Vec::new();
    let mut words = Vec::new();
    for (t, e) in texts.iter().zip(&enc) {
        let w = e.unwrap_or_else(|| panic!("llvm-mc rejects '{t}'"));
        for _ in 0..reps {
            names.push(t.clone());
            words.push(w);
        }
    }
    let ins: Vec<Regs> = words.iter().map(|_| random_regs(&mut rng)).collect();
    let outs = qemu_run(tmp.path(), &words, &ins);
    let mut d = Driver::start(&bin);
    let mut bad = Vec::new();
    for k in 0..words.len() {
        let (got, f) = lean_run(&mut d, words[k], &ins[k]);
        let (want, wf) = &outs[k];
        if let Some(r) = (0..32).find(|&j| got[j] != want[j]) {
            bad.push(format!(
                "{} ({:08x}) case {k}: v{r} qemu {:032x} model {:032x}",
                names[k], words[k], want[r], got[r]
            ));
        } else if f != *wf {
            bad.push(format!(
                "{} ({:08x}) case {k}: fpsr qemu {wf:08x} model {f:08x}",
                names[k], words[k]
            ));
        }
    }
    // teeth: another instruction's semantics (the next variant: another operation, form or
    // register) on the same state must disagree with QEMU almost always
    let mut same = 0;
    for k in (0..words.len()).step_by(reps) {
        let j = (k + reps) % words.len();
        if words[j] != words[k] && lean_run(&mut d, words[j], &ins[k]) == outs[k] {
            same += 1;
        }
    }
    let tried = words.len() / reps;
    assert!(
        same * 10 < tried,
        "{same} of {tried} cases agree with QEMU under another instruction's semantics"
    );
    d.quit();
    eprintln!(
        "a64 vfp: {} cases ({} instructions × {reps} random states), {} disagree",
        words.len(),
        words.len() / reps,
        bad.len()
    );
    assert!(
        bad.is_empty(),
        "the model and QEMU disagree:\n{}",
        bad[..bad.len().min(20)].join("\n")
    );
}

/// Exercise conversion boundaries explicitly, including both halves and aliased
/// destinations. All 32 registers and FPSR must agree with the existing oracle.
#[test]
fn a64_fp_width_conversion_matches_qemu() {
    let Some(bin) = setup() else {
        oracle::skipped("needs clang, ld.lld, llvm-mc, qemu-aarch64-static and a built lean/");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let mut rng = Rng(0x243f_6a88_85a3_08d3);
    let mut narrow = vec![
        0,
        1,
        0x000f_ffff_ffff_ffff,
        0x0010_0000_0000_0000,
        f64::INFINITY.to_bits(),
        0x7ff8_1234_5678_9abc,
        0x7ff0_0000_0000_0001,
    ];
    // Adjacent binary64 values around halfway points for binary32:
    // zero/subnormal, subnormal/normal, rounding near 1, and overflow.
    for midpoint in [
        2f64.powi(-150),
        3.0 * 2f64.powi(-150),
        2f64.powi(-126) - 2f64.powi(-150),
        1.0 + 2f64.powi(-24),
        1.0 + 3.0 * 2f64.powi(-24),
        2f64.powi(128) - 2f64.powi(103),
    ] {
        let bits = midpoint.to_bits();
        narrow.extend([bits - 1, bits, bits + 1]);
    }
    let widen: [u32; 12] = [
        0,
        1,
        2,
        0x007f_ffff,
        0x0080_0000,
        0x0080_0001,
        0x3f80_0000,
        0x3f80_0001,
        0x7f7f_ffff,
        0x7f80_0000,
        0x7fc0_1234,
        0x7f80_0001,
    ];
    let mut names = Vec::new();
    let mut states = Vec::new();
    for (op, dst, src, narrowing) in [
        ("fcvtn", "2s", "2d", true),
        ("fcvtn2", "4s", "2d", true),
        ("fcvtl", "2d", "2s", false),
        ("fcvtl2", "2d", "4s", false),
    ] {
        for (d, n) in [(0, 31), (31, 0), (5, 5)] {
            let count = if narrowing { narrow.len() } else { widen.len() };
            for k in 0..count {
                let mut regs = random_regs(&mut rng);
                regs[n] = if narrowing {
                    let lo = narrow[k] as u128;
                    let hi = (narrow[(k + 1) % count] ^ (1 << 63)) as u128;
                    lo | (hi << 64)
                } else {
                    (0..4).fold(0u128, |acc, lane| {
                        let bits = widen[(k + lane) % count] ^ (((lane % 2) as u32) << 31);
                        acc | ((bits as u128) << (32 * lane))
                    })
                };
                names.push(format!("{op} v{d}.{dst}, v{n}.{src}"));
                states.push(regs);
            }
        }
    }
    let words: Vec<u32> = assemble(&names).into_iter().map(Option::unwrap).collect();
    let expected = qemu_run(tmp.path(), &words, &states);
    let mut driver = Driver::start(&bin);
    for (k, (&word, state)) in words.iter().zip(&states).enumerate() {
        assert_eq!(
            lean_run(&mut driver, word, state),
            expected[k],
            "{} case {k} ({word:08x})",
            names[k]
        );
    }
    driver.quit();
    eprintln!("AArch64 FP width conversion: {} QEMU cases", words.len());
}
