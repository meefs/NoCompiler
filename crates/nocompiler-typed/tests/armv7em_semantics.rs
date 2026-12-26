//! The ARMv7E-M (Thumb-2) Lean semantics against the processor (CONTRIBUTING.md: an external
//! oracle wherever one exists), as `crates/nocompiler-rv/tests/semantics.rs` does for RV64.
//!
//! Random straight-line Thumb-2 programs over the integer and DSP instructions the model
//! executes (`NoCompiler.ISA.Armv7EM.exec` under `Profile.withDsp`, the step every Cortex-M theorem
//! is about) are assembled with clang for `thumbv7em`, linked with ld.lld and run under
//! `qemu-arm -cpu cortex-m4`, `-cpu cortex-m7` and `-cpu cortex-m33`. Operands lean on the boundaries (0, ±1, the
//! 32-bit extremes, `0x8000`, halfword pairs) where saturation, the Q flag, carries and
//! overflows differ. The programs mix 16- and 32-bit encodings, flag-setting forms, every
//! shift, IT blocks (including flag-setting 16-bit forms inside them, which do not set flags),
//! conditional branches, `cbz`/`cbnz`, loads and stores in every addressing mode with
//! writeback, `ldrd`/`strd`, `ldm`/`stm`, `push`/`pop`, literal-pool loads and the SY
//! barriers `dmb`/`dsb`/`isb`, the hints `wfi`/`yield`, the DSP `umaal` and
//! `smmul`/`smmla`/`smmls{r}`, and the exclusives `ldrex{b,h}`/`strex{b,h}`/`clrex`.
//!
//! Both runs stop at the program's `dump` label: qemu runs the dump code (stores of r0..r12,
//! sp, lr and `mrs apsr`, then a `write` system call); Lean prints the same bytes from its final
//! state. The 576 bytes (scratch buffer, registers, APSR's N Z C V Q bits, stack area) must be
//! identical. GE (APSR[19:16]) is not compared: the model has no GE state, and no instruction it
//! executes reads GE.
//!
//! Needs clang, ld.lld, qemu-arm (with M-profile user-mode support, qemu ≥ 8) and lake (CLANG,
//! LLD, QEMU_ARM, LAKE override them); skips, loudly, when one is missing.
//! Set NOCOMPILER_REQUIRE_THUMB_ORACLES=1 to make missing or unusable oracles fail the test.
//! NOCOMPILER_ARMV7EM_SEM_PROGRAMS sets the number of programs (default 64).

use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;

fn tool(var: &str, names: &[&str]) -> Option<String> {
    let cands: Vec<String> = match std::env::var(var) {
        Ok(v) => vec![v],
        Err(_) => names.iter().map(|s| s.to_string()).collect(),
    };
    cands.into_iter().find(|c| {
        Command::new(c)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
    })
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
    fn pick<'a>(&mut self, xs: &[&'a str]) -> &'a str {
        xs[self.below(xs.len() as u64) as usize]
    }
    fn coin(&mut self) -> bool {
        self.below(2) == 0
    }
}

/// Destinations: never r10 (the addressing scratch), r11 (the buffer), sp or pc.
const DST: [&str; 11] = [
    "r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "r8", "r9", "r12",
];
/// Sources: any general register but sp and pc.
const SRC: [&str; 14] = [
    "r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "r8", "r9", "r10", "r11", "r12", "lr",
];
/// The CPUs every program runs on: ARMv7E-M (cortex-m4, cortex-m7) and ARMv8-M Mainline with
/// the DSP extension (cortex-m33), whose integer and DSP instructions are the ARMv7E-M ones.
const CPUS: [&str; 3] = ["cortex-m4", "cortex-m7", "cortex-m33"];
const LOW: [&str; 8] = ["r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7"];
const CONDS: [&str; 14] = [
    "eq", "ne", "cs", "cc", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le",
];

fn dst(r: &mut Rng) -> &'static str {
    r.pick(&DST)
}
fn src(r: &mut Rng) -> &'static str {
    r.pick(&SRC)
}
fn low(r: &mut Rng) -> &'static str {
    r.pick(&LOW)
}

/// Interesting 32-bit values.
fn value(r: &mut Rng) -> u32 {
    match r.below(14) {
        0 => 0,
        1 => 1,
        2 => u32::MAX,
        3 => 0x7fff_ffff,
        4 => 0x8000_0000,
        5 => 0x0000_8000,
        6 => 0x0000_7fff,
        7 => 0xffff_8000,
        8 => 0x8000_8000,
        9 => 0x7fff_7fff,
        10 => 0x0001_0001,
        11 => r.below(64) as u32,
        _ => r.next() as u32,
    }
}

/// A Thumb-2 modified immediate (ThumbExpandImm), in every one of its forms.
fn modimm(r: &mut Rng) -> u32 {
    let b = r.below(256) as u32;
    match r.below(5) {
        0 => b,
        1 => b | b << 16,
        2 => (b | b << 16) << 8,
        3 => b * 0x0101_0101,
        _ => (0x80 | (b & 0x7f)).rotate_right(8 + r.below(24) as u32),
    }
}

/// `, <shift> #n` (or nothing) for a register operand. RRX is outside the model (`unsupported_instructions_have_no_step`).
fn shift(r: &mut Rng) -> String {
    match r.below(7) {
        0 | 1 => String::new(),
        2 => format!(", lsl #{}", 1 + r.below(31)),
        3 => format!(", lsr #{}", 1 + r.below(32)),
        4 => format!(", asr #{}", 1 + r.below(32)),
        5 => format!(", ror #{}", 1 + r.below(31)),
        _ => format!(", lsl #{}", 1 + r.below(31)),
    }
}

fn s_(r: &mut Rng) -> &'static str {
    if r.coin() { "s" } else { "" }
}

/// One data-processing, multiply, DSP or memory instruction with condition suffix `c` (empty
/// outside an IT block). Single line: fit for an IT block body.
fn body(r: &mut Rng, c: &str) -> String {
    const ALU: &[&str] = &[
        "add", "sub", "rsb", "adc", "sbc", "and", "orr", "eor", "bic", "orn",
    ];
    const ALUI: &[&str] = &["add", "sub", "rsb", "and", "orr", "eor", "bic", "orn"];
    const NARROW: &[&str] = &[
        "ands", "eors", "adcs", "sbcs", "orrs", "bics", "mvns", "tst", "cmp", "cmn", "muls",
    ];
    match r.below(40) {
        0..=3 => {
            let op = r.pick(ALU);
            let sh = shift(r);
            format!("{op}{}{c} {}, {}, {}{sh}", s_(r), dst(r), src(r), src(r))
        }
        4..=6 => format!(
            "{}{}{c} {}, {}, #{:#x}",
            r.pick(ALUI),
            s_(r),
            dst(r),
            src(r),
            modimm(r)
        ),
        7 => format!(
            "{}{c} {}, {}, #{}",
            r.pick(&["addw", "subw"]),
            dst(r),
            src(r),
            r.below(4096)
        ),
        // the 16-bit forms (flag-setting outside an IT block, not inside)
        8 | 9 => {
            let (d, m) = (low(r), low(r));
            match r.below(6) {
                0 => format!("{}{c} {d}, {}, {m}", r.pick(&["adds", "subs"]), low(r)),
                1 => format!(
                    "{}{c} {d}, {}, #{}",
                    r.pick(&["adds", "subs"]),
                    low(r),
                    r.below(8)
                ),
                2 => {
                    let op = r.pick(&["adds", "subs", "movs", "cmp"]);
                    // inside an IT block the flag-setting forms are 32-bit: three operands
                    let dd = if c.is_empty() || op == "movs" || op == "cmp" {
                        String::new()
                    } else {
                        format!("{d}, ")
                    };
                    format!("{op}{c} {d}, {dd}#{}", r.below(256))
                }
                3 => format!(
                    "{}{c} {d}, {m}, #{}",
                    r.pick(&["lsls", "lsrs", "asrs"]),
                    1 + r.below(31)
                ),
                4 => {
                    let dd = if c.is_empty() {
                        String::new()
                    } else {
                        format!("{d}, ")
                    };
                    format!(
                        "{}{c} {d}, {dd}{m}",
                        r.pick(&["lsls", "lsrs", "asrs", "rors"])
                    )
                }
                _ => {
                    let op = r.pick(NARROW);
                    if op == "muls" && c.is_empty() {
                        format!("muls {d}, {m}, {d}")
                    } else if op == "muls" {
                        format!("mul{c} {d}, {m}, {d}")
                    } else {
                        let dd = if c.is_empty() || ["tst", "cmp", "cmn", "mvns"].contains(&op) {
                            String::new()
                        } else {
                            format!("{d}, ")
                        };
                        format!("{op}{c} {d}, {dd}{m}")
                    }
                }
            }
        }
        10 => format!("{}{c} {}, {}", r.pick(&["add", "mov"]), dst(r), src(r)),
        11 | 12 => match r.below(6) {
            0 => format!("mov{}{c} {}, #{:#x}", s_(r), dst(r), modimm(r)),
            1 => format!("mvn{}{c} {}, #{:#x}", s_(r), dst(r), modimm(r)),
            2 => format!("mvn{}{c} {}, {}{}", s_(r), dst(r), src(r), shift(r)),
            3 => format!("movw{c} {}, #{}", dst(r), r.below(65536)),
            4 => format!("movt{c} {}, #{}", dst(r), r.below(65536)),
            _ => format!("mov{}{c}.w {}, {}", s_(r), dst(r), src(r)),
        },
        13 | 14 => match r.below(4) {
            0 => format!(
                "{}{c} {}, #{:#x}",
                r.pick(&["cmp", "cmn", "tst"]),
                src(r),
                modimm(r)
            ),
            _ => format!(
                "{}{c}.w {}, {}{}",
                r.pick(&["cmp", "cmn", "tst"]),
                src(r),
                src(r),
                shift(r)
            ),
        },
        15 | 16 => match r.below(3) {
            0 => {
                let op = r.pick(&["lsl", "lsr", "asr", "ror"]);
                let n = match op {
                    "lsl" | "ror" => 1 + r.below(31),
                    _ => 1 + r.below(32),
                };
                format!("{op}{}{c}.w {}, {}, #{n}", s_(r), dst(r), src(r))
            }
            1 => format!(
                "{}{}{c}.w {}, {}, #{}",
                r.pick(&["lsr", "asr"]),
                s_(r),
                dst(r),
                src(r),
                1 + r.below(32)
            ),
            _ => format!(
                "{}{}{c}.w {}, {}, {}",
                r.pick(&["lsl", "lsr", "asr", "ror"]),
                s_(r),
                dst(r),
                src(r),
                src(r)
            ),
        },
        17 | 18 => match r.below(5) {
            0 => format!("mul{c} {}, {}, {}", dst(r), src(r), src(r)),
            1 => format!(
                "{}{c} {}, {}, {}, {}",
                r.pick(&["mla", "mls"]),
                dst(r),
                src(r),
                src(r),
                src(r)
            ),
            _ => {
                let lo = dst(r);
                let hi = loop {
                    let h = dst(r);
                    if h != lo {
                        break h;
                    }
                };
                format!(
                    "{}{c} {lo}, {hi}, {}, {}",
                    r.pick(&["umull", "smull", "umlal", "smlal"]),
                    src(r),
                    src(r)
                )
            }
        },
        19 | 20 => match r.below(6) {
            0 => format!(
                "{}{c} {}, {}",
                r.pick(&["clz", "rev", "rev16", "revsh", "rbit"]),
                dst(r),
                src(r)
            ),
            1 => format!(
                "{}{c}.w {}, {}, ror #{}",
                r.pick(&["sxtb", "sxth", "uxtb", "uxth"]),
                dst(r),
                src(r),
                8 * r.below(4)
            ),
            2 => {
                let lsb = r.below(32);
                let w = 1 + r.below(32 - lsb);
                format!(
                    "{}{c} {}, {}, #{lsb}, #{w}",
                    r.pick(&["ubfx", "sbfx"]),
                    dst(r),
                    src(r)
                )
            }
            3 => {
                let lsb = r.below(32);
                let w = 1 + r.below(32 - lsb);
                if r.coin() {
                    format!("bfi{c} {}, {}, #{lsb}, #{w}", dst(r), src(r))
                } else {
                    format!("bfc{c} {}, #{lsb}, #{w}", dst(r))
                }
            }
            4 => {
                let sh = match r.below(3) {
                    0 => String::new(),
                    1 => format!(", lsl #{}", 1 + r.below(31)),
                    _ => format!(", asr #{}", 1 + r.below(31)),
                };
                if r.coin() {
                    format!("ssat{c} {}, #{}, {}{sh}", dst(r), 1 + r.below(32), src(r))
                } else {
                    format!("usat{c} {}, #{}, {}{sh}", dst(r), r.below(32), src(r))
                }
            }
            _ => format!(
                "{}{c} {}, {}",
                r.pick(&["sxtb", "sxth", "uxtb", "uxth"]),
                low(r),
                low(r)
            ),
        },
        // the DSP extension
        21..=25 => match r.below(8) {
            0 => format!(
                "{}{c} {}, {}, {}",
                r.pick(&["smulbb", "smulbt", "smultb", "smultt"]),
                dst(r),
                src(r),
                src(r)
            ),
            1 => format!(
                "{}{c} {}, {}, {}, {}",
                r.pick(&["smlabb", "smlabt", "smlatb", "smlatt"]),
                dst(r),
                src(r),
                src(r),
                src(r)
            ),
            2 => format!(
                "{}{c} {}, {}, {}",
                r.pick(&["smuad", "smuadx"]),
                dst(r),
                src(r),
                src(r)
            ),
            3 => format!(
                "{}{c} {}, {}, {}, {}",
                r.pick(&["smlad", "smladx"]),
                dst(r),
                src(r),
                src(r),
                src(r)
            ),
            4 => format!(
                "{}{c} {}, {}, {}",
                r.pick(&["qadd", "qsub", "qdadd", "qdsub"]),
                dst(r),
                src(r),
                src(r)
            ),
            5 => format!(
                "{}{c} {}, {}, {}",
                r.pick(&["sadd16", "ssub16", "uadd16", "usub16"]),
                dst(r),
                src(r),
                src(r)
            ),
            6 => {
                let lo = dst(r);
                let hi = loop {
                    let h = dst(r);
                    if h != lo {
                        break h;
                    }
                };
                format!("umaal{c} {lo}, {hi}, {}, {}", src(r), src(r))
            }
            _ => {
                if r.coin() {
                    format!(
                        "{}{c} {}, {}, {}",
                        r.pick(&["smmul", "smmulr"]),
                        dst(r),
                        src(r),
                        src(r)
                    )
                } else {
                    format!(
                        "{}{c} {}, {}, {}, {}",
                        r.pick(&["smmla", "smmlar", "smmls", "smmlsr"]),
                        dst(r),
                        src(r),
                        src(r),
                        src(r)
                    )
                }
            }
        },
        // loads and stores off the buffer (r11)
        26..=31 => {
            const W: &[(&str, &str, u64)] = &[
                ("ldr", "str", 4),
                ("ldrh", "strh", 2),
                ("ldrb", "strb", 1),
                ("ldrsh", "strh", 2),
                ("ldrsb", "strb", 1),
            ];
            let (ld, st, w) = W[r.below(W.len() as u64) as usize];
            let off = w * r.below(256 / w);
            if r.coin() {
                format!("{ld}{c} {}, [r11, #{off}]", dst(r))
            } else {
                format!("{st}{c} {}, [r11, #{off}]", src(r))
            }
        }
        32 | 33 => {
            let off = 4 * r.below(63);
            let a = dst(r);
            if r.coin() {
                let b = loop {
                    let b = dst(r);
                    if b != a {
                        break b;
                    }
                };
                format!("ldrd{c} {a}, {b}, [r11, #{off}]")
            } else {
                format!("strd{c} {a}, {}, [r11, #{off}]", src(r))
            }
        }
        34 => format!("ldr{c} {}, ={:#x}", dst(r), value(r)),
        _ => format!(
            "{}{}{c} {}, {}, {}{}",
            r.pick(&["add", "sub", "and", "orr", "eor", "adc", "sbc"]),
            s_(r),
            dst(r),
            src(r),
            src(r),
            shift(r)
        ),
    }
}

/// One step of a program: a body instruction, or one that needs set-up lines, a label or an IT
/// block. `depth` is the bytes pushed on the stack area.
fn step(r: &mut Rng, label: &mut usize, depth: &mut u64) -> String {
    match r.below(30) {
        0..=2 => {
            // IT block of 1..4 instructions
            let n = 1 + r.below(4) as usize;
            let c = r.pick(&CONDS);
            let inv = |c: &str| -> &'static str {
                let k = CONDS.iter().position(|x| *x == c).unwrap();
                CONDS[k ^ 1]
            };
            let mut mask = String::new();
            let mut conds = vec![c];
            for _ in 1..n {
                if r.coin() {
                    mask.push('t');
                    conds.push(c);
                } else {
                    mask.push('e');
                    conds.push(inv(c));
                }
            }
            let mut s = format!("it{mask} {c}");
            for k in &conds {
                write!(s, "\n  {}", body(r, k)).unwrap();
            }
            s
        }
        3 => {
            // a conditional branch over one instruction
            *label += 1;
            let w = if r.coin() { ".w" } else { "" };
            format!(
                "b{}{w} .L{label}\n  {}\n.L{label}:",
                r.pick(&CONDS),
                body(r, "")
            )
        }
        4 => {
            *label += 1;
            format!(
                "{} {}, .L{label}\n  {}\n.L{label}:",
                r.pick(&["cbz", "cbnz"]),
                low(r),
                body(r, "")
            )
        }
        5 => {
            // an IT block ending in a branch
            *label += 1;
            let c = r.pick(&CONDS);
            format!("it {c}\n  b{c} .L{label}\n  {}\n.L{label}:", body(r, ""))
        }
        6 => {
            // a division by a non-zero register (the model has no step for division by zero)
            let m = dst(r);
            format!(
                "orr {m}, {m}, #0x10000\n  {} {}, {}, {m}",
                r.pick(&["sdiv", "udiv"]),
                dst(r),
                src(r)
            )
        }
        7 => {
            // the INT_MIN / -1 division
            let (n, m) = (dst(r), dst(r));
            if n == m {
                return body(r, "");
            }
            format!(
                "ldr {n}, =0x80000000\n  mov.w {m}, #-1\n  sdiv {}, {n}, {m}",
                dst(r)
            )
        }
        8 | 9 => {
            // pre- and post-indexed accesses with writeback off r10 = r11 + 128
            let off = 4 * r.below(31);
            let sign = if r.coin() { "-" } else { "" };
            let (ld, st, w) = match r.below(3) {
                0 => ("ldr", "str", 4),
                1 => ("ldrh", "strh", 2),
                _ => ("ldrsb", "strb", 1),
            };
            let off = off - off % w;
            let mode = if r.coin() {
                format!("[r10, #{sign}{off}]!")
            } else {
                format!("[r10], #{sign}{off}")
            };
            let rt = if r.coin() { dst(r) } else { "r12" };
            if r.coin() {
                format!("add.w r10, r11, #128\n  {ld} {rt}, {mode}")
            } else {
                format!("add.w r10, r11, #128\n  {st} {}, {mode}", rt)
            }
        }
        10 => {
            // register offset
            let k = r.below(64);
            format!(
                "mov.w r10, #{k}\n  {}",
                match r.below(3) {
                    0 => format!("ldr {}, [r11, r10, lsl #2]", dst(r)),
                    1 => format!("ldrh {}, [r11, r10, lsl #1]", dst(r)),
                    _ => format!("strb {}, [r11, r10]", src(r)),
                }
            )
        }
        11 => {
            // ldrd/strd with writeback
            let off = 4 * r.below(30);
            let a = dst(r);
            let b = loop {
                let b = dst(r);
                if b != a {
                    break b;
                }
            };
            let mode = if r.coin() {
                format!("[r10, #-{off}]!")
            } else {
                format!("[r10], #{off}")
            };
            let op = r.pick(&["ldrd", "strd"]);
            format!("add.w r10, r11, #128\n  {op} {a}, {b}, {mode}")
        }
        12 | 13 => {
            // ldm/stm off r10
            let mut regs: Vec<&str> = DST.iter().copied().filter(|_| r.below(3) == 0).collect();
            // two registers at least: a one-register LDM/STM (T2) is UNPREDICTABLE
            while regs.len() < 2 {
                let d = dst(r);
                if !regs.contains(&d) {
                    regs.push(d);
                }
            }
            regs.sort_by_key(|x| DST.iter().position(|y| y == x));
            let k = 4 * r.below(64 - regs.len() as u64);
            let wb = if r.coin() { "!" } else { "" };
            let op = r.pick(&["ldm", "stm"]);
            format!(
                "add.w r10, r11, #{k}\n  {op}{} r10{wb}, {{{}}}",
                if r.coin() { ".w" } else { "" },
                regs.join(", ")
            )
        }
        14 | 15 => {
            // push and pop within the stack area
            let mut regs: Vec<&str> = DST.iter().copied().filter(|_| r.below(4) == 0).collect();
            if regs.is_empty() {
                regs.push(dst(r));
            }
            let n = 4 * regs.len() as u64;
            if *depth >= n && r.coin() {
                *depth -= n;
                format!("pop {{{}}}", regs.join(", "))
            } else if *depth + n + 4 <= 240 {
                let with_lr = r.coin();
                if with_lr {
                    regs.push("lr");
                }
                *depth += 4 * regs.len() as u64;
                format!("push {{{}}}", regs.join(", "))
            } else {
                body(r, "")
            }
        }
        16 => {
            *label += 1;
            format!("adr.w {}, .L{label}\n  {}\n.L{label}:", dst(r), body(r, ""))
        }
        17 => {
            // a barrier between two stores and loads (no architectural effect: `Instr.barrier`)
            format!(
                "str {}, [r11, #{}]\n  {} sy\n  ldr {}, [r11, #{}]",
                src(r),
                4 * r.below(32),
                r.pick(&["dmb", "dsb", "isb"]),
                dst(r),
                4 * r.below(32)
            )
        }
        // the hints the model runs as `nop` (no architectural effect on its state)
        18 => format!(
            "{}\n  {}",
            r.pick(&[
                "wfi", "yield", "wfe", "sev", "wfi.w", "yield.w", "wfe.w", "sev.w"
            ]),
            body(r, "")
        ),
        // Exclusives, in self-contained blocks (the monitor is clear before and after each):
        // `ldrex`; register-only work; `strex` at the same address and size (succeeds), or with
        // a `clrex` before the `strex` (fails). QEMU also compares the address and the memory
        // value; Cortex-M does not. Which of a different address or an intervening store makes
        // a `strex` fail is IMPLEMENTATION DEFINED, so neither is generated.
        19 => {
            let (suffix, size) = [("", 4), ("b", 1), ("h", 2)][r.below(3) as usize];
            let off = size * r.below(64 / size);
            let (setup, addr) = if size == 4 && r.coin() {
                (String::new(), format!("[r11, #{off}]"))
            } else {
                (format!("add.w r10, r11, #{off}\n  "), "[r10]".to_string())
            };
            let rt = dst(r);
            let rd = loop {
                let d = dst(r);
                if d != rt {
                    break d;
                }
            };
            let rv = loop {
                let v = src(r);
                if v != rd {
                    break v;
                }
            };
            let middle = match r.below(3) {
                0 => String::new(),
                1 => format!("adds {rt}, {rt}, #1\n  "),
                _ => "clrex\n  ".to_string(),
            };
            format!("{setup}ldrex{suffix} {rt}, {addr}\n  {middle}strex{suffix} {rd}, {rv}, {addr}")
        }
        20 => format!("clrex\n  {}", body(r, "")),
        // PRIMASK reads (0 in both: qemu-arm runs unprivileged and ignores the writes, so
        // `msr primask` and `cpsid`/`cpsie` are not generated)
        21 => format!("mrs {}, primask\n  {}", dst(r), body(r, "")),
        _ => body(r, ""),
    }
}

/// A random program; its `dump` label ends what both machines run.
fn program(seed: u64) -> String {
    let mut r = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let mut s = String::from(
        ".syntax unified\n.thumb\n.text\n.globl _start\n.globl dump\n.thumb_func\n_start:\n  ldr r11, =buf\n  ldr r0, =stktop\n  mov sp, r0\n",
    );
    for name in DST.iter().chain(["r10", "lr"].iter()) {
        writeln!(s, "  ldr {name}, ={:#x}", value(&mut r)).unwrap();
    }
    writeln!(s, "  cmp {}, {}", src(&mut r), src(&mut r)).unwrap();
    let (mut label, mut depth) = (0, 0);
    for k in 0..80 {
        writeln!(s, "  {}", step(&mut r, &mut label, &mut depth)).unwrap();
        // keep the literal pool within the 16-bit forms' reach
        if k % 20 == 19 {
            label += 1;
            writeln!(s, "  b .L{label}\n  .ltorg\n.L{label}:").unwrap();
        }
    }
    s.push_str("dump:\n");
    for (k, name) in [
        "r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "r8", "r9", "r10", "r11", "r12", "sp", "lr",
    ]
    .iter()
    .enumerate()
    {
        writeln!(s, "  str {name}, [r11, #{}]", 256 + 4 * k).unwrap();
    }
    s.push_str(
        "  mrs r0, apsr\n  str r0, [r11, #316]\n  movs r0, #1\n  mov r1, r11\n  mov.w r2, #576\n  movs r7, #4\n  svc 0\n  movs r0, #0\n  movs r7, #1\n  svc 0\n  .ltorg\n",
    );
    s.push_str(".data\n.balign 8\nbuf:\n");
    for _ in 0..64 {
        writeln!(s, "  .word {:#x}", value(&mut r)).unwrap();
    }
    s.push_str("regsave:\n  .space 64\nstk:\n  .space 256\nstktop:\n");
    s
}

/// The allocated sections (address, bytes), `entry`, and the addresses of `buf` and `dump`,
/// of an ELF32 little-endian executable; the first section is `.text`.
struct Elf {
    text: (u32, Vec<u8>),
    sections: Vec<(u32, Vec<u8>)>,
    entry: u32,
    buf: u32,
    dump: u32,
}

fn parse(b: &[u8]) -> Elf {
    let u16_ = |o: usize| u16::from_le_bytes([b[o], b[o + 1]]) as usize;
    let u32_ = |o: usize| u32::from_le_bytes(b[o..o + 4].try_into().unwrap());
    let (entry, shoff, shentsize, shnum, shstrndx) = (
        u32_(0x18),
        u32_(0x20) as usize,
        u16_(0x2e),
        u16_(0x30),
        u16_(0x32),
    );
    let sh = |k: usize| shoff + k * shentsize;
    let cstr = |o: usize| {
        let e = b[o..].iter().position(|c| *c == 0).unwrap();
        String::from_utf8_lossy(&b[o..o + e]).to_string()
    };
    let strtab_of = |k: usize| u32_(sh(k) + 0x10) as usize;
    let shstr = strtab_of(shstrndx);
    let (mut text, mut sections, mut buf, mut dump) = (None, Vec::new(), 0, 0);
    for k in 0..shnum {
        let h = sh(k);
        let (name, ty, flags, addr, off, size) = (
            cstr(shstr + u32_(h) as usize),
            u32_(h + 4),
            u32_(h + 8),
            u32_(h + 0xc),
            u32_(h + 0x10) as usize,
            u32_(h + 0x14) as usize,
        );
        if ty == 1 && flags & 2 != 0 {
            let bytes = b[off..off + size].to_vec();
            if name == ".text" {
                text = Some((addr, bytes.clone()));
            }
            sections.push((addr, bytes));
        }
        if ty == 2 {
            let strtab = strtab_of(u32_(h + 0x18) as usize);
            for e in (off..off + size).step_by(16) {
                match cstr(strtab + u32_(e) as usize).as_str() {
                    "buf" => buf = u32_(e + 4),
                    "dump" => dump = u32_(e + 4) & !1,
                    _ => {}
                }
            }
        }
    }
    Elf {
        text: text.expect(".text"),
        sections,
        entry,
        buf,
        dump,
    }
}

const LEAN_PRELUDE: &str = r#"import NoCompiler.ISA.Armv7EM.Model.Machine
open NoCompiler NoCompiler.ISA.Armv7EM

/-- Memory holding the image's sections and zero elsewhere. -/
def memOf32 (segs : List (Addr32 × ByteArray)) : Addr32 → Byte := fun a =>
  match segs.find? (fun (b, bs) => (a - b).toNat < bs.size) with
  | some (b, bs) => BitVec.ofNat 8 (bs.get! (a - b).toNat).toNat
  | none => 0

def hex8 (n : Nat) : String :=
  let d := fun k => if k < 10 then Char.ofNat (48 + k) else Char.ofNat (87 + k)
  String.ofList [d (n / 16 % 16), d (n % 16)]

def hexLE (v : Nat) (n : Nat) : String :=
  String.join ((List.range n).map fun k => hex8 (v >>> (8 * k)))

/-- Run under `Profile.withDsp` until `pc = stop`. -/
def runTo (c : Code) (stop : Addr32) : Nat → State → Except String State
  | 0, _ => .error "out of fuel"
  | n + 1, s =>
    if s.pc == stop then .ok s
    else match c.instr s.pc with
      | none => .error s!"no instruction at {s.pc.toHex}"
      | some i => match exec Profile.withDsp i s with
        | none => .error s!"no step at {s.pc.toHex}: {repr i}"
        | some s' => runTo c stop n s'

/-- The bytes the program's dump code writes: the buffer, r0..r12 sp lr, APSR (N Z C V Q),
    the stack area. -/
def dumpOf (buf : Addr32) (s : State) : String :=
  let bytes (a : Addr32) (n : Nat) := String.join ((List.range n).map fun k =>
    hex8 (s.mem (a + BitVec.ofNat 32 k)).toNat)
  let regs := String.join ((List.range 15).map fun k =>
    hexLE (if h : k < 16 then (s.regs ⟨k, h⟩).toNat else 0) 4)
  let b := fun (f : Bool) (k : Nat) => if f then 2 ^ k else 0
  let apsr := b s.flagN 31 + b s.flagZ 30 + b s.flagC 29 + b s.flagV 28 + b s.flagQ 27
  bytes buf 256 ++ regs ++ hexLE apsr 4 ++ bytes (buf + 320#32) 256

def initial (entry : Addr32) (m : Addr32 → Byte) : State :=
  { regs := fun _ => 0, pc := entry, flagN := false, flagZ := false, flagC := false,
    flagV := false, flagQ := false, itState := 0, mem := m }

"#;

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// Clear APSR's GE, IT and exception bits in a dump: only N Z C V Q are compared.
fn mask_apsr(d: &mut [u8]) {
    let o = 256 + 60;
    let w = u32::from_le_bytes(d[o..o + 4].try_into().unwrap()) & 0xf800_0000;
    d[o..o + 4].copy_from_slice(&w.to_le_bytes());
}

#[test]
fn armv7em_lean_semantics_agree_with_qemu_cortex_m() {
    let require_oracles = std::env::var("NOCOMPILER_REQUIRE_THUMB_ORACLES").as_deref() == Ok("1");
    let clang = tool("CLANG", &["clang"]);
    let lld = tool("LLD", &["ld.lld", "ld.lld-20", "ld.lld-19", "ld.lld-18"]);
    let qemu = tool("QEMU_ARM", &["qemu-arm", "qemu-arm-static"]);
    let lake = tool("LAKE", &["lake"]);
    let (Some(clang), Some(lld), Some(qemu), Some(lake)) =
        (clang.clone(), lld.clone(), qemu.clone(), lake.clone())
    else {
        let missing: Vec<&str> = [
            ("clang", &clang),
            ("ld.lld", &lld),
            ("qemu-arm", &qemu),
            ("lake", &lake),
        ]
        .into_iter()
        .filter(|(_, t)| t.is_none())
        .map(|(n, _)| n)
        .collect();
        let message = format!(
            "Thumb differential test needs clang, ld.lld, qemu-arm and lake; not runnable with --version: {}",
            missing.join(", ")
        );
        assert!(!require_oracles, "{message}");
        eprintln!("SKIPPED: {message}");
        return;
    };
    let n: u64 = std::env::var("NOCOMPILER_ARMV7EM_SEM_PROGRAMS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(64);
    let dir = std::env::temp_dir().join(format!("nocompiler-armv7em-sem-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    // qemu's user mode could not run M-profile CPUs before 8 (7.2 asserts in page_set_flags):
    // skip, loudly, when it cannot run a program that only exits
    let probe = dir.join("probe.S");
    std::fs::write(
        &probe,
        ".syntax unified\n.thumb\n.text\n.globl _start\n.thumb_func\n_start:\n  movs r0, #0\n  movs r7, #1\n  svc 0\n",
    )
    .unwrap();
    let probed = Command::new(&clang)
        .args(["--target=thumbv7em-none-eabi", "-mcpu=cortex-m4", "-c"])
        .arg(&probe)
        .arg("-o")
        .arg(dir.join("probe.o"))
        .status()
        .is_ok_and(|s| s.success())
        && Command::new(&lld)
            .args(["-static", "-e", "_start"])
            .arg(dir.join("probe.o"))
            .arg("-o")
            .arg(dir.join("probe.elf"))
            .status()
            .is_ok_and(|s| s.success());
    assert!(probed, "clang or ld.lld failed on the probe program");
    for cpu in CPUS {
        let out = Command::new(&qemu)
            .args(["-cpu", cpu])
            .arg(dir.join("probe.elf"))
            .output();
        if !out.as_ref().is_ok_and(|o| o.status.success()) {
            let message = format!(
                "{qemu} -cpu {cpu} cannot run a \
                 Thumb program that only exits (qemu >= 8 needed): {}",
                out.map(|o| String::from_utf8_lossy(&o.stderr).into_owned())
                    .unwrap_or_else(|e| e.to_string())
            );
            assert!(!require_oracles, "{message}");
            eprintln!("SKIPPED: {message}");
            return;
        }
    }
    let mut lean = String::from(LEAN_PRELUDE);
    let mut want = Vec::new();
    for p in 0..n {
        let asm = dir.join(format!("p{p}.S"));
        let obj = dir.join(format!("p{p}.o"));
        let elf = dir.join(format!("p{p}.elf"));
        std::fs::write(&asm, program(p)).unwrap();
        let out = Command::new(&clang)
            .args(["--target=thumbv7em-none-eabi", "-mcpu=cortex-m4", "-c"])
            .arg(&asm)
            .arg("-o")
            .arg(&obj)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "clang failed on {}:\n{}",
            asm.display(),
            String::from_utf8_lossy(&out.stderr)
        );
        let ok = Command::new(&lld)
            .args(["-static", "-e", "_start"])
            .arg(&obj)
            .arg("-o")
            .arg(&elf)
            .status()
            .unwrap()
            .success();
        assert!(ok, "ld.lld failed on {}", obj.display());
        let mut dumps = Vec::new();
        for cpu in CPUS {
            let out = Command::new(&qemu)
                .args(["-cpu", cpu])
                .arg(&elf)
                .output()
                .unwrap();
            assert!(
                out.status.success() && out.stdout.len() == 576,
                "qemu -cpu {cpu} failed on {} ({:?}, {} bytes): {}",
                elf.display(),
                out.status,
                out.stdout.len(),
                String::from_utf8_lossy(&out.stderr)
            );
            let mut d = out.stdout;
            mask_apsr(&mut d);
            dumps.push(d);
        }
        for (cpu, d) in CPUS.iter().zip(&dumps).skip(1) {
            assert_eq!(
                &dumps[0],
                d,
                "cortex-m4 and {cpu} differ on {}",
                elf.display()
            );
        }
        want.push(hex(&dumps[0]));

        let e = parse(&std::fs::read(&elf).unwrap());
        let hws: Vec<String> = e
            .text
            .1
            .chunks(2)
            .map(|h| format!("0x{:04x}#16", u16::from_le_bytes([h[0], h[1]])))
            .collect();
        writeln!(
            lean,
            "def code{p} : Code := ⟨0x{:x}#32, #[{}]⟩",
            e.text.0,
            hws.join(", ")
        )
        .unwrap();
        let segs: Vec<String> = e
            .sections
            .iter()
            .map(|(a, b)| {
                let bs: Vec<String> = b.iter().map(|x| x.to_string()).collect();
                format!("(0x{a:x}#32, ⟨#[{}]⟩)", bs.join(", "))
            })
            .collect();
        writeln!(
            lean,
            "def mem{p} : Addr32 → Byte := memOf32 [{}]",
            segs.join(", ")
        )
        .unwrap();
        writeln!(
            lean,
            "#eval IO.println (match runTo code{p} 0x{:x}#32 100000 (initial 0x{:x}#32 mem{p}) with\n  | .ok s => \"P{p} \" ++ dumpOf 0x{:x}#32 s\n  | .error m => \"P{p} FAULT \" ++ m)\n",
            e.dump,
            e.entry & !1,
            e.buf
        )
        .unwrap();
    }
    let file = dir.join("Armv7emSemantics.lean");
    std::fs::write(&file, &lean).unwrap();
    let out = Command::new(&lake)
        .args(["env", "lean"])
        .arg(&file)
        .current_dir(root().join("lean"))
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "lean failed:\n{stdout}\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let mut bad = Vec::new();
    for (p, w) in want.iter().enumerate() {
        let got = stdout
            .lines()
            .find_map(|l| l.strip_prefix(&format!("P{p} ")))
            .unwrap_or("missing");
        if got != w {
            bad.push(format!(
                "program {p} ({}): {}{}",
                dir.join(format!("p{p}.S")).display(),
                describe(got, w),
                disasm_at(&dir.join(format!("p{p}.elf")), got)
            ));
        }
    }
    eprintln!(
        "{n} programs compared against qemu-arm -cpu {}",
        CPUS.join(", ")
    );
    assert!(
        bad.is_empty(),
        "{} programs differ:\n{}",
        bad.len(),
        bad.join("\n")
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// Where a Lean dump and a qemu dump differ, by field.
fn describe(got: &str, want: &str) -> String {
    if got.starts_with("FAULT") || got == "missing" {
        return format!("lean {got}");
    }
    let field = |byte: usize| -> String {
        const R: [&str; 16] = [
            "r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "r8", "r9", "r10", "r11", "r12", "sp",
            "lr", "apsr",
        ];
        match byte {
            0..=255 => format!("buf+{byte}"),
            256..=319 => R[(byte - 256) / 4].to_string(),
            _ => format!("stack+{}", byte - 320),
        }
    };
    let word = |s: &str, byte: usize| -> String {
        let a = byte / 4 * 4 * 2;
        s.get(a..a + 8).unwrap_or("?").to_string()
    };
    let mut out = Vec::new();
    for k in 0..want.len() / 2 {
        if got.get(2 * k..2 * k + 2) != want.get(2 * k..2 * k + 2) {
            let f = field(k);
            if !out.iter().any(|(g, _): &(String, String)| *g == f) {
                out.push((f, format!("lean {} qemu {}", word(got, k), word(want, k))));
            }
        }
    }
    out.iter()
        .take(6)
        .map(|(f, d)| format!("{f}: {d}"))
        .collect::<Vec<_>>()
        .join("; ")
}

/// For a Lean fault `... at <hex>`, the instruction there as llvm-objdump shows it.
fn disasm_at(elf: &std::path::Path, got: &str) -> String {
    let Some(a) = got
        .split(" at ")
        .nth(1)
        .and_then(|t| t.split(|c: char| !c.is_ascii_hexdigit()).next())
        .and_then(|h| u32::from_str_radix(h, 16).ok())
    else {
        return String::new();
    };
    let Some(objdump) = tool("LLVM_OBJDUMP", &["llvm-objdump"]) else {
        return String::new();
    };
    let out = Command::new(objdump)
        .args(["-d", "--triple=thumbv7em", "--mcpu=cortex-m4"])
        .arg(elf)
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).to_string())
        .unwrap_or_default();
    out.lines()
        .find(|l| l.trim_start().starts_with(&format!("{a:x}:")))
        .map(|l| format!(" [{}]", l.trim()))
        .unwrap_or_default()
}
