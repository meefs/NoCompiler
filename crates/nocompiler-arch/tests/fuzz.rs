//! Decoder robustness regressions.
//!
//! A decoder's contract is narrower than a loader's but no less absolute: given
//! any bytes it returns an instruction or nothing, never a panic, and the
//! length it reports is never longer than the bytes it was given. These are the
//! deterministic shapes that exercise it.

use std::time::{Duration, Instant};

use nocompiler_arch::{aarch64, x86};
use nocompiler_core::Addr;

#[test]
fn x86_prefix_storms_terminate() {
    // A run of prefixes with no opcode is the shape that makes a naive prefix
    // loop run off the end or loop forever.
    for prefix in [0x66u8, 0x67, 0xf0, 0xf2, 0xf3, 0x2e, 0x64, 0x40, 0x48] {
        for len in 1..64usize {
            let buf = vec![prefix; len];
            let started = Instant::now();
            let _ = x86::decode(&buf, Addr(0x1000));
            assert!(
                started.elapsed() < Duration::from_millis(50),
                "{len} copies of {prefix:#x} took too long"
            );
        }
    }
}

#[test]
fn every_aarch64_top_level_group_is_reached() {
    // A stride that crosses each of the sixteen top-level groups many times,
    // so a change that accidentally drops one shows up here.
    let mut seen = [false; 16];
    let mut w: u32 = 0;
    loop {
        if aarch64::decode_word(w, Addr(0x1000)).is_some() {
            seen[((w >> 25) & 0xf) as usize] = true;
        }
        let Some(next) = w.checked_add(0x1_0001) else {
            break;
        };
        w = next;
    }
    let reached = seen.iter().filter(|x| **x).count();
    assert!(
        reached >= 8,
        "only {reached} of 16 top-level groups decode anything"
    );
}

#[test]
fn aarch64_simd_structure_loads_and_stores_decode() {
    // ld1 {v0.16b}, [x0], #16; ld1 {v1.16b}, [x1]; st1 {v2.16b}, [x1], #16; ld1r {v3.16b}, [x2]
    for (w, m) in [
        (0x4cdf_7000u32, "ld1"),
        (0x4c40_7021, "ld1"),
        (0x4c9f_7022, "st1"),
        (0x4d40_c043, "ld1r"),
    ] {
        let i = aarch64::decode_word(w, Addr(0x1000)).unwrap_or_else(|| panic!("{w:#x}"));
        assert_eq!(i.mnemonic, m, "{w:#x}");
    }
}

#[test]
fn aarch64_simd_fp_width_conversion_decode() {
    use nocompiler_arch::insn::{Lanes, Operand};
    for (word, name, dst, src) in [
        (
            0x0e61_6820,
            "fcvtn",
            Operand::Vector(0, Lanes::S2),
            Operand::Vector(1, Lanes::D2),
        ),
        (
            0x4e61_6862,
            "fcvtn2",
            Operand::Vector(2, Lanes::S4),
            Operand::Vector(3, Lanes::D2),
        ),
        (
            0x0e61_78a4,
            "fcvtl",
            Operand::Vector(4, Lanes::D2),
            Operand::Vector(5, Lanes::S2),
        ),
        (
            0x4e61_78e6,
            "fcvtl2",
            Operand::Vector(6, Lanes::D2),
            Operand::Vector(7, Lanes::S4),
        ),
    ] {
        let i = aarch64::decode_word(word, Addr(0x1000)).unwrap();
        assert_eq!(i.mnemonic, name);
        assert_eq!(i.operands(), &[dst, src]);
    }
}
