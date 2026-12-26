//! Target-specific compiler, linker, ABI, and checker settings for `nocompiler compile`.
pub use crate::abi::Target;
use nocompiler_typed::{language::Reg, target::Target as TypedTarget};

impl Target {
    pub fn typed_target(self) -> TypedTarget {
        match self {
            Self::Riscv64 => TypedTarget::Riscv64,
            Self::Aarch64 => TypedTarget::Aarch64,
            Self::Thumb => TypedTarget::Thumb,
        }
    }

    pub fn display_name(self) -> &'static str {
        match self {
            Self::Riscv64 => "RV64",
            Self::Aarch64 => "AArch64",
            Self::Thumb => "Thumb-2",
        }
    }

    /// Register name in `nocompiler-typed` annotations for this target.
    pub fn reg_name(self, reg: Reg) -> &'static str {
        self.typed_target().reg_name(reg)
    }

    /// `index`-th integer argument register (0-based).
    pub fn arg_reg(self, index: u8) -> Reg {
        Reg(self.first_arg_reg() + index)
    }

    /// `index`-th integer return register (0 = primary, 1 = second half of a pair).
    pub fn ret_reg(self, index: u8) -> Reg {
        self.arg_reg(index)
    }

    pub fn ret_reg_name(self, index: u8) -> &'static str {
        self.reg_name(self.ret_reg(index))
    }

    /// Clang `-target` triple for freestanding C/C++ builds.
    pub fn clang_target(self) -> &'static str {
        match self {
            Self::Riscv64 => "riscv64-unknown-none-elf",
            Self::Aarch64 => "aarch64-unknown-none-elf",
            Self::Thumb => "thumbv7em-none-eabi",
        }
    }

    /// Architecture-specific Clang flags (excluding common freestanding/IR flags).
    pub fn clang_arch_flags(self) -> &'static [&'static str] {
        match self {
            Self::Riscv64 => &[
                "-march=rv64ima",
                "-mabi=lp64",
                "-mno-relax",
                // PC-relative addressing of data, as for Rust's RV64 target: the checker resolves
                // `auipc %pcrel_hi` pairs against the linked image.
                "-mcmodel=medany",
            ],
            Self::Aarch64 => &[
                "-mgeneral-regs-only",
                "-fno-vectorize",
                "-fno-slp-vectorize",
                "-fno-unroll-loops",
                "-fno-builtin",
            ],
            Self::Thumb => &[
                "-mcpu=cortex-m4",
                "-mthumb",
                "-mfloat-abi=soft",
                "-fomit-frame-pointer",
                "-fno-vectorize",
                "-fno-slp-vectorize",
                "-fno-unroll-loops",
                "-fno-builtin",
            ],
        }
    }

    /// Extra target-specific `llc` flags (after `-O3 --asm-verbose=false`).
    pub fn llc_flags(self) -> &'static [&'static str] {
        match self {
            // Avoid 2-byte alignment padding NOPs in `.o` that `thumb::parse` ignores in `.s`,
            // suppress branch if-conversion (`IT` blocks with predicated mnemonics), and keep
            // explicit `cmp` before conditional branches (the Thumb checker tracks flags on `cmp`).
            Self::Thumb => &[
                "-align-loops=1",
                "-ifcvt-limit=0",
                "-disable-early-ifcvt",
                "-disable-peephole",
                // One symbol per global: a merged pool is addressed as `sym = .L_MergedGlobals+k`,
                // which the Thumb checker cannot tie to a lent object (`thumb_data`).
                "-arm-global-merge=false",
                // A call, not a branch, to another function (the checker has no tail calls),
                // and a trap after a call that never returns: the return address then lies
                // inside the caller (the Lean `Fn.callNext`) even when the call ends it.
                "-disable-tail-calls",
                "-trap-unreachable",
            ],
            Self::Riscv64 | Self::Aarch64 => &[],
        }
    }

    /// Target-specific `rust-lld` flags (after `-flavor gnu`).
    pub fn lld_flags(self) -> &'static [&'static str] {
        match self {
            Self::Riscv64 => &["--no-relax", "-e", "0"],
            Self::Aarch64 | Self::Thumb => &["-e", "0"],
        }
    }

    /// Default Rust target triple for Cargo builds.
    pub fn rust_target(self) -> &'static str {
        self.rust_target_candidates()[0]
    }

    /// Rust target triples accepted for this ISA, in preference order.
    pub fn rust_target_candidates(self) -> &'static [&'static str] {
        match self {
            Self::Riscv64 => &["riscv64imac-unknown-none-elf"],
            Self::Aarch64 => &["aarch64-unknown-none-softfloat", "aarch64-unknown-none"],
            Self::Thumb => &["thumbv7em-none-eabihf", "thumbv7em-none-eabi"],
        }
    }

    /// Extra `rustc` flags for building the checked crate and its dependencies.
    pub fn rust_flags(self, debug: bool) -> Vec<&'static str> {
        let mut flags = Vec::new();
        match self {
            Self::Riscv64 => flags.extend(["-C", "target-feature=-c,-zca"]),
            Self::Aarch64 => flags.extend([
                "-C",
                "target-feature=-neon",
                "-C",
                "llvm-args=-unroll-runtime=false",
            ]),
            Self::Thumb => flags.extend([
                "-C",
                "force-frame-pointers=no",
                "-C",
                "llvm-args=-align-loops=1",
                "-C",
                "llvm-args=-ifcvt-limit=0",
                "-C",
                "llvm-args=-disable-early-ifcvt",
                "-C",
                "llvm-args=-disable-peephole",
            ]),
        }
        flags.extend([
            "-C",
            "codegen-units=1",
            "-C",
            "panic=abort",
            "-C",
            "lto=off",
            "-C",
            "link-dead-code=yes",
        ]);
        if self == Self::Riscv64 {
            flags.extend(["-C", "link-arg=--no-relax"]);
        }
        if debug {
            flags.extend(["-C", "debuginfo=2", "-C", "strip=none"]);
        }
        flags
    }

    /// Optional `#! target ...` directive emitted at the top of generated typed assembly.
    /// Empty for RV64 so existing RV64 outputs remain byte-identical.
    pub fn header_directive(self) -> &'static str {
        match self {
            Self::Riscv64 => "",
            Self::Aarch64 => "#! target aarch64\n",
            Self::Thumb => "#! target thumb\n",
        }
    }

    /// Whether the target's typed checker accepts `frame N slots ... addr ...` clauses.
    pub fn emits_frame_clause(self) -> bool {
        matches!(self, Self::Riscv64)
    }

    /// Whether `nocompiler safe prove` accepts `--certs` for this target.
    pub fn prove_uses_certs(self) -> bool {
        matches!(self, Self::Riscv64 | Self::Aarch64)
    }

    /// Whether `nocompiler safe check --ledger` requires `--image` for this target.
    pub fn requires_image_for_ledger(self) -> bool {
        matches!(self, Self::Thumb)
    }

    /// Whether the target's checker and Lean proof support borrow entry field clauses (`{...}`).
    pub fn supports_borrow_entry_fields(self) -> bool {
        matches!(self, Self::Riscv64 | Self::Aarch64)
    }

    /// Whether the target's checker and Lean proof support borrow exit field clauses (`-> {...}`).
    pub fn supports_borrow_exit_fields(self) -> bool {
        matches!(self, Self::Riscv64)
    }

    /// Minimum instruction address step for DWARF line/inline symbolization.
    pub fn trace_step(self) -> usize {
        match self {
            Self::Riscv64 | Self::Aarch64 => 4,
            Self::Thumb => 2,
        }
    }

    /// Whether a `.type sym, <kind>` directive marks a function on this target.
    pub fn is_function_symbol_kind(self, kind: &str) -> bool {
        match self {
            Self::Riscv64 | Self::Aarch64 => kind == "@function",
            Self::Thumb => matches!(kind, "%function" | "@function"),
        }
    }

    /// Unsigned word contract type (`u64` on 64-bit, `int` on 32-bit where range is added via `where`).
    pub fn unsigned_word_type(self) -> &'static str {
        match self {
            Self::Riscv64 | Self::Aarch64 => "u64",
            Self::Thumb => "int",
        }
    }

    /// Optional unsigned word range predicate needed when `unsigned_word_type()` is `int`.
    pub fn unsigned_word_bound(self, var: &str) -> Option<String> {
        match self {
            Self::Riscv64 | Self::Aarch64 => None,
            Self::Thumb => Some(format!("0 <= {var} < {}", self.addr_limit_expr())),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn target_properties_match_isa_abis() {
        assert_eq!(Target::Riscv64.word_bits(), 64);
        assert_eq!(Target::Riscv64.first_arg_reg(), 10);
        assert_eq!(Target::Riscv64.max_arg_regs(), 8);
        assert_eq!(Target::Riscv64.ret_reg_name(0), "a0");
        assert_eq!(Target::Riscv64.ret_reg_name(1), "a1");
        assert!(Target::Riscv64.emits_frame_clause());
        assert!(Target::Riscv64.prove_uses_certs());

        assert_eq!(Target::Aarch64.word_bits(), 64);
        assert_eq!(Target::Aarch64.first_arg_reg(), 0);
        assert_eq!(Target::Aarch64.max_arg_regs(), 8);
        assert_eq!(Target::Aarch64.ret_reg_name(0), "x0");
        assert_eq!(Target::Aarch64.ret_reg_name(1), "x1");
        assert!(!Target::Aarch64.emits_frame_clause());
        assert!(Target::Aarch64.prove_uses_certs());

        assert_eq!(Target::Thumb.word_bits(), 32);
        assert_eq!(Target::Thumb.first_arg_reg(), 0);
        assert_eq!(Target::Thumb.max_arg_regs(), 4);
        assert_eq!(Target::Thumb.ret_reg_name(0), "r0");
        assert_eq!(Target::Thumb.ret_reg_name(1), "r1");
        assert!(!Target::Thumb.emits_frame_clause());
        assert!(!Target::Thumb.prove_uses_certs());
        assert!(Target::Thumb.requires_image_for_ledger());
        assert!(Target::Thumb.is_function_symbol_kind("%function"));
    }
}
