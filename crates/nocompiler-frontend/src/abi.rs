//! Register-level entry layouts shared by the compiler adapters and the target lowerings.
//!
//! The rustc adapter is built separately and has no dependencies, so this module
//! uses only `std`. Compiler adapters construct these values and the frontend
//! reads them back with [`Layout::decode`]; no other module parses the encoding.
use std::fmt;

/// First LP64 integer argument register (`a0`).
pub const FIRST_ARGUMENT_REGISTER: u8 = 10;

/// Target architecture supported by `nocompiler compile`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Target {
    #[default]
    Riscv64,
    Aarch64,
    Thumb,
}

impl Target {
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "riscv64" => Some(Self::Riscv64),
            "aarch64" => Some(Self::Aarch64),
            "thumb" => Some(Self::Thumb),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Riscv64 => "riscv64",
            Self::Aarch64 => "aarch64",
            Self::Thumb => "thumb",
        }
    }

    /// Width of a general-purpose machine word, in bits.
    pub fn word_bits(self) -> u8 {
        match self {
            Self::Riscv64 | Self::Aarch64 => 64,
            Self::Thumb => 32,
        }
    }

    /// Width of a general-purpose machine word, in bytes.
    pub fn word_bytes(self) -> u64 {
        u64::from(self.word_bits() / 8)
    }

    /// Number of the first integer argument register in `nocompiler-typed`'s numbering.
    pub fn first_arg_reg(self) -> u8 {
        match self {
            Self::Riscv64 => FIRST_ARGUMENT_REGISTER,
            Self::Aarch64 | Self::Thumb => 0,
        }
    }

    /// Number of integer argument registers before arguments spill to the stack.
    pub fn max_arg_regs(self) -> u8 {
        match self {
            Self::Riscv64 | Self::Aarch64 => 8,
            Self::Thumb => 4,
        }
    }

    /// Required stack pointer alignment at function boundaries, in bytes.
    pub fn stack_align(self) -> i128 {
        match self {
            Self::Riscv64 | Self::Aarch64 => 16,
            Self::Thumb => 8,
        }
    }

    /// Exclusive upper bound of the target address space in contract formulas.
    pub fn addr_limit_expr(self) -> &'static str {
        match self {
            Self::Riscv64 | Self::Aarch64 => "2^64",
            Self::Thumb => "4294967296",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Permission {
    ReadOnly,
    ReadWrite,
}

impl Permission {
    pub fn keyword(self) -> &'static str {
        match self {
            Self::ReadOnly => "ro",
            Self::ReadWrite => "rw",
        }
    }
    fn parse(text: &str) -> Option<Self> {
        match text {
            "ro" => Some(Self::ReadOnly),
            "rw" => Some(Self::ReadWrite),
            _ => None,
        }
    }
}

/// An integer value passed in one register.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Int {
    pub bits: u8,
    pub signed: bool,
}

impl Int {
    pub const I32: Self = Self {
        bits: 32,
        signed: true,
    };
    pub const U32: Self = Self {
        bits: 32,
        signed: false,
    };
    pub const I64: Self = Self {
        bits: 64,
        signed: true,
    };
    pub const U64: Self = Self {
        bits: 64,
        signed: false,
    };
    pub fn signed_word(target: Target) -> Self {
        match target.word_bits() {
            32 => Self::I32,
            _ => Self::I64,
        }
    }
    pub fn unsigned_word(target: Target) -> Self {
        match target.word_bits() {
            32 => Self::U32,
            _ => Self::U64,
        }
    }
    /// LP64 widens a narrower scalar by its own signedness to 32 bits and then
    /// sign-extends to 64 bits. This is the register's contract type, `int`,
    /// `u64` or `i64`, and the bounds `[lower, upper)` the register value meets.
    pub fn register(self) -> (&'static str, Option<(i128, i128)>) {
        self.register_for(Target::Riscv64)
    }
    /// Target-specific register contract type and entry value bounds `[lower, upper)`.
    pub fn register_for(self, target: Target) -> (&'static str, Option<(i128, i128)>) {
        match target {
            Target::Riscv64 => match (self.bits, self.signed) {
                (64, true) => ("int", None),
                (64, false) => ("u64", None),
                (32, false) | (_, true) => {
                    let half = 1i128 << 31.min(self.bits - 1);
                    ("i64", Some((-half, half)))
                }
                (bits, false) => ("u64", Some((0, 1i128 << bits))),
            },
            Target::Aarch64 => match (self.bits, self.signed) {
                (64, true) => ("int", None),
                (64, false) => ("u64", None),
                (bits, true) => {
                    let half = 1i128 << 31.min(bits - 1);
                    ("i64", Some((-half, half)))
                }
                (bits, false) => ("u64", Some((0, 1i128 << bits))),
            },
            Target::Thumb => match (self.bits, self.signed) {
                (32, true) | (64, _) => ("int", None),
                (32, false) => ("int", Some((0, 1i128 << 32))),
                (bits, true) => {
                    let half = 1i128 << (bits - 1);
                    ("int", Some((-half, half)))
                }
                (bits, false) => ("int", Some((0, 1i128 << bits))),
            },
        }
    }
    /// Wider than the target's word: on Thumb a 64-bit integer in an AAPCS register pair
    /// (`r0:r1` or `r2:r3`).
    pub fn is_pair_for(self, target: Target) -> bool {
        self.bits > target.word_bits()
    }
    /// The register holds the source value itself. On RV64, a `u32` is held sign-extended.
    pub fn is_register_value(self) -> bool {
        self.is_register_value_for(Target::Riscv64)
    }
    pub fn is_register_value_for(self, target: Target) -> bool {
        match target {
            Target::Riscv64 => !(self.bits == 32 && !self.signed),
            Target::Aarch64 => true,
            Target::Thumb => self.bits <= 32,
        }
    }
    /// The register value is a nonnegative integer.
    pub fn is_nonnegative(self) -> bool {
        self.is_nonnegative_for(Target::Riscv64)
    }
    pub fn is_nonnegative_for(self, target: Target) -> bool {
        !self.signed && self.is_register_value_for(target)
    }
    fn parse(text: &str) -> Option<Self> {
        let signed = match text.as_bytes().first()? {
            b'i' => true,
            b'u' => false,
            _ => return None,
        };
        let bits = text.get(1..)?.parse().ok()?;
        matches!(bits, 1 | 8 | 16 | 32 | 64).then_some(Self { bits, signed })
    }
}

impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}{}", if self.signed { 'i' } else { 'u' }, self.bits)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FieldKind {
    /// An 8-byte-aligned unsigned machine word.
    Word,
    /// A fixed-capacity array with this many elements.
    Array(u64),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub path: String,
    pub offset: u64,
    pub kind: FieldKind,
}

/// The concrete layout of a struct referent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Aggregate {
    pub type_path: String,
    pub fields: Vec<Field>,
}

impl Aggregate {
    pub fn field(&self, path: &str) -> Option<&Field> {
        self.fields.iter().find(|field| field.path == path)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Arg {
    Int(Int),
    /// A raw pointer: an address with no borrowed region.
    Ptr,
    /// A reference to `size` bytes; `aggregate` describes a struct referent.
    Ref {
        size: u64,
        align: u64,
        permission: Permission,
        aggregate: Option<Aggregate>,
    },
    /// A slice reference passed as an address and an element count.
    Slice {
        element: u64,
        align: u64,
        permission: Permission,
    },
    /// An owned global-allocator box with a sized referent.
    Box {
        size: u64,
        align: u64,
    },
    /// A small struct passed by value in `n` consecutive word registers (AAPCS32 coerces it
    /// to `[n x i32]`); each word is an integer.
    Words(u8),
}

impl Arg {
    /// Consecutive integer argument registers used by this argument (RV64).
    pub fn registers(&self) -> u8 {
        self.registers_for(Target::Riscv64)
    }
    /// Consecutive integer argument registers used by this argument on `target`.
    pub fn registers_for(&self, target: Target) -> u8 {
        match self {
            Self::Slice { .. } => 2,
            Self::Words(n) => *n,
            Self::Int(int) if int.is_pair_for(target) => 2,
            _ => 1,
        }
    }
    /// An integer passed in a register pair, which AAPCS starts at an even register.
    pub fn is_pair_for(&self, target: Target) -> bool {
        self.int().is_some_and(|int| int.is_pair_for(target))
    }
    pub fn int(&self) -> Option<Int> {
        match *self {
            Self::Int(int) => Some(int),
            _ => None,
        }
    }
    /// An integer whose register value is the source value and nonnegative.
    pub fn is_nonnegative_int(&self) -> bool {
        self.is_nonnegative_int_for(Target::Riscv64)
    }
    pub fn is_nonnegative_int_for(&self, target: Target) -> bool {
        self.int().is_some_and(|i| i.is_nonnegative_for(target))
    }
    /// An integer whose register value is the source value.
    pub fn is_exact_int(&self) -> bool {
        self.is_exact_int_for(Target::Riscv64)
    }
    pub fn is_exact_int_for(&self, target: Target) -> bool {
        self.int().is_some_and(|i| i.is_register_value_for(target))
    }
    /// A borrowed region whose base a returned view can be relative to.
    pub fn is_borrowed_region(&self) -> bool {
        matches!(self, Self::Ref { .. } | Self::Slice { .. })
    }
    /// A mutable reference whose word fields the contract can describe.
    pub fn is_tracked_borrow(&self) -> bool {
        matches!(
            self,
            Self::Ref {
                permission: Permission::ReadWrite,
                ..
            }
        )
    }
    pub fn kind_for(&self, target: Target) -> &'static str {
        match self {
            Self::Int(int) if *int == Int::unsigned_word(target) => "uword",
            Self::Int(_) => "word",
            Self::Ptr => "ptr",
            Self::Ref {
                aggregate: Some(_), ..
            } => "struct",
            Self::Ref { .. } => "ref",
            Self::Slice { .. } => "slice",
            Self::Box { .. } => "box",
            Self::Words(_) => "words",
        }
    }
    pub fn kind(&self) -> &'static str {
        self.kind_for(Target::Riscv64)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ret {
    Void,
    Int(Int),
    /// Two register-sized scalars in `a0` and `a1`.
    Pair,
    Box {
        size: u64,
        align: u64,
    },
}

impl Ret {
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Void => "void",
            Self::Int(_) => "word",
            Self::Pair => "pair",
            Self::Box { .. } => "box",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    pub output: Ret,
    pub args: Vec<Arg>,
    pub is_unsafe: bool,
}

impl Layout {
    /// Each argument with the number of its first integer register (RV64).
    pub fn registers(&self) -> impl Iterator<Item = (usize, &Arg, u8)> {
        self.registers_for(Target::Riscv64)
    }
    /// Each argument with the number of its first integer register for `target` (a register
    /// pair starts at an even register, AAPCS).
    pub fn registers_for(&self, target: Target) -> impl Iterator<Item = (usize, &Arg, u8)> {
        self.args
            .iter()
            .enumerate()
            .scan(target.first_arg_reg(), move |next, (index, arg)| {
                if arg.is_pair_for(target) {
                    *next += *next % 2;
                }
                let reg = *next;
                *next += arg.registers_for(target);
                Some((index, arg, reg))
            })
    }
    pub fn owns_heap(&self) -> bool {
        matches!(self.output, Ret::Box { .. })
            || self.args.iter().any(|arg| matches!(arg, Arg::Box { .. }))
    }
    pub fn has_raw_pointer(&self) -> bool {
        self.args.contains(&Arg::Ptr)
    }
}

/// Why a requested function has no supported entry layout.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Unsupported {
    /// No compiled function has the requested path or symbol.
    NotFound,
    /// The requested path names more than one compiled instance.
    Ambiguous,
    /// The linker symbol cannot appear in the checked assembly.
    Symbol,
    CallingConvention,
    Argument,
    Result,
    /// More arguments than the integer argument registers hold.
    StackArguments,
    /// The optimized assembly gives the function internal linkage.
    InternalLinkage,
    /// The compiled function uses an instruction outside the target checker's grammar.
    Instruction,
}

impl Unsupported {
    const ALL: [Self; 9] = [
        Self::NotFound,
        Self::Ambiguous,
        Self::Symbol,
        Self::CallingConvention,
        Self::Argument,
        Self::Result,
        Self::StackArguments,
        Self::InternalLinkage,
        Self::Instruction,
    ];
    pub fn code(self) -> &'static str {
        match self {
            Self::NotFound => "not_found",
            Self::Ambiguous => "ambiguous",
            Self::Symbol => "symbol",
            Self::CallingConvention => "calling_convention",
            Self::Argument => "argument",
            Self::Result => "result",
            Self::StackArguments => "stack_arguments",
            Self::InternalLinkage => "internal_linkage",
            Self::Instruction => "unsupported_instruction",
        }
    }
    pub fn parse(code: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|kind| kind.code() == code)
    }
}

/// Characters a type or field path may contain in the encoding.
fn plain(text: &str) -> bool {
    !text.is_empty()
        && text
            .bytes()
            .all(|ch| ch.is_ascii_alphanumeric() || matches!(ch, b'_' | b'.' | b':'))
}

impl Arg {
    fn encode(&self) -> Result<String, String> {
        Ok(match self {
            Self::Int(int) => int.to_string(),
            Self::Ptr => "ptr".into(),
            Self::Slice {
                element,
                align,
                permission,
            } => format!("slice:{element}:{align}:{}", permission.keyword()),
            Self::Box { size, align } => format!("box:{size}:{align}"),
            Self::Words(n) => format!("words:{n}"),
            Self::Ref {
                size,
                align,
                permission,
                aggregate: None,
            } => format!("ref:{size}:{align}:{}", permission.keyword()),
            Self::Ref {
                size,
                align,
                permission,
                aggregate: Some(aggregate),
            } => {
                if !plain(&aggregate.type_path) {
                    return Err(format!("unsupported type path {}", aggregate.type_path));
                }
                let mut text = format!(
                    "struct:{size}:{align}:{}:{}",
                    permission.keyword(),
                    aggregate.type_path
                );
                for field in &aggregate.fields {
                    if !plain(&field.path) || field.path.contains(':') {
                        return Err(format!("unsupported field path {}", field.path));
                    }
                    let kind = match field.kind {
                        FieldKind::Word => "word".to_owned(),
                        FieldKind::Array(count) => count.to_string(),
                    };
                    text.push_str(&format!(";{}@{}@{kind}", field.path, field.offset));
                }
                text
            }
        })
    }

    fn decode(text: &str) -> Option<Self> {
        if let Some(int) = Int::parse(text) {
            return Some(Self::Int(int));
        }
        if text == "ptr" {
            return Some(Self::Ptr);
        }
        if let Some(n) = text.strip_prefix("words:") {
            return n
                .parse()
                .ok()
                .filter(|n| (1..=4).contains(n))
                .map(Self::Words);
        }
        let (kind, rest) = text.split_once(':')?;
        let mut parts = rest.splitn(4, ':');
        let mut number = || parts.next()?.parse::<u64>().ok();
        let (size, align) = (number()?, number()?);
        if kind == "box" {
            return parts.next().is_none().then_some(Self::Box { size, align });
        }
        let permission = Permission::parse(parts.next()?)?;
        let descriptor = parts.next();
        match (kind, descriptor) {
            ("slice", None) => Some(Self::Slice {
                element: size,
                align,
                permission,
            }),
            ("ref", None) => Some(Self::Ref {
                size,
                align,
                permission,
                aggregate: None,
            }),
            ("struct", Some(descriptor)) => {
                let mut items = descriptor.split(';');
                let type_path = items.next()?.to_owned();
                let fields = items
                    .map(|item| {
                        let mut item = item.split('@');
                        let path = item.next()?.to_owned();
                        let offset = item.next()?.parse().ok()?;
                        let kind = match item.next()? {
                            "word" => FieldKind::Word,
                            count => FieldKind::Array(count.parse().ok()?),
                        };
                        item.next()
                            .is_none()
                            .then_some(Field { path, offset, kind })
                    })
                    .collect::<Option<_>>()?;
                Some(Self::Ref {
                    size,
                    align,
                    permission,
                    aggregate: Some(Aggregate { type_path, fields }),
                })
            }
            _ => None,
        }
    }
}

impl Ret {
    fn encode(&self) -> String {
        match self {
            Self::Void => "void".into(),
            Self::Int(int) => int.to_string(),
            Self::Pair => "pair".into(),
            Self::Box { size, align } => format!("box:{size}:{align}"),
        }
    }
    fn decode(text: &str) -> Option<Self> {
        match text {
            "void" => Some(Self::Void),
            "pair" => Some(Self::Pair),
            _ => {
                if let Some(int) = Int::parse(text) {
                    return Some(Self::Int(int));
                }
                match Arg::decode(text)? {
                    Arg::Box { size, align } => Some(Self::Box { size, align }),
                    _ => None,
                }
            }
        }
    }
}

impl Layout {
    /// Three tab-separated columns: result, comma-separated arguments, safety.
    pub fn encode(&self) -> Result<String, String> {
        let args = self
            .args
            .iter()
            .map(Arg::encode)
            .collect::<Result<Vec<_>, _>>()?;
        let safety = if self.is_unsafe { "unsafe" } else { "safe" };
        Ok(format!(
            "{}\t{}\t{safety}",
            self.output.encode(),
            args.join(",")
        ))
    }

    pub fn decode(columns: &[&str]) -> Option<Self> {
        let [output, args, safety] = columns else {
            return None;
        };
        let is_unsafe = match *safety {
            "safe" => false,
            "unsafe" => true,
            _ => return None,
        };
        let args = if args.is_empty() {
            vec![]
        } else {
            args.split(',').map(Arg::decode).collect::<Option<_>>()?
        };
        Some(Self {
            output: Ret::decode(output)?,
            args,
            is_unsafe,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn round_trip(layout: &Layout) {
        let text = layout.encode().unwrap();
        let columns: Vec<_> = text.split('\t').collect();
        assert_eq!(Layout::decode(&columns).as_ref(), Some(layout), "{text}");
    }

    #[test]
    fn layouts_round_trip() {
        round_trip(&Layout {
            output: Ret::Void,
            args: vec![],
            is_unsafe: false,
        });
        round_trip(&Layout {
            output: Ret::Box { size: 16, align: 8 },
            args: vec![
                Arg::Int(Int::I64),
                Arg::Int(Int::U64),
                Arg::Int(Int {
                    bits: 8,
                    signed: false,
                }),
                Arg::Ptr,
                Arg::Slice {
                    element: 8,
                    align: 8,
                    permission: Permission::ReadOnly,
                },
                Arg::Box { size: 24, align: 8 },
                Arg::Ref {
                    size: 72,
                    align: 8,
                    permission: Permission::ReadWrite,
                    aggregate: Some(Aggregate {
                        type_path: "heapless::vec::VecInner".into(),
                        fields: vec![
                            Field {
                                path: "len".into(),
                                offset: 0,
                                kind: FieldKind::Word,
                            },
                            Field {
                                path: "buffer.buffer".into(),
                                offset: 8,
                                kind: FieldKind::Array(8),
                            },
                        ],
                    }),
                },
            ],
            is_unsafe: true,
        });
    }

    #[test]
    fn narrow_integers_follow_lp64_extension() {
        let int = |bits, signed| Int { bits, signed };
        assert_eq!(int(1, false).register(), ("u64", Some((0, 2))));
        assert_eq!(int(8, false).register(), ("u64", Some((0, 256))));
        assert_eq!(int(8, true).register(), ("i64", Some((-128, 128))));
        assert_eq!(int(16, true).register(), ("i64", Some((-32768, 32768))));
        // Both 32-bit types are sign-extended to 64 bits.
        assert_eq!(int(32, false).register(), int(32, true).register());
        assert!(!int(32, false).is_register_value() && int(32, true).is_register_value());
        assert_eq!(Int::U64.register(), ("u64", None));
        assert_eq!(Int::I64.register(), ("int", None));
        assert!(int(8, false).is_nonnegative() && !int(8, true).is_nonnegative());
    }

    #[test]
    fn registers_account_for_slice_pairs() {
        let layout = Layout {
            output: Ret::Pair,
            args: vec![
                Arg::Slice {
                    element: 1,
                    align: 1,
                    permission: Permission::ReadOnly,
                },
                Arg::Int(Int::U64),
            ],
            is_unsafe: false,
        };
        let regs: Vec<_> = layout.registers().map(|(i, _, r)| (i, r)).collect();
        assert_eq!(regs, [(0, 10), (1, 12)]);
    }

    #[test]
    fn malformed_layouts_are_rejected() {
        for columns in [
            ["word", "", "safe"],
            ["void", "slice:8:8", "safe"],
            ["void", "ref:8:8:rx", "safe"],
            ["void", "i64", "maybe"],
            ["void", "struct:8:8:rw:T;f@0@word@x", "safe"],
        ] {
            assert_eq!(Layout::decode(&columns), None, "{columns:?}");
        }
        let bad = Layout {
            output: Ret::Void,
            args: vec![Arg::Ref {
                size: 8,
                align: 8,
                permission: Permission::ReadOnly,
                aggregate: Some(Aggregate {
                    type_path: "a,b".into(),
                    fields: vec![],
                }),
            }],
            is_unsafe: false,
        };
        assert!(bad.encode().is_err());
    }
}
