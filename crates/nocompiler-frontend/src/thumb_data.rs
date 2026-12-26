//! Thumb-2 static data: the `movw`/`movt` halves of a data symbol's address, resolved against
//! the linked image, and the data each function reaches.
//!
//! The Thumb checker has no symbolic data addresses (RV64's and AArch64's `@sym`). It does type
//! constants, and in the linked image a `movw rd, :lower16:sym` / `movt rd, :upper16:sym` pair is
//! exactly the two halves of `sym`'s address. So the assembly the checker reads names those
//! halves as the immediates the image holds, and each function's contract lends it the data it
//! (or a callee) addresses, as `ADDR ↦ bytes[SIZE] rw|ro`, read-only for read-only sections.
//! Everything here is a candidate: the checker compares the text with the image and checks each
//! access against the lent ranges.
use std::collections::{BTreeMap, BTreeSet};

/// A data object of the linked image: address, size, writable. With `code`, a 4-byte word that
/// holds that Thumb function pointer in the image (`ADDR |-> bytes[4] ro {0: i32(code)}`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Global {
    pub address: u64,
    pub size: u64,
    pub writable: bool,
    pub code: Option<u32>,
}

/// The initialized contents and the function entries of a linked Thumb image.
pub struct Image {
    /// Allocated sections with contents (`SHT_PROGBITS`): address, bytes.
    sections: Vec<(u64, Vec<u8>)>,
    /// Function entries (`STT_FUNC`, Thumb bit clear), each with its unique name.
    pub functions: BTreeMap<u64, String>,
}

impl Image {
    /// Read a little-endian ELF32 image; function names from `llvm-nm --format=posix` output
    /// (`t`/`T` symbols; a name defined twice is dropped).
    pub fn read(elf: &[u8], nm_output: &str) -> Option<Image> {
        let half = |at: usize| Some(u16::from_le_bytes(elf.get(at..at + 2)?.try_into().ok()?));
        let word = |at: usize| Some(u32::from_le_bytes(elf.get(at..at + 4)?.try_into().ok()?));
        if elf.get(..6)? != b"\x7fELF\x01\x01" {
            return None;
        }
        let (shoff, shentsize, shnum) = (word(0x20)? as usize, half(0x2e)? as usize, half(0x30)?);
        let mut sections = Vec::new();
        for i in 0..usize::from(shnum) {
            let at = shoff + i * shentsize;
            let (kind, flags, address) = (word(at + 4)?, word(at + 8)?, word(at + 12)?);
            let (offset, size) = (word(at + 16)? as usize, word(at + 20)? as usize);
            if kind == 1 && flags & 2 != 0 {
                sections.push((u64::from(address), elf.get(offset..offset + size)?.to_vec()));
            }
        }
        let mut seen: BTreeMap<&str, usize> = BTreeMap::new();
        for line in nm_output.lines() {
            if let Some(name) = line.split_whitespace().next() {
                *seen.entry(name).or_default() += 1;
            }
        }
        let functions = nm_output
            .lines()
            .filter_map(|line| {
                let mut fields = line.split_whitespace();
                let name = fields.next()?;
                matches!(fields.next()?, "t" | "T").then_some(())?;
                let address = u64::from_str_radix(fields.next()?, 16).ok()?;
                (seen[name] == 1).then(|| (address & !1, name.to_owned()))
            })
            .collect();
        Some(Image {
            sections,
            functions,
        })
    }

    /// The initial word at an aligned address, when a section with contents holds it.
    fn word(&self, address: u64) -> Option<u32> {
        self.sections.iter().find_map(|(start, bytes)| {
            let at = usize::try_from(address.checked_sub(*start)?).ok()?;
            Some(u32::from_le_bytes(bytes.get(at..at + 4)?.try_into().ok()?))
        })
    }

    /// The function a word value points to (odd: the Thumb bit), by name.
    pub fn pointee(&self, value: u32) -> Option<&str> {
        (value & 1 == 1)
            .then(|| self.functions.get(&u64::from(value & !1)))
            .flatten()
            .map(String::as_str)
    }

    /// `global` with each aligned word that holds a function pointer in the image split out as
    /// a read-only word with that value; the rest keeps its mode. A loaded pointer is then
    /// known, so a `blx` through it resolves to one callee. The value is a fact of the contract
    /// (a precondition its callers establish), not an assumption of this tool.
    pub fn split(&self, global: Global) -> Vec<Global> {
        if global.code.is_some() {
            return vec![global];
        }
        let end = global.address + global.size;
        let mut out = Vec::new();
        let mut start = global.address;
        let mut at = global.address.next_multiple_of(4);
        while at + 4 <= end {
            if let Some(value) = self.word(at).filter(|&value| self.pointee(value).is_some()) {
                if start < at {
                    out.push(Global {
                        address: start,
                        size: at - start,
                        ..global
                    });
                }
                out.push(Global {
                    address: at,
                    size: 4,
                    writable: false,
                    code: Some(value),
                });
                start = at + 4;
            }
            at += 4;
        }
        if start < end || out.is_empty() {
            out.push(Global {
                address: start,
                size: end - start,
                ..global
            });
        }
        out
    }

    /// `split` over each function's data.
    pub fn split_all(
        &self,
        data: BTreeMap<String, BTreeSet<Global>>,
    ) -> BTreeMap<String, BTreeSet<Global>> {
        data.into_iter()
            .map(|(name, globals)| {
                let split = globals.into_iter().flat_map(|g| self.split(g)).collect();
                (name, split)
            })
            .collect()
    }
}

/// LLVM IR with `private` global variables made `internal`. A private global is emitted under an
/// assembler-temporary `.L` label that the object and the image have no symbol for; an internal
/// one has a local symbol with its size, in the same section, with the same contents and the
/// same code addressing it. Functions and aliases are left as they are.
pub fn private_data_internal(ir: &str) -> String {
    let mut out = String::with_capacity(ir.len());
    for line in ir.split_inclusive('\n') {
        let rewritten = line
            .strip_prefix('@')
            .and_then(|rest| rest.split_once(" = private "))
            .filter(|(_, tail)| {
                let head = tail.split(['[', '{', '<', '"']).next().unwrap_or_default();
                let words: Vec<_> = head.split_whitespace().collect();
                !words.contains(&"alias")
                    && !words.contains(&"ifunc")
                    && (words.contains(&"constant") || words.contains(&"global"))
            })
            .map(|(name, tail)| format!("@{name} = internal {tail}"));
        out.push_str(rewritten.as_deref().unwrap_or(line));
    }
    out
}

/// Data symbols of the image from `llvm-nm --defined-only --print-size --format=posix` output.
/// A name defined more than once (local symbols of different objects) is left out: the
/// assembly could mean either object.
pub fn data_symbols(nm_output: &str) -> BTreeMap<String, Global> {
    let mut seen: BTreeMap<&str, usize> = BTreeMap::new();
    for line in nm_output.lines() {
        if let Some(name) = line.split_whitespace().next() {
            *seen.entry(name).or_default() += 1;
        }
    }
    nm_output
        .lines()
        .filter(|line| line.split_whitespace().next().is_some_and(|n| seen[n] == 1))
        .filter_map(|line| {
            let mut fields = line.split_whitespace();
            let name = fields.next()?;
            let kind = fields.next()?;
            let address = u64::from_str_radix(fields.next()?, 16).ok()?;
            let size = u64::from_str_radix(fields.next()?, 16).ok()?;
            let writable = match kind {
                "D" | "d" | "B" | "b" => true,
                "R" | "r" => false,
                _ => return None,
            };
            Some((
                name.to_owned(),
                Global {
                    address,
                    size,
                    writable,
                    code: None,
                },
            ))
        })
        .collect()
}

/// Device blocks from `NAME BASE SIZE rw|ro` lines (`#` starts a comment).
pub fn device_regions(text: &str) -> Result<Vec<Global>, String> {
    let number = |field: &str| {
        let field = field.replace('_', "");
        match field.strip_prefix("0x") {
            Some(hex) => u64::from_str_radix(hex, 16),
            None => field.parse(),
        }
        .map_err(|e| format!("device region '{field}': {e}"))
    };
    text.lines()
        .map(|line| line.split('#').next().unwrap_or_default().trim())
        .filter(|line| !line.is_empty())
        .map(|line| {
            let fields: Vec<_> = line.split_whitespace().collect();
            let [_, base, size, mode] = fields.as_slice() else {
                return Err(format!("expected NAME BASE SIZE rw|ro, found '{line}'"));
            };
            let writable = match *mode {
                "rw" => true,
                "ro" => false,
                _ => return Err(format!("expected rw or ro, found '{mode}'")),
            };
            let address = number(base)?;
            let size = number(size)?;
            if size == 0 || address.checked_add(size).is_none_or(|end| end > 1 << 32) {
                return Err(format!(
                    "expected a nonempty 32-bit device range, found '{line}'"
                ));
            }
            Ok(Global {
                address,
                size,
                writable,
                code: None,
            })
        })
        .collect()
}

/// `(operand prefix, symbol, offset)` of `:lower16:sym[+off]` or `:upper16:sym[+off]`.
fn symbol_half(operand: &str) -> Option<(bool, &str, u64)> {
    let operand = operand.trim();
    let (upper, rest) = if let Some(rest) = operand.strip_prefix(":lower16:") {
        (false, rest)
    } else {
        (true, operand.strip_prefix(":upper16:")?)
    };
    let (sym, offset) = match rest.split_once('+') {
        Some((sym, off)) => (sym.trim(), off.trim().parse().ok()?),
        None => (rest.trim(), 0),
    };
    Some((upper, sym, offset))
}

/// The assembly with each data symbol's `movw`/`movt` half replaced by its linked value, and the
/// data each function names directly. A half of a function symbol (`code`: entry addresses,
/// Thumb bit clear) becomes the half of its address with the Thumb bit set, as the linker writes
/// it; the image's instruction bytes are what the Lean check reads. Halves of other symbols
/// (private `.L` labels the image has no symbol for) are left as they are.
///
/// A `movw rd, #lo` followed by `movt rd, #hi` forms the constant `hi:lo`; when it lies in one of
/// `devices`, the function uses that device block.
pub fn resolve(
    assembly: &str,
    globals: &BTreeMap<String, Global>,
    code: &BTreeMap<String, u64>,
    devices: &[Global],
) -> (String, BTreeMap<String, BTreeSet<Global>>) {
    let functions: BTreeSet<&str> = assembly
        .lines()
        .filter_map(|line| {
            let rest = line.trim().strip_prefix(".type")?;
            let (name, kind) = rest.split_once(',')?;
            kind.contains("function").then_some(name.trim())
        })
        .collect();
    let mut current: Option<String> = None;
    let mut uses: BTreeMap<String, BTreeSet<Global>> = BTreeMap::new();
    let mut out = String::with_capacity(assembly.len());
    // The low half each register received from its last `movw #imm`.
    let mut low: BTreeMap<String, u64> = BTreeMap::new();
    for line in assembly.split_inclusive('\n') {
        let trimmed = line.trim();
        if let Some(label) = trimmed.strip_suffix(':')
            && functions.contains(label)
        {
            current = Some(label.to_owned());
            low.clear();
        }
        if let Some((mnemonic, operands)) = trimmed.split_once(char::is_whitespace)
            && let Some((rd, imm)) = operands.split_once(',')
            && let Some(value) = imm
                .trim()
                .strip_prefix('#')
                .and_then(|v| v.parse::<u64>().ok())
        {
            let rd = rd.trim().to_owned();
            match mnemonic {
                "movw" => {
                    low.insert(rd, value);
                }
                "movt" => {
                    if let (Some(lo), Some(function)) = (low.remove(&rd), &current) {
                        let address = (value << 16) | lo;
                        if let Some(device) = devices
                            .iter()
                            .find(|d| d.address <= address && address < d.address + d.size)
                        {
                            uses.entry(function.clone()).or_default().insert(*device);
                        }
                    }
                }
                _ => {}
            }
        }
        let mut words = trimmed.splitn(2, char::is_whitespace);
        let mnemonic = words.next().unwrap_or_default();
        let resolved = matches!(mnemonic, "movw" | "movt")
            .then(|| {
                let operands = words.next()?;
                let (rd, operand) = operands.split_once(',')?;
                let (upper, sym, offset) = symbol_half(operand)?;
                if upper != (mnemonic == "movt") {
                    return None;
                }
                let value = match globals.get(sym) {
                    Some(global) => {
                        if let Some(function) = &current {
                            uses.entry(function.clone()).or_default().insert(*global);
                        }
                        global.address.checked_add(offset)?
                    }
                    None => (code.get(sym)? | 1).checked_add(offset)?,
                };
                let half = if upper { value >> 16 } else { value & 0xffff } & 0xffff;
                let indent = &line[..line.len() - line.trim_start().len()];
                let newline = if line.ends_with('\n') { "\n" } else { "" };
                Some(format!(
                    "{indent}{mnemonic}\t{}, #{half}{newline}",
                    rd.trim()
                ))
            })
            .flatten();
        out.push_str(resolved.as_deref().unwrap_or(line));
    }
    (out, uses)
}

/// The fixed-address ranges a contract borrows (`0xADDR |-> bytes[N] rw|ro`).
pub fn literal_borrows(contract: &str) -> BTreeSet<Global> {
    let mut out = BTreeSet::new();
    let mut rest = contract;
    while let Some(at) = rest.find("0x") {
        rest = &rest[at + 2..];
        let hex_len = rest.bytes().take_while(u8::is_ascii_hexdigit).count();
        let Ok(address) = u64::from_str_radix(&rest[..hex_len], 16) else {
            continue;
        };
        let Some(tail) = rest[hex_len..].strip_prefix(" |-> bytes[") else {
            continue;
        };
        let size_len = tail.bytes().take_while(u8::is_ascii_digit).count();
        let (Ok(size), Some(mode)) = (
            tail[..size_len].parse::<u64>(),
            tail[size_len..].strip_prefix("] "),
        ) else {
            continue;
        };
        let writable = if mode.starts_with("rw") {
            true
        } else if mode.starts_with("ro") {
            false
        } else {
            continue;
        };
        // A function-pointer word: `ADDR |-> bytes[4] ro {0: i32(VALUE)}`.
        let code = mode
            .strip_prefix("ro {0: i32(")
            .and_then(|rest| rest.split_once(")}"))
            .and_then(|(value, _)| value.parse::<i64>().ok())
            .filter(|_| size == 4)
            .map(|value| value as u32);
        out.insert(Global {
            address,
            size,
            writable,
            code,
        });
    }
    out
}

/// The data each function reaches: its own and its direct callees', transitively.
pub fn reached(
    uses: &BTreeMap<String, BTreeSet<Global>>,
    calls: &BTreeMap<String, BTreeSet<String>>,
) -> BTreeMap<String, BTreeSet<Global>> {
    let mut reached = uses.clone();
    loop {
        let mut changed = false;
        for (caller, callees) in calls {
            let mut add = BTreeSet::new();
            for callee in callees {
                if let Some(globals) = reached.get(callee) {
                    add.extend(globals.iter().copied());
                }
            }
            let entry = reached.entry(caller.clone()).or_default();
            let before = entry.len();
            entry.extend(add);
            changed |= entry.len() != before;
        }
        if !changed {
            return reached;
        }
    }
}

/// Indirect calls: for each function of `assembly` with a `blx`, the functions that the
/// pointer words of its own data (`uses`, after `Image::split`) point to. A `blx` resolves only
/// to one of these; the checker decides which from the loaded value.
pub fn indirect(
    assembly: &str,
    uses: &BTreeMap<String, BTreeSet<Global>>,
    image: &Image,
) -> BTreeMap<String, BTreeSet<String>> {
    let mut callers = BTreeSet::new();
    let mut current: Option<&str> = None;
    for line in assembly.lines() {
        let trimmed = line.trim();
        if let Some(label) = trimmed.strip_suffix(':')
            && uses.contains_key(label)
        {
            current = Some(label);
        }
        if trimmed.split_whitespace().next() == Some("blx")
            && let Some(function) = current
        {
            callers.insert(function);
        }
    }
    callers
        .into_iter()
        .filter_map(|caller| {
            let targets: BTreeSet<String> = uses[caller]
                .iter()
                .filter_map(|g| image.pointee(g.code?))
                .map(str::to_owned)
                .collect();
            (!targets.is_empty()).then(|| (caller.to_owned(), targets))
        })
        .collect()
}

/// `calls` with the `indirect` edges added.
pub fn with_indirect(
    mut calls: BTreeMap<String, BTreeSet<String>>,
    indirect: &BTreeMap<String, BTreeSet<String>>,
) -> BTreeMap<String, BTreeSet<String>> {
    for (caller, targets) in indirect {
        calls
            .entry(caller.clone())
            .or_default()
            .extend(targets.iter().cloned());
    }
    calls
}

/// Direct calls (`bl sym`, `b sym`, `b.w sym`) of each function in the assembly.
pub fn calls(assembly: &str) -> BTreeMap<String, BTreeSet<String>> {
    calls_to(assembly, &BTreeSet::new())
}

/// Direct calls (`bl`, `b`) from each function of `assembly` to a function it defines or to one of
/// `externs`.
pub fn calls_to(assembly: &str, externs: &BTreeSet<&str>) -> BTreeMap<String, BTreeSet<String>> {
    let functions: BTreeSet<&str> = assembly
        .lines()
        .filter_map(|line| {
            let rest = line.trim().strip_prefix(".type")?;
            let (name, kind) = rest.split_once(',')?;
            kind.contains("function").then_some(name.trim())
        })
        .collect();
    let mut current = None;
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for line in assembly.lines() {
        let trimmed = line.trim();
        if let Some(label) = trimmed.strip_suffix(':')
            && functions.contains(label)
        {
            current = Some(label.to_owned());
            continue;
        }
        let mut words = trimmed.split_whitespace();
        if let (Some("bl" | "b" | "b.w"), Some(target), Some(function)) =
            (words.next(), words.next(), &current)
            && (functions.contains(target) || externs.contains(target))
        {
            out.entry(function.clone())
                .or_default()
                .insert(target.to_owned());
        }
    }
    out
}

/// The `borrow` clause lending `globals`, or nothing.
pub fn borrow_clause(globals: &BTreeSet<Global>) -> String {
    let caps: Vec<String> = globals
        .iter()
        .filter(|g| g.size > 0)
        .map(|g| match g.code {
            // The signed 32-bit value of the word (`i32`).
            Some(code) => format!(
                "0x{:x} |-> bytes[4] ro {{0: i32({})}}",
                g.address, code as i32
            ),
            None => format!(
                "0x{:x} |-> bytes[{}] {}",
                g.address,
                g.size,
                if g.writable { "rw" } else { "ro" }
            ),
        })
        .collect();
    if caps.is_empty() {
        String::new()
    } else {
        format!(" borrow {}", caps.join(", "))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const ASM: &str = "\
\t.type\tget,%function
get:
\tmovw\tr0, :lower16:counter
\tmovt\tr0, :upper16:counter
\tldr\tr0, [r0, #4]
\tbx\tlr
\t.type\tcaller,%function
caller:
\tpush\t{r7, lr}
\tbl\tget
\tmovw\tr1, :lower16:.L.str
\tpop\t{r7, pc}
";

    #[test]
    fn resolves_halves_and_reaches_through_calls() {
        let globals = data_symbols("counter D 20000124 8\ntable R 8001000 40\nf T 8000000 10\n");
        assert_eq!(globals.len(), 2);
        let (text, uses) = resolve(ASM, &globals, &BTreeMap::new(), &[]);
        assert!(text.contains("\tmovw\tr0, #292\n"));
        assert!(text.contains("\tmovt\tr0, #8192\n"));
        // A private label has no symbol in the image: left for the checker to refuse.
        assert!(text.contains(":lower16:.L.str"));
        let counter = globals["counter"];
        assert_eq!(uses["get"], BTreeSet::from([counter]));
        let reached = reached(&uses, &calls(ASM));
        assert_eq!(reached["caller"], BTreeSet::from([counter]));
        // A function's halves: its address with the Thumb bit set.
        let asm = "f:\n\tmovw\tr0, :lower16:cb\n\tmovt\tr0, :upper16:cb\n";
        let functions = BTreeMap::from([("cb".to_owned(), 0x0801_2344)]);
        let (text, uses) = resolve(asm, &globals, &functions, &[]);
        assert!(text.contains("\tmovw\tr0, #9029\n"), "{text}");
        assert!(text.contains("\tmovt\tr0, #2049\n"), "{text}");
        assert!(uses.is_empty());
        assert_eq!(
            borrow_clause(&reached["caller"]),
            " borrow 0x20000124 |-> bytes[8] rw"
        );
    }

    #[test]
    fn private_constants_become_internal_symbols() {
        let ir = "@.str = private unnamed_addr constant [6 x i8] c\"a = private \\00\", align 1\n\
                  @__const.g.loc = private unnamed_addr constant [3 x i32] [i32 7, i32 8, i32 9]\n\
                  @x = private global i32 0, align 4\n\
                  @a = private alias i32, ptr @x\n\
                  define private void @f() {\n  ret void\n}\n\
                  @tab = internal constant [2 x i32] zeroinitializer\n";
        let out = private_data_internal(ir);
        assert!(
            out.contains("@.str = internal unnamed_addr constant [6 x i8] c\"a = private \\00\"")
        );
        assert!(out.contains("@__const.g.loc = internal unnamed_addr constant"));
        assert!(out.contains("@x = internal global i32 0"));
        assert!(out.contains("@a = private alias"));
        assert!(out.contains("define private void @f()"));
        assert!(out.contains("@tab = internal constant"));
    }

    #[test]
    fn literal_borrows_of_a_contract() {
        let lent = literal_borrows(
            "#: partial extern fn Error_Handler [] borrow 0xe000e000 |-> bytes[4096] rw, \
             p |-> bytes[4] ro, 0x8001000 |-> bytes[16] ro ensures false stack 0",
        );
        assert_eq!(
            lent,
            BTreeSet::from([
                Global {
                    address: 0xe000_e000,
                    size: 4096,
                    writable: true,
                    code: None,
                },
                Global {
                    address: 0x800_1000,
                    size: 16,
                    writable: false,
                    code: None,
                },
            ])
        );
        assert!(literal_borrows("#: extern fn f [n] where n < 0x10 stack 0").is_empty());
    }

    #[test]
    fn a_name_defined_twice_is_not_resolved() {
        let globals = data_symbols(".str r 8001000 6\n.str r 8001010 9\n.str.1 r 8001020 4\n");
        assert_eq!(globals.keys().collect::<Vec<_>>(), [".str.1"]);
        let asm = "\t.type\tf,%function\nf:\n\tmovw\tr0, :lower16:.str\n\
                   \tmovw\tr1, :lower16:.str.1\n\tbx\tlr\n";
        let (text, uses) = resolve(asm, &globals, &BTreeMap::new(), &[]);
        assert!(text.contains(":lower16:.str\n"), "{text}");
        assert!(text.contains("\tmovw\tr1, #4128\n"), "{text}");
        assert_eq!(uses["f"].len(), 1);
    }

    #[test]
    fn device_ranges_fit_the_thumb_address_space() {
        assert!(device_regions("LAST 0xffffffff 1 ro").is_ok());
        for line in [
            "EMPTY 0 0 rw",
            "WRAP 0xffffffff 2 rw",
            "OVERFLOW 0xffffffffffffffff 1 ro",
        ] {
            assert!(device_regions(line).is_err(), "{line}");
        }
    }

    #[test]
    fn a_constant_address_in_a_device_block_lends_the_block() {
        let devices = device_regions("FLASH 0x4002_2000 0x400 rw # flash interface\n").unwrap();
        let asm = "\t.type\tunlock,%function\nunlock:\n\tmovw\tr0, #8192\n\tmovt\tr0, #16386\n\
                   \tldr\tr1, [r0, #40]\n\tbx\tlr\n";
        let (_, uses) = resolve(asm, &BTreeMap::new(), &BTreeMap::new(), &devices);
        assert_eq!(uses["unlock"], BTreeSet::from([devices[0]]));
        assert_eq!(
            borrow_clause(&uses["unlock"]),
            " borrow 0x40022000 |-> bytes[1024] rw"
        );
    }

    #[test]
    fn function_pointer_words_are_split_out() {
        // .data at 0x2000_0000: [0, 0x0800_0101 (f + 1), 7, 0x0800_0200 (even: not a pointer)].
        let mut bytes = Vec::new();
        for w in [0u32, 0x0800_0101, 7, 0x0800_0200] {
            bytes.extend(w.to_le_bytes());
        }
        let image = Image {
            sections: vec![(0x2000_0000, bytes)],
            functions: BTreeMap::from([
                (0x0800_0100, "f".to_owned()),
                (0x0800_0200, "g".to_owned()),
            ]),
        };
        let table = Global {
            address: 0x2000_0000,
            size: 16,
            writable: true,
            code: None,
        };
        let split = image.split(table);
        let rw = |address, size| Global {
            address,
            size,
            writable: true,
            code: None,
        };
        let word = Global {
            address: 0x2000_0004,
            size: 4,
            writable: false,
            code: Some(0x0800_0101),
        };
        assert_eq!(split, vec![rw(0x2000_0000, 4), word, rw(0x2000_0008, 8)]);
        let clause = borrow_clause(&split.iter().copied().collect());
        assert!(
            clause.contains("0x20000004 |-> bytes[4] ro {0: i32(134217985)}"),
            "{clause}"
        );
        // Parsed back from a contract, and split again, the same loans.
        let lent = literal_borrows(&clause);
        assert_eq!(lent, split.iter().copied().collect());
        assert_eq!(image.split(word), vec![word]);
    }
}
