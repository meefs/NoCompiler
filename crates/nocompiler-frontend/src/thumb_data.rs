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

/// A data object of the linked image: address, size, writable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Global {
    pub address: u64,
    pub size: u64,
    pub writable: bool,
}

/// Data symbols of the image from `llvm-nm --defined-only --print-size --format=posix` output.
pub fn data_symbols(nm_output: &str) -> BTreeMap<String, Global> {
    nm_output
        .lines()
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
/// data each function names directly. Halves of other symbols (functions, private `.L` labels
/// the image has no symbol for) are left as they are.
///
/// A `movw rd, #lo` followed by `movt rd, #hi` forms the constant `hi:lo`; when it lies in one of
/// `devices`, the function uses that device block.
pub fn resolve(
    assembly: &str,
    globals: &BTreeMap<String, Global>,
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
                let global = globals.get(sym)?;
                if upper != (mnemonic == "movt") {
                    return None;
                }
                let value = global.address.checked_add(offset)?;
                let half = if upper { value >> 16 } else { value & 0xffff } & 0xffff;
                if let Some(function) = &current {
                    uses.entry(function.clone()).or_default().insert(*global);
                }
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

/// Direct calls (`bl sym`, `b sym`, `b.w sym`) of each function in the assembly.
pub fn calls(assembly: &str) -> BTreeMap<String, BTreeSet<String>> {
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
            && functions.contains(target)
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
        .map(|g| {
            format!(
                "0x{:x} |-> bytes[{}] {}",
                g.address,
                g.size,
                if g.writable { "rw" } else { "ro" }
            )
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
        let (text, uses) = resolve(ASM, &globals, &[]);
        assert!(text.contains("\tmovw\tr0, #292\n"));
        assert!(text.contains("\tmovt\tr0, #8192\n"));
        // A private label has no symbol in the image: left for the checker to refuse.
        assert!(text.contains(":lower16:.L.str"));
        let counter = globals["counter"];
        assert_eq!(uses["get"], BTreeSet::from([counter]));
        let reached = reached(&uses, &calls(ASM));
        assert_eq!(reached["caller"], BTreeSet::from([counter]));
        assert_eq!(
            borrow_clause(&reached["caller"]),
            " borrow 0x20000124 |-> bytes[8] rw"
        );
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
        let (_, uses) = resolve(asm, &BTreeMap::new(), &devices);
        assert_eq!(uses["unlock"], BTreeSet::from([devices[0]]));
        assert_eq!(
            borrow_clause(&uses["unlock"]),
            " borrow 0x40022000 |-> bytes[1024] rw"
        );
    }
}
