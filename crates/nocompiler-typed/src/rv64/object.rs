//! Text versus object: the words in the assembled ELF relocatable object
//! must be the encodings of the instructions the checker read, so what is checked is what
//! runs. Calls to symbols are matched against the object's relocations.

use crate::rv64::asm::Program;
use crate::rv64::check::{CheckError, Rule};
use crate::rv64::isa::{Instr, Target, encode_words};
use std::collections::BTreeMap;

struct Sec {
    name: String,
    ty: u32,
    flags: u64,
    addr: u64,
    off: usize,
    size: usize,
    link: u32,
    info: u32,
}

struct Elf<'a> {
    d: &'a [u8],
    is64: bool,
    machine: u16,
    secs: Vec<Sec>,
}

fn u16_at(d: &[u8], o: usize) -> Option<u16> {
    Some(u16::from_le_bytes(d.get(o..o + 2)?.try_into().ok()?))
}
fn u32_at(d: &[u8], o: usize) -> Option<u32> {
    Some(u32::from_le_bytes(d.get(o..o + 4)?.try_into().ok()?))
}
fn u64_at(d: &[u8], o: usize) -> Option<u64> {
    Some(u64::from_le_bytes(d.get(o..o + 8)?.try_into().ok()?))
}
fn cstr(d: &[u8], o: usize) -> Option<String> {
    let s = d.get(o..)?;
    let e = s.iter().position(|b| *b == 0)?;
    Some(String::from_utf8_lossy(&s[..e]).into_owned())
}

impl<'a> Elf<'a> {
    fn parse(d: &'a [u8]) -> Result<Elf<'a>, String> {
        Self::parse_kind(d, false)
    }

    fn parse_kind(d: &'a [u8], linked: bool) -> Result<Elf<'a>, String> {
        Self::parse_mode(d, Some(linked))
    }

    /// `linked`: `Some(true)` a linked image, `Some(false)` a RISC-V object, `None` any ELF
    /// of a known target, linked or not. Supports little-endian ELF64 (RV64, AArch64) and ELF32
    /// (`EM_ARM` / Thumb-2).
    fn parse_mode(d: &'a [u8], linked: Option<bool>) -> Result<Elf<'a>, String> {
        let is64 = match (d.get(0..4), d.get(4), d.get(5)) {
            (Some(b"\x7fELF"), Some(&2), Some(&1)) => true,
            (Some(b"\x7fELF"), Some(&1), Some(&1)) => false,
            _ => return Err("not a little-endian ELF file".into()),
        };
        let any = linked.is_none();
        let linked = linked.unwrap_or(true);
        let machine = u16_at(d, 0x12).ok_or("truncated ELF")?;
        let target = crate::target::Target::from_elf_machine(machine);
        if linked && target.is_none() {
            return Err("not a RISC-V, AArch64, or ARM/Thumb image".into());
        }
        if !is64 && target != Some(crate::target::Target::Thumb) {
            return Err("ELF32 is only supported for ARM/Thumb images".into());
        }
        if any {
            // only the section headers and symbols are read
        } else if !linked && machine != 243 {
            return Err("not a RISC-V object".into());
        }
        let ty = u16_at(d, 0x10);
        if !linked && ty != Some(1) {
            return Err("not a relocatable object (ET_REL)".into());
        }
        if !any && linked && ty != Some(2) && ty != Some(3) {
            return Err("not a linked executable (ET_EXEC or ET_DYN)".into());
        }
        let bad = || "truncated ELF".to_string();
        let mut raw = Vec::new();
        let shstrndx;
        if is64 {
            let shoff = u64_at(d, 0x28).ok_or_else(bad)? as usize;
            let shentsize = u16_at(d, 0x3a).ok_or_else(bad)? as usize;
            let shnum = u16_at(d, 0x3c).ok_or_else(bad)? as usize;
            shstrndx = u16_at(d, 0x3e).ok_or_else(bad)? as usize;
            for i in 0..shnum {
                let h = shoff + i * shentsize;
                raw.push((
                    u32_at(d, h).ok_or_else(bad)?,
                    u32_at(d, h + 4).ok_or_else(bad)?,
                    u64_at(d, h + 8).ok_or_else(bad)?,
                    u64_at(d, h + 16).ok_or_else(bad)?,
                    u64_at(d, h + 24).ok_or_else(bad)? as usize,
                    u64_at(d, h + 32).ok_or_else(bad)? as usize,
                    u32_at(d, h + 40).ok_or_else(bad)?,
                    u32_at(d, h + 44).ok_or_else(bad)?,
                ));
            }
        } else {
            let shoff = u32_at(d, 0x20).ok_or_else(bad)? as usize;
            let shentsize = u16_at(d, 0x2e).ok_or_else(bad)? as usize;
            let shnum = u16_at(d, 0x30).ok_or_else(bad)? as usize;
            shstrndx = u16_at(d, 0x32).ok_or_else(bad)? as usize;
            for i in 0..shnum {
                let h = shoff + i * shentsize;
                raw.push((
                    u32_at(d, h).ok_or_else(bad)?,
                    u32_at(d, h + 4).ok_or_else(bad)?,
                    u64::from(u32_at(d, h + 8).ok_or_else(bad)?),
                    u64::from(u32_at(d, h + 12).ok_or_else(bad)?),
                    u32_at(d, h + 16).ok_or_else(bad)? as usize,
                    u32_at(d, h + 20).ok_or_else(bad)? as usize,
                    u32_at(d, h + 24).ok_or_else(bad)?,
                    u32_at(d, h + 28).ok_or_else(bad)?,
                ));
            }
        }
        let stro = raw.get(shstrndx).ok_or_else(bad)?.4;
        let secs = raw
            .into_iter()
            .map(|(n, ty, flags, addr, off, size, link, info)| Sec {
                name: cstr(d, stro + n as usize).unwrap_or_default(),
                ty,
                flags,
                addr,
                off,
                size,
                link,
                info,
            })
            .collect();
        Ok(Elf {
            d,
            is64,
            machine,
            secs,
        })
    }

    /// (name, section index, value). On ARM/Thumb (`EM_ARM`), clears the Thumb interworking
    /// bit 0 on `STT_FUNC` symbols so addresses are instruction PCs.
    fn symbols(&self) -> Vec<(String, usize, u64)> {
        let mut out = Vec::new();
        for s in self.secs.iter().filter(|s| s.ty == 2) {
            let str_off = self.secs.get(s.link as usize).map(|t| t.off).unwrap_or(0);
            if self.is64 {
                for k in 0..s.size / 24 {
                    let e = s.off + k * 24;
                    let (Some(n), Some(sh), Some(v)) = (
                        u32_at(self.d, e),
                        u16_at(self.d, e + 6),
                        u64_at(self.d, e + 8),
                    ) else {
                        continue;
                    };
                    out.push((
                        cstr(self.d, str_off + n as usize).unwrap_or_default(),
                        sh as usize,
                        v,
                    ));
                }
            } else {
                for k in 0..s.size / 16 {
                    let e = s.off + k * 16;
                    let (Some(n), Some(v), Some(info), Some(sh)) = (
                        u32_at(self.d, e),
                        u32_at(self.d, e + 4),
                        self.d.get(e + 12).copied(),
                        u16_at(self.d, e + 14),
                    ) else {
                        continue;
                    };
                    let mut val = u64::from(v);
                    if self.machine == 40 && (info & 0xf) == 2 {
                        val &= !1;
                    }
                    out.push((
                        cstr(self.d, str_off + n as usize).unwrap_or_default(),
                        sh as usize,
                        val,
                    ));
                }
            }
        }
        out
    }

    /// Relocations applying to section `target`: offset → (type, symbol name).
    fn relocs(&self, target: usize, syms: &[(String, usize, u64)]) -> BTreeMap<u64, (u32, String)> {
        let mut out = BTreeMap::new();
        for s in self
            .secs
            .iter()
            .filter(|s| s.ty == 4 && s.info as usize == target)
        {
            for k in 0..s.size / 24 {
                let e = s.off + k * 24;
                let (Some(off), Some(info)) = (u64_at(self.d, e), u64_at(self.d, e + 8)) else {
                    continue;
                };
                let ty = (info & 0xffff_ffff) as u32;
                if ty == 51 {
                    continue; // R_RISCV_RELAX: a hint, the bytes are unchanged
                }
                let sym = syms
                    .get((info >> 32) as usize)
                    .map(|s| s.0.clone())
                    .unwrap_or_default();
                out.insert(off, (ty, sym));
            }
        }
        out
    }
}

/// The addresses of the named symbols of a linked RISC-V or AArch64 ELF (for the export with
/// `--image`, docs/implementation/typed.md). Undefined symbols (section 0) are left out.
pub fn symbol_addresses(bytes: &[u8]) -> Result<BTreeMap<String, u64>, String> {
    let elf = Elf::parse_kind(bytes, true)?;
    Ok(elf
        .symbols()
        .into_iter()
        .filter(|(n, sh, _)| !n.is_empty() && *sh != 0)
        .map(|(n, _, v)| (n, v))
        .collect())
}

/// The sizes (`st_size`) of the defined symbols of an ELF: a function's code range in a linked
/// image is its address and this size.
pub fn symbol_sizes(bytes: &[u8]) -> Result<BTreeMap<String, u64>, String> {
    symbol_sizes_of(bytes, Elf::parse_kind(bytes, true)?)
}

/// `symbol_sizes` of an object or a linked image of either target.
pub fn symbol_sizes_any(bytes: &[u8]) -> Result<BTreeMap<String, u64>, String> {
    symbol_sizes_of(bytes, Elf::parse_mode(bytes, None)?)
}

fn symbol_sizes_of(bytes: &[u8], elf: Elf) -> Result<BTreeMap<String, u64>, String> {
    let mut out = BTreeMap::new();
    for s in elf.secs.iter().filter(|s| s.ty == 2) {
        let str_off = elf.secs.get(s.link as usize).map(|t| t.off).unwrap_or(0);
        if elf.is64 {
            for k in 0..s.size / 24 {
                let e = s.off + k * 24;
                let (Some(n), Some(sh), Some(sz)) = (
                    u32_at(bytes, e),
                    u16_at(bytes, e + 6),
                    u64_at(bytes, e + 16),
                ) else {
                    continue;
                };
                let name = cstr(bytes, str_off + n as usize).unwrap_or_default();
                if !name.is_empty() && sh != 0 {
                    out.insert(name, sz);
                }
            }
        } else {
            for k in 0..s.size / 16 {
                let e = s.off + k * 16;
                let (Some(n), Some(sz), Some(sh)) = (
                    u32_at(bytes, e),
                    u32_at(bytes, e + 8),
                    u16_at(bytes, e + 14),
                ) else {
                    continue;
                };
                let name = cstr(bytes, str_off + n as usize).unwrap_or_default();
                if !name.is_empty() && sh != 0 {
                    out.insert(name, u64::from(sz));
                }
            }
        }
    }
    Ok(out)
}

/// The `.text` section of a linked ARM/Thumb ELF32: its base address and 16-bit halfwords.
pub fn text_halfwords(bytes: &[u8]) -> Result<(u64, Vec<u16>), String> {
    let elf = Elf::parse_kind(bytes, true)?;
    let sec = elf
        .secs
        .iter()
        .find(|s| s.name == ".text")
        .ok_or("no .text section")?;
    let mut data = bytes
        .get(sec.off..sec.off + sec.size)
        .ok_or("truncated .text")?
        .to_vec();
    // Code a program places in a section of its own (`__attribute__((section(".X")))`, e.g.
    // OEMiROT's `.BL2_Error_Code`) that the linker puts directly after `.text`: allocated,
    // executable bytes in the file, starting exactly at the end of the code read so far.
    const SHT_PROGBITS: u32 = 1;
    const SHF_ALLOC_EXEC: u64 = 0x2 | 0x4;
    while let Some(next) = elf.secs.iter().find(|s| {
        s.ty == SHT_PROGBITS
            && s.flags & SHF_ALLOC_EXEC == SHF_ALLOC_EXEC
            && s.size != 0
            && s.addr == sec.addr + data.len() as u64
    }) {
        data.extend_from_slice(
            bytes
                .get(next.off..next.off + next.size)
                .ok_or_else(|| format!("truncated {}", next.name))?,
        );
    }
    if sec.addr % 2 != 0 || data.len() % 2 != 0 {
        return Err(".text is not halfword-aligned".into());
    }
    Ok((
        sec.addr,
        data.chunks_exact(2)
            .map(|h| u16::from_le_bytes([h[0], h[1]]))
            .collect(),
    ))
}

/// The `.text` section of a linked RISC-V or AArch64 ELF: its address and its 32-bit words (the code
/// image the Lean checker runs on).
pub fn text_words(bytes: &[u8]) -> Result<(u64, Vec<u32>), String> {
    let elf = Elf::parse_kind(bytes, true)?;
    let sec = elf
        .secs
        .iter()
        .find(|s| s.name == ".text")
        .ok_or("no .text section")?;
    let data = bytes
        .get(sec.off..sec.off + sec.size)
        .ok_or("truncated .text")?;
    Ok((
        sec.addr,
        data.chunks_exact(4)
            .map(|w| u32::from_le_bytes([w[0], w[1], w[2], w[3]]))
            .collect(),
    ))
}

/// Compares every function's instructions with the object's bytes.
pub fn compare(prog: &Program, bytes: &[u8]) -> Vec<CheckError> {
    let mut errs = Vec::new();
    let e = |line, msg: String| CheckError {
        callee: None,
        rule: Rule::Object,
        line,
        msg,
    };
    let elf = match Elf::parse(bytes) {
        Ok(x) => x,
        Err(m) => return vec![e(0, m)],
    };
    let syms = elf.symbols();
    for f in &prog.funcs {
        let Some(si) = elf.secs.iter().position(|s| s.name == f.section) else {
            errs.push(e(
                f.line,
                format!("section {} of '{}' is not in the object", f.section, f.name),
            ));
            continue;
        };
        let sec = &elf.secs[si];
        let relocs = elf.relocs(si, &syms);
        let Some(first) = f.instrs.first() else {
            continue;
        };
        match syms.iter().find(|s| s.0 == f.name) {
            Some(s) if s.1 == si && s.2 == first.addr => {}
            Some(s) => {
                errs.push(e(
                    f.line,
                    format!(
                        "'{}' is at {}+{:#x} in the object, the text puts it at {}+{:#x}",
                        f.name,
                        elf.secs.get(s.1).map(|x| x.name.as_str()).unwrap_or("?"),
                        s.2,
                        f.section,
                        first.addr
                    ),
                ));
                continue;
            }
            None => {} // a local label without a symbol: positions still compared
        }
        for pi in &f.instrs {
            let off = match &pi.instr {
                Instr::Jal { target, .. }
                | Instr::Branch { target, .. }
                | Instr::CallPair { target, .. } => {
                    match target {
                        Target::Local(t) => Some(f.instrs[*t].addr as i64 - pi.addr as i64),
                        Target::Symbol(name) => match relocs.get(&pi.addr) {
                            Some((_, sym)) if sym == name => None,
                            Some((_, sym)) => {
                                errs.push(e(pi.line, format!("relocation at {:#x} is for '{sym}', the text says '{name}'", pi.addr)));
                                continue;
                            }
                            None => match syms.iter().find(|s| s.0 == *name && s.1 == si) {
                                Some(s) => Some(s.2 as i64 - pi.addr as i64),
                                None => {
                                    errs.push(e(
                                        pi.line,
                                        format!("no relocation or local symbol for '{name}'"),
                                    ));
                                    continue;
                                }
                            },
                        },
                    }
                }
                _ => None,
            };
            let Some(words) = encode_words(&pi.instr, off) else {
                errs.push(e(
                    pi.line,
                    "instruction cannot be encoded (offset out of range)".into(),
                ));
                continue;
            };
            for (k, w) in words.iter().enumerate() {
                let a = pi.addr as usize + 4 * k;
                let got = if a + 4 <= sec.size {
                    u32_at(elf.d, sec.off + a)
                } else {
                    None
                };
                if got != Some(*w) {
                    errs.push(e(pi.line, format!("object word at {}+{a:#x} is {}, the checked instruction encodes as {w:#010x}", f.section, got.map(|g| format!("{g:#010x}")).unwrap_or("missing".into()))));
                }
            }
        }
    }
    // data symbols: the bytes the checker took fields from must be the object's
    for (name, d) in &prog.data {
        let Some(si) = elf.secs.iter().position(|s| s.name == d.section) else {
            errs.push(e(
                d.line,
                format!(
                    "data section {} of '{name}' is not in the object",
                    d.section
                ),
            ));
            continue;
        };
        let sec = &elf.secs[si];
        if sec.ty == 8 {
            // SHT_NOBITS: zeros
            if d.bytes.iter().any(|b| b.is_some_and(|b| b != 0)) {
                errs.push(e(
                    d.line,
                    format!("'{name}' is in a NOBITS section but has non-zero bytes"),
                ));
            }
            continue;
        }
        for (j, b) in d.bytes.iter().enumerate() {
            let Some(b) = b else { continue };
            let at = d.offset as usize + j;
            let got = if at < sec.size {
                elf.d.get(sec.off + at).copied()
            } else {
                None
            };
            if got != Some(*b) {
                errs.push(e(d.line, format!("data byte {}+{at:#x} of '{name}' is {got:?} in the object, {b:#04x} in the text", d.section)));
                break;
            }
        }
    }
    errs
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::target::Target;
    use std::path::Path;

    #[test]
    fn thumb_elf32_symbols_and_halfwords() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/fixtures/armv7em/kernels-cortex-m4.elf");
        let bytes = std::fs::read(&path).expect("fixture ELF32 readable");
        assert_eq!(Target::of_elf(&bytes), Some(Target::Thumb));
        let addrs = symbol_addresses(&bytes).expect("symbol_addresses");
        // Thumb FUNC symbols have bit 0 stripped; data symbols are untouched.
        assert_eq!(addrs.get("sat_add"), Some(&0x0800_0000));
        assert_eq!(addrs.get("init_pair"), Some(&0x0800_0016));
        assert_eq!(addrs.get("sum_words"), Some(&0x0800_004c));
        assert_eq!(addrs.get("buf_src"), Some(&0x2000_0000));
        assert_eq!(addrs.get("buf_dst"), Some(&0x2000_0008));
        let sizes = symbol_sizes(&bytes).expect("symbol_sizes");
        assert_eq!(sizes.get("init_pair"), Some(&26));
        assert_eq!(sizes.get("sum_words"), Some(&24));
        let (base, hws) = text_halfwords(&bytes).expect("text_halfwords");
        assert_eq!(base, 0x0800_0000);
        assert_eq!(hws.len(), 0x76 / 2);
    }
}
