//! `nocompiler equiv prove` on linked ELF files (level 2, docs/deployment.md).
//!
//! A side is `FILE.elf:FUNCTION` (a symbol) or `FILE.elf:0xSTART:0xEND` (an executable range,
//! end exclusive; the form for stripped files). The relational proof is the one `prove` emits on
//! the selected words (`codeL`, `codeR`); this module adds, in the same Lean module, that those
//! code images are what the files deliver: the files' bytes are embedded (`elf_file`), parsed
//! (`Deployment.ELF.Image.parse`) and bound to the code (`rvBind`) by the kernel. The result is the
//! theorem `RelCheck.deployed_equiv`, whose only hypotheses are the loader assumptions
//! `Holds img 0 m` (category `l2-relocation`), and, for `ET_EXEC`, `RelCheck.linux_loaded{L,R}`:
//! the same binding under the Linux loader model with no hypothesis.
//!
//! With `--in-place` (both files `ET_EXEC`, the two functions at the same address), the module also
//! proves `RelCheck.in_place`: the two files deliver the same bytes and page permissions at every
//! address outside the region `[start, max end)`, and the same entry and program headers
//! (`Deployment.Elf.sameOutside`, checked by the kernel). Two `ET_DYN` files, and two Thumb-2
//! (`EM_ARM`, ELF32) `ET_EXEC` firmware files, are compared on their file images instead
//! (`Deployment.ELF.Image.Image.sameOutside`: the same ELF header and program headers, and the same
//! byte and permissions at every link-time address outside the region). A change elsewhere in the
//! file (data, other code, the entry, a segment) is rejected.

use crate::deployment::placed::Placed;
use crate::equivalence::{self, Side};
use nocompiler_proof::lean_runtime::{self, Limits, Mode};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

use nocompiler_core::reader::{cstr_lossy as cstr, u16_le, u32_le};

pub(crate) const EM_RISCV: u16 = 243;
pub(crate) const EM_AARCH64: u16 = 183;
pub(crate) const EM_ARM: u16 = 40;

/// Detect whether any Thumb-2 wide instruction in `halfwords[lo..hi]` uses an ARMv7E-M DSP
/// encoding: `qadd`/`qsub`/`qdadd`/`qdsub`, `smla*`/`smul*`/`smlad*`/`smlsd*`/`smlal*`, the
/// parallel additions (`sadd16`, ...), the extend-and-add forms (`sxtab`, `sxtab16`, ...),
/// `sxtb16`/`uxtb16` and `pkhbt`/`pkhtb`. A function using one is checked under the DSP profile:
/// under the base profile the instruction faults, and both sides faulting would make the
/// (partial) equivalence vacuous.
fn has_thumb_dsp(halfwords: &[u16], lo: usize, hi: usize) -> bool {
    let mut i = lo.min(hi);
    let end = hi.min(halfwords.len());
    while i < end {
        let hw = halfwords[i];
        if hw >= 0xE800 {
            if i + 1 < end {
                let hw2 = halfwords[i + 1];
                // QADD / QDADD / QSUB / QDSUB (0xFA80..0xFA8F, hw2[7:4] in {8,9,A,B})
                if (hw & 0xFFF0) == 0xFA80 && (hw2 & 0x00C0) == 0x0080 {
                    return true;
                }
                // SMLABB/BT/TB/TT, SMULBB/BT/TB/TT, SMLAWB/WT, SMULWB/WT, SMLAD/SMLSD (0xFB10..0xFB4F)
                if (0xFB10..=0xFB4F).contains(&hw) {
                    return true;
                }
                // SMLALBB/BT/TB/TT, SMLALD{X} (0xFBC0..0xFBCF, hw2[7:4] in 8..=13)
                if (0xFBC0..=0xFBCF).contains(&hw) && (8..=13).contains(&((hw2 >> 4) & 15)) {
                    return true;
                }
                // parallel addition and subtraction (0xFA80..0xFAFF, hw2 1111 xxxx 0xxx xxxx)
                if (hw & 0xFF80) == 0xFA80 && (hw2 & 0xF080) == 0xF000 {
                    return true;
                }
                // extend (0xFA00..0xFA5F, hw2 1111 xxxx 10xx xxxx): all but SXTH/UXTH/SXTB/UXTB
                // (op1 000/001/100/101 with Rn = PC) are DSP
                if (hw & 0xFF80) == 0xFA00 && (hw2 & 0xF0C0) == 0xF080 {
                    let op1 = (hw >> 4) & 7;
                    if matches!(op1, 0b010 | 0b011) || (hw & 0xF) != 0xF {
                        return true;
                    }
                }
                // PKHBT / PKHTB (0xEAC0..0xEACF: data processing, shifted register, op 0110, S 0)
                if (hw & 0xFFF0) == 0xEAC0 && (hw2 & 0x8010) == 0 {
                    return true;
                }
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    false
}

/// Read Thumb-2 code from firmware or a named, sized Thumb function in a shared image.
pub(crate) fn read_thumb_side(
    spec: &str,
    elf_path: &str,
    src_path: &str,
    bytes: &[u8],
    rest: &[&str],
) -> Result<Side, String> {
    if bytes.get(0..4) != Some(b"\x7fELF") || bytes.get(4) != Some(&1) || bytes.get(5) != Some(&1) {
        return Err(format!("{elf_path}: not a little-endian ELF32 file"));
    }
    let kind = u16_le(bytes, 0x10).ok_or("truncated ELF32")?;
    if !matches!(kind, 2 | 3) {
        return Err(format!(
            "{elf_path}: expected a linked ET_EXEC or ET_DYN ARM/Thumb image (ELF type {kind})"
        ));
    }
    let machine = u16_le(bytes, 0x12).ok_or("truncated ELF32")?;
    if machine != EM_ARM {
        return Err(format!("{elf_path}: not an ARM/Thumb ELF32"));
    }
    let bad = || format!("{elf_path}: truncated ELF32");
    let shoff = u32_le(bytes, 0x20).ok_or_else(bad)? as usize;
    let shentsize = u16_le(bytes, 0x2e).ok_or_else(bad)? as usize;
    let shnum = u16_le(bytes, 0x30).ok_or_else(bad)? as usize;
    let shstrndx = u16_le(bytes, 0x32).ok_or_else(bad)? as usize;
    let mut raw = Vec::with_capacity(shnum);
    for i in 0..shnum {
        let h = shoff + i * shentsize;
        raw.push((
            u32_le(bytes, h).ok_or_else(bad)?,
            u32_le(bytes, h + 4).ok_or_else(bad)?,
            u64::from(u32_le(bytes, h + 12).ok_or_else(bad)?),
            u32_le(bytes, h + 16).ok_or_else(bad)? as usize,
            u32_le(bytes, h + 20).ok_or_else(bad)? as usize,
            u32_le(bytes, h + 24).ok_or_else(bad)? as usize,
        ));
    }
    let strtab_off = raw.get(shstrndx).ok_or_else(bad)?.3;
    let secs: Vec<(String, u32, u64, usize, usize, usize)> = raw
        .into_iter()
        .map(|(n, ty, addr, off, size, link)| {
            (
                cstr(bytes, strtab_off + n as usize).unwrap_or_default(),
                ty,
                addr,
                off,
                size,
                link,
            )
        })
        .collect();
    let (text_idx, text_addr, text_off, text_size) = secs
        .iter()
        .enumerate()
        .find(|(_, s)| s.0 == ".text")
        .map(|(i, s)| (i as u16, s.2, s.3, s.4))
        .ok_or_else(|| format!("{elf_path}: no .text"))?;
    let data = bytes
        .get(text_off..text_off + text_size)
        .ok_or_else(|| format!("{elf_path}: .text outside the file"))?;
    if text_addr % 2 != 0 || data.len() % 2 != 0 {
        return Err(format!("{elf_path}: .text is not halfword-aligned"));
    }
    let halfwords: Vec<u16> = data
        .chunks_exact(2)
        .map(|c| u16::from_le_bytes([c[0], c[1]]))
        .collect();
    // EM_ARM alone cannot distinguish ARM from Thumb. For shared images
    // require the Thumb function marker and reject unresolved relocation tables.
    if kind == 3 && (rest.len() != 1 || secs.iter().any(|s| matches!(s.1, 4 | 9 | 19) && s.4 != 0))
    {
        return Err(format!(
            "{elf_path}: select a named Thumb function in an image without relocations"
        ));
    }
    let mut syms = Vec::new();
    for s in secs.iter().filter(|s| s.1 == 2 || (kind == 3 && s.1 == 11)) {
        let sym_str = secs.get(s.5).map(|t| t.3).unwrap_or(0);
        for k in 0..s.4 / 16 {
            let e = s.3 + k * 16;
            let (Some(n), Some(v), Some(sz), Some(info), Some(sh)) = (
                u32_le(bytes, e),
                u32_le(bytes, e + 4),
                u32_le(bytes, e + 8),
                bytes.get(e + 12).copied(),
                u16_le(bytes, e + 14),
            ) else {
                continue;
            };
            let name = cstr(bytes, sym_str + n as usize).unwrap_or_default();
            let mut addr = u64::from(v);
            let is_func = (info & 0xf) == 2;
            if kind == 3
                && name == rest[0]
                && sh != 0
                && (!is_func || sh != text_idx || addr & 1 == 0 || sz == 0)
            {
                return Err(format!("{spec}: expected a sized Thumb function in .text"));
            }
            if is_func || (sh == text_idx && addr % 2 == 1) {
                addr &= !1;
            }
            syms.push((name, sh, addr, u64::from(sz)));
        }
    }
    let text_end = text_addr + 2 * halfwords.len() as u64;
    let (func, entry, size) = match rest {
        [f] => {
            let s = syms.iter().find(|s| s.0 == *f && s.1 != 0).ok_or_else(|| {
                format!("{f}: not a symbol of {elf_path} (stripped? give START:END)")
            })?;
            if kind == 3
                && syms
                    .iter()
                    .any(|other| other.0 == *f && other.1 != 0 && other != s)
            {
                return Err(format!("{spec}: conflicting Thumb symbol definitions"));
            }
            let size = if s.3 != 0 {
                s.3
            } else {
                syms.iter()
                    .filter(|t| {
                        t.1 == s.1
                            && t.2 > s.2
                            && !t.0.is_empty()
                            && !t.0.starts_with("__rl_")
                            && !t.0.starts_with('$')
                    })
                    .map(|t| t.2)
                    .min()
                    .unwrap_or(text_end)
                    .saturating_sub(s.2)
            };
            ((*f).to_string(), s.2, size)
        }
        [a, b] => {
            let (a, b) = (num(a)? & !1, num(b)?);
            if b <= a {
                return Err(format!("{spec}: empty region"));
            }
            (format!("{a:#x}"), a, b - a)
        }
        _ => {
            return Err(format!(
                "{spec}: expected FILE.elf:FUNCTION or FILE.elf:START:END"
            ));
        }
    };
    if size == 0 || entry % 2 != 0 || size % 2 != 0 || entry < text_addr || entry + size > text_end
    {
        return Err(format!(
            "{spec}: the region [{entry:#x}, {:#x}) is not halfword-aligned inside .text [{text_addr:#x}, {text_end:#x})",
            entry + size
        ));
    }
    let mut labels = BTreeMap::new();
    for (raw_name, sh, val, _) in &syms {
        if *sh == 0 || raw_name.is_empty() || raw_name.starts_with('$') {
            continue;
        }
        let name = match raw_name.strip_prefix("__rl_") {
            Some(r) => format!(".{r}"),
            None => raw_name.clone(),
        };
        if *val >= entry && *val < entry + size {
            labels.entry(name).or_insert(*val);
        }
    }
    let lo = ((entry - text_addr) / 2) as usize;
    let hi = lo + (size / 2) as usize;
    let mut thumb_dsp = has_thumb_dsp(&halfwords, lo, hi);
    // Calls (`bl`) and tail calls (`b.w`) to function symbols, transitively: their code runs as
    // part of the function (docs/implementation/relational-checker.md, level 0).
    let mut callees: Vec<(u64, u64, String)> = Vec::new();
    let mut todo = vec![(entry, size)];
    while let Some((a, n)) = todo.pop() {
        let lo = ((a - text_addr) / 2) as usize;
        let hi = (lo + (n / 2) as usize).min(halfwords.len());
        let mut i = lo;
        while i < hi {
            let h0 = halfwords[i];
            let wide = h0 >> 11 >= 0b11101;
            if wide && i + 1 < hi {
                let h1 = halfwords[i + 1];
                // T1 `bl` (11x1) and T4 `b.w` (10x1): S:J1:J2 with imm10:imm11
                if h0 >> 11 == 0b11110 && (h1 & 0xd000 == 0xd000 || h1 & 0xd000 == 0x9000) {
                    let s_ = u32::from((h0 >> 10) & 1);
                    let j1 = u32::from((h1 >> 13) & 1);
                    let j2 = u32::from((h1 >> 11) & 1);
                    let i1 = 1 ^ (j1 ^ s_);
                    let i2 = 1 ^ (j2 ^ s_);
                    let imm = (s_ << 24)
                        | (i1 << 23)
                        | (i2 << 22)
                        | (u32::from(h0 & 0x3ff) << 12)
                        | (u32::from(h1 & 0x7ff) << 1);
                    let off = ((imm << 7) as i32 >> 7) as i64;
                    let pc = text_addr + 2 * i as u64;
                    let t = (pc as i64 + 4 + off) as u64;
                    let inside = (t >= entry && t < entry + size)
                        || callees.iter().any(|c| t >= c.0 && t < c.0 + c.1);
                    if !inside
                        && let Some(f) = syms.iter().find(|x| {
                            x.2 == t
                                && x.1 == text_idx
                                && !x.0.is_empty()
                                && !x.0.starts_with('$')
                                && !x.0.starts_with("__rl_")
                        })
                    {
                        let n = if f.3 != 0 {
                            f.3
                        } else {
                            syms.iter()
                                .filter(|u| {
                                    u.1 == f.1
                                        && u.2 > f.2
                                        && !u.0.is_empty()
                                        && !u.0.starts_with('$')
                                })
                                .map(|u| u.2)
                                .min()
                                .unwrap_or(text_end)
                                .saturating_sub(f.2)
                        };
                        if n > 0 && n % 2 == 0 && t + n <= text_end {
                            callees.push((t, n, f.0.clone()));
                            todo.push((t, n));
                        }
                    }
                }
                i += 2;
            } else {
                i += 1;
            }
        }
    }
    // the callees run as part of the function: their instructions choose the profile too
    for c in &callees {
        let lo = ((c.0 - text_addr) / 2) as usize;
        thumb_dsp |= has_thumb_dsp(&halfwords, lo, lo + (c.1 / 2) as usize);
    }
    // the code image: only the span of the function and its callees (the checker decodes nothing
    // else; the whole `.text` as one literal made the Lean modules, the binding's above all, slow
    // and large: a 170 KB firmware took > 10 GB)
    let span_lo = callees.iter().map(|c| c.0).fold(entry, u64::min);
    let span_hi = callees
        .iter()
        .map(|c| c.0 + c.1)
        .fold(entry + size, u64::max);
    let (a, b) = (
        ((span_lo - text_addr) / 2) as usize,
        ((span_hi - text_addr) / 2) as usize,
    );
    let halfwords = halfwords[a..b.min(halfwords.len())].to_vec();
    Ok(Side {
        src: src_path.to_string(),
        func,
        base: span_lo,
        words: Vec::new(),
        halfwords,
        thumb_dsp,
        entry,
        size,
        elf: elf_path.to_string(),
        elf_sha256: format!("{:x}", Sha256::digest(bytes)),
        labels,
        callees,
        export: None,
        types: None,
        signed: false,
    })
}

/// The file part of a side spec, when it names an ELF file.
pub fn elf_path(spec: &str) -> Option<&str> {
    let path = spec.split(':').next()?;
    let mut magic = [0u8; 4];
    use std::io::Read;
    std::fs::File::open(path)
        .ok()?
        .read_exact(&mut magic)
        .ok()?;
    (magic == *b"\x7fELF").then_some(path)
}

fn num(s: &str) -> Result<u64, String> {
    let t = s.trim();
    match t.strip_prefix("0x") {
        Some(h) => u64::from_str_radix(h, 16),
        None => t.parse(),
    }
    .map_err(|_| format!("{s}: expected an address"))
}

/// Mixed lists are only as strong as their weakest component.
pub(crate) fn contains_range(spec: &str) -> bool {
    elf_path(spec)
        .and_then(|path| spec[path.len()..].strip_prefix(':'))
        .is_some_and(|items| {
            items.split(',').any(|item| {
                item.split_once(':')
                    .is_some_and(|(start, end)| num(start).is_ok() && num(end).is_ok())
            })
        })
}

/// Resolve a patch to one sized STT_FUNC. Never infer a larger proof domain
/// from the end of .text or from a nearby label. Check the same bytes are
/// being used for the input window, the symbol and the enclosing code.
pub(crate) fn enclosing_function(window: &Side) -> Result<Side, String> {
    use nocompiler_format::elf64::{Elf, SHF_EXECINSTR};
    let bytes = std::fs::read(&window.elf).map_err(|e| e.to_string())?;
    if format!("{:x}", Sha256::digest(&bytes)) != window.elf_sha256 {
        return Err("ELF changed during function lookup".into());
    }
    let elf = Elf::parse(&bytes).map_err(|e| e.to_string())?;
    let end = window
        .entry
        .checked_add(window.size)
        .ok_or("window overflow")?;
    let mut functions = elf.symbols.iter().filter(|s| {
        s.kind == 2
            && s.shndx != 0
            && s.size != 0
            && s.value < end
            && s.value
                .checked_add(s.size)
                .is_some_and(|hi| window.entry < hi)
            && elf
                .sections
                .get(usize::from(s.shndx))
                .is_some_and(|sec| sec.name == ".text" && sec.flags & SHF_EXECINSTR != 0)
    });
    let sym = functions
        .next()
        .ok_or("no sized function covers the patch window")?;
    let limit = sym.value + sym.size;
    if sym.name.is_empty() || sym.value > window.entry || limit < end || functions.next().is_some()
    {
        return Err("patch must lie inside one unambiguous function".into());
    }
    let mut side = read_side(
        &format!("{}:{}:{}", window.elf, sym.value, limit),
        &window.elf,
    )?;
    if side.elf_sha256 != window.elf_sha256 {
        return Err("ELF changed while reading enclosing function".into());
    }
    side.func = sym.name.clone();
    Ok(side)
}

/// A Thumb ELF spec containing only explicit numeric ranges.
pub(crate) fn are_thumb_ranges(spec: &str) -> bool {
    let Some(path) = elf_path(spec) else {
        return false;
    };
    let Some(items) = spec[path.len()..].strip_prefix(':') else {
        return false;
    };
    crate::equivalence::elf_machine(path) == Some(EM_ARM)
        && items.split(',').all(|range| {
            range.split_once(':').is_some_and(|(start, end)| {
                matches!((num(start), num(end)), (Ok(start), Ok(end)) if start < end)
            })
        })
}

/// A side read from a linked ELF file: the selected words as the code image, the function or region as
/// the domain. Returns `None` when `spec` does not name an ELF file.
pub fn elf_side(spec: &str) -> Option<Result<Side, String>> {
    let path = elf_path(spec)?.to_string();
    Some(read_side(spec, &path))
}

fn read_side(spec: &str, path: &str) -> Result<Side, String> {
    let rest: Vec<&str> = spec[path.len()..]
        .split(':')
        .filter(|s| !s.is_empty())
        .collect();
    let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    if bytes.get(4) == Some(&1) && bytes.get(18..20) == Some(&[40, 0]) {
        return read_thumb_side(spec, path, path, &bytes, &rest);
    }
    let e = nocompiler_format::elf64::Elf::parse(&bytes).map_err(|e| format!("{path}: {e}"))?;
    let kind = u16::from_le_bytes([bytes[16], bytes[17]]);
    if kind != 2 && kind != 3 {
        // ET_REL (an object: addresses not final), ET_CORE, …: no image to bind
        return Err(format!(
            "{path}: not an executable (ELF type {kind}; ET_EXEC or ET_DYN)"
        ));
    }
    if e.machine != EM_RISCV && e.machine != EM_AARCH64 {
        return Err(format!("{path}: not an RV64 or AArch64 ELF"));
    }
    // the RV64 step decodes 32-bit words only: compressed code would be read as other instructions
    if e.machine == EM_RISCV && e.flags & nocompiler_rv::EF_RISCV_RVC != 0 {
        return Err(format!(
            "{path}: built with the C extension (e_flags RVC); the RV64 relational step has no compressed instructions"
        ));
    }
    let text = e.section(".text");
    let (func, entry, size) = match rest.as_slice() {
        [f] => {
            let s = e
                .symbols
                .iter()
                .find(|s| s.name == *f && s.shndx != 0)
                .ok_or(format!(
                    "{f}: not a symbol of {path} (stripped? give START:END)"
                ))?;
            // without `.size`: up to the next symbol in `.text`, else the end of `.text`
            let text = text.ok_or_else(|| format!("{path}: no .text"))?;
            let end = text
                .addr
                .checked_add(text.size)
                .ok_or("text range overflow")?;
            let size = if s.size != 0 {
                s.size
            } else {
                e.symbols
                    .iter()
                    .filter(|t| {
                        t.shndx == s.shndx
                            && t.value > s.value
                            && !t.name.is_empty()
                            && !t.name.starts_with("__rl_")
                            && !t.name.starts_with('$')
                    })
                    .map(|t| t.value)
                    .min()
                    .unwrap_or(end)
                    .saturating_sub(s.value)
            };
            (f.to_string(), s.value, size)
        }
        [a, b] => {
            let (a, b) = (num(a)?, num(b)?);
            if b <= a {
                return Err(format!("{spec}: empty region"));
            }
            (format!("{a:#x}"), a, b - a)
        }
        _ => {
            return Err(format!(
                "{spec}: expected FILE.elf:FUNCTION or FILE.elf:START:END"
            ));
        }
    };
    let limit = entry.checked_add(size).ok_or("function range overflow")?;
    if entry % 4 != 0 || size % 4 != 0 {
        return Err(format!("{spec}: expected aligned 32-bit words"));
    }
    let len = usize::try_from(size).map_err(|_| "region too large")?;
    let data = if rest.len() == 2 && bytes[56..58] != [0, 0] {
        // Placed code can live in a new executable load without a section header.
        // Do not fall back to section contents for ambiguous or non-executable loads.
        e.executable_load_bytes(entry, len).ok_or_else(|| {
            format!("{spec}: range is not file-backed by a single executable PT_LOAD")
        })?
    } else {
        let text = text.ok_or_else(|| format!("{path}: no .text"))?;
        let offset = entry.checked_sub(text.addr).ok_or("region before .text")?;
        let start = usize::try_from(offset).map_err(|_| "text offset overflow")?;
        e.bytes(text)
            .get(start..)
            .and_then(|tail| tail.get(..len))
            .ok_or_else(|| format!("{spec}: region outside .text"))?
    };
    let mut labels = BTreeMap::new();
    for s in &e.symbols {
        if s.shndx != 0 && !s.name.is_empty() && s.value >= entry && s.value < limit {
            // a linked assembly side's `__rl_Lxxx` is its label `.Lxxx` (equivalence::side)
            let name = match s.name.strip_prefix("__rl_") {
                Some(r) => format!(".{r}"),
                None => s.name.clone(),
            };
            labels.entry(name).or_insert(s.value);
        }
    }
    // the code image is the region's words only: the domain is the region (an ELF side has no
    // callees), and the binding checks exactly these words against the file (a whole `.text`
    // of a large library would be a multi-megabyte literal in the module)
    let words = data
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect();
    Ok(Side {
        src: path.to_string(),
        func,
        base: entry,
        words,
        halfwords: Vec::new(),
        thumb_dsp: false,
        entry,
        size,
        elf: path.to_string(),
        elf_sha256: format!("{:x}", Sha256::digest(&bytes)),
        labels,
        callees: Vec::new(),
        export: None,
        types: None,
        signed: false,
    })
}

pub(crate) struct Image {
    pub(crate) path: String,
    pub(crate) sha256: String,
    pub(crate) machine: u16,
    pub(crate) exec: bool,
    pub(crate) base: u64,
}

fn image(s: &Side) -> Result<Image, String> {
    image_file(&s.elf, s.base)
}

pub(crate) fn image_file(file: &str, base: u64) -> Result<Image, String> {
    let bytes = std::fs::read(file).map_err(|e| format!("{file}: {e}"))?;
    if bytes.len() < 20 {
        return Err(format!("{file}: truncated"));
    }
    let path = std::fs::canonicalize(file)
        .map_err(|e| format!("{file}: {e}"))?
        .to_string_lossy()
        .into_owned();
    if path.contains('"') || path.contains('\\') {
        return Err(format!("{path}: unsupported character in the path"));
    }
    Ok(Image {
        path,
        sha256: format!("{:x}", Sha256::digest(&bytes)),
        machine: u16::from_le_bytes([bytes[18], bytes[19]]),
        exec: u16::from_le_bytes([bytes[16], bytes[17]]) == 2,
        base,
    })
}

/// The statement of `RelCheck.partial_equiv` in the module `prove` wrote.
fn partial_statement(module: &str) -> Option<String> {
    let start = module.find("theorem partial_equiv :")? + "theorem partial_equiv :".len();
    let len = module[start..].find(":=")?;
    Some(module[start..start + len].trim().to_string())
}

/// The level-2 section, inserted before the module's last `end RelCheck`.
fn section(
    l: &Image,
    r: &Image,
    equiv: &str,
    linux: bool,
    region: Option<(u64, u64)>,
    placed: Option<&Placed>,
) -> String {
    let a64 = l.machine == EM_AARCH64;
    let thumb = l.machine == EM_ARM;
    let d = "NoCompiler.Deployment";
    // the binding checks: `native_decide` by default, `decide +kernel` under kernel-only
    let dk = nocompiler_proof::axioms::decide_tactic();
    let bind_fn = if thumb { "thumbBind" } else { "rvBind" };
    let mut s = String::from("\n-- Level 2: the code images are what the ELF files deliver.\n");
    for (x, img) in [("L", l), ("R", r)] {
        s += &format!(
            "-- {x}: {} (sha256 {})\n\
             def bytes{x} : ByteArray := elf_file \"{}\"\n\
             def img{x} : {d}.ELF.Image.Image := ({d}.ELF.Image.parse bytes{x}).getD ({d}.ELF.Image.decode ByteArray.empty)\n\
             theorem parsed{x} : {d}.ELF.Image.parse bytes{x} = some img{x} := {d}.Replacement.InPlace.parse_getD (by {dk})\n\
             theorem bound{x} : {d}.Binding.{bind_fn} img{x} {:#x} code{x} = true := by {dk}\n",
            img.path, img.sha256, img.path, img.base
        );
    }
    let (mem, view, loaded) = if a64 {
        ("Arm64.Memory", "(ISA.AArch64.Rel.view m{x})", "LoadedA")
    } else if thumb {
        ("ISA.Armv7EM.Addr32 → Machine.Byte", "m{x}", "Loaded")
    } else {
        ("Word → Machine.Byte", "m{x}", "Loaded")
    };
    let mut hyps = String::new();
    let mut proofs = Vec::new();
    for x in ["L", "R"] {
        let v = view.replace("{x}", x);
        hyps += &format!("\n    (h{x} : {d}.Binding.Holds img{x} 0 {v})");
        if a64 {
            hyps += &format!(" (x{x} : {d}.Binding.HoldsExec img{x} 0 m{x})");
            proofs.push(format!(
                "{d}.Binding.a64Bind_loaded bound{x} h{x} x{x} (by decide)"
            ));
        } else if thumb {
            proofs.push(format!(
                "({d}.Binding.thumbBind_loaded bound{x} h{x} (by decide)).1"
            ));
        } else {
            proofs.push(format!(
                "({d}.Binding.rvBind_loaded bound{x} h{x} (by decide)).1"
            ));
        }
    }
    if let Some(p) = placed {
        s += &placed_section(p, equiv, &hyps, &proofs, dk);
        s += "\n#print axioms deployed_equiv\n";
        return s;
    }
    s += &format!(
        "\n/-- The equivalence of the code the two ELF files deliver: each file parses, its code image is\n    \
         in any memory that holds the file's executable bytes at their link-time addresses, and the\n    \
         two code images are equivalent. -/\n\
         theorem deployed_equiv (mL mR : {mem}){hyps} :\n    \
         {d}.ELF.Image.parse bytesL = some imgL ∧ {d}.ELF.Image.parse bytesR = some imgR ∧\n    \
         codeL.{loaded} mL ∧ codeR.{loaded} mR ∧\n    ({equiv}) :=\n  \
         ⟨parsedL, parsedR, {}, {}, partial_equiv⟩\n",
        proofs[0], proofs[1]
    );
    if linux {
        for x in ["L", "R"] {
            if a64 {
                s += &format!(
                    "def elf{x} : {d}.ELF.Elf := ({d}.ELF.parseElfWith {d}.Linux.AArch64.pageRules 183 bytes{x}).getD ⟨ByteArray.empty, {d}.ELF.linux4K, 0, 0, 0, 0, []⟩\n\
                     theorem linuxParsed{x} : {d}.ELF.parseElfWith {d}.Linux.AArch64.pageRules 183 bytes{x} = some elf{x} :=\n  {d}.Replacement.InPlace.eq_some_getD (by {dk})\n\
                     /-- `ET_EXEC` under the Linux loader model: no loader hypothesis. -/\n\
                     theorem linux_loaded{x} (input : {d}.Linux.RV64.Input) (layout : {d}.Linux.RV64.Layout) :\n    \
                     code{x}.LoadedA ({d}.Linux.AArch64.memory elf{x} input layout) :=\n  \
                     {d}.Binding.a64Linux_loaded (by {dk}) (by decide) input layout\n"
                );
            } else {
                s += &format!(
                    "def elf{x} : {d}.ELF.Elf := ({d}.ELF.parseElf 243 bytes{x}).getD ⟨ByteArray.empty, {d}.ELF.linux4K, 0, 0, 0, 0, []⟩\n\
                     theorem linuxParsed{x} : {d}.ELF.parseElf 243 bytes{x} = some elf{x} :=\n  {d}.Replacement.InPlace.eq_some_getD (by {dk})\n\
                     /-- `ET_EXEC` under the Linux loader model: no loader hypothesis. -/\n\
                     theorem linux_loaded{x} (input : {d}.Linux.RV64.Input) (layout : {d}.Linux.RV64.Layout) :\n    \
                     code{x}.Loaded ({d}.Linux.RV64.memory elf{x} input layout) :=\n  \
                     {d}.Binding.rvLinux_loaded (by {dk}) input layout\n"
                );
            }
        }
    }
    if let (true, Some((lo, hi))) = (linux, region) {
        s += &format!(
            "\n/-- In place: outside [{lo:#x}, {hi:#x}) the two files deliver the same bytes and page\n    \
             permissions, and they have the same entry and program header table. -/\n\
             theorem in_place : elfL.entry = elfR.entry ∧ elfL.phdr = elfR.phdr ∧ elfL.phnum = elfR.phnum ∧\n    \
             ∀ x : BitVec 64, {d}.Replacement.InPlace.inRegion {lo:#x} {hi:#x} x.toNat = false →\n      \
             elfL.byte x = elfR.byte x ∧ elfL.readable x = elfR.readable x ∧\n        \
             elfL.writable x = elfR.writable x ∧ elfL.executable x = elfR.executable x :=\n  \
             {d}.ELF.Elf.sameOutside_sound (by {dk})\n\
             #print axioms in_place\n"
        );
    }
    if let (false, Some((lo, hi))) = (linux, region) {
        // ET_DYN: the file images (what `Holds` reads), the loader not modelled
        s += &format!(
            "\n/-- In place: outside [{lo:#x}, {hi:#x}) the two files' images give the same byte and\n    \
             permissions at every link-time address, and they have the same ELF header and program\n    \
             headers. -/\n\
             theorem in_place : imgL.entry = imgR.entry ∧ imgL.phdrs = imgR.phdrs ∧\n    \
             ∀ a : Nat, {d}.Replacement.InPlace.inRegion {lo:#x} {hi:#x} a = false →\n      \
             imgL.byte a = imgR.byte a ∧ imgL.readable a = imgR.readable a ∧\n        \
             imgL.writable a = imgR.writable a ∧ imgL.executable a = imgR.executable a :=\n  \
             {d}.ELF.Image.Image.sameOutside_sound (by {dk})\n\
             #print axioms in_place\n"
        );
    }
    s += "\n#print axioms deployed_equiv\n";
    s
}

/// The level-2 theorems of a placed candidate (`placed::place`): out of place, the function entered
/// at the original entry is the jump image `codeJ` and the placed code (`PlacedEquiv`); in every
/// case the files agree outside the placement's zone (`Image.sameOutsideZ`).
fn placed_section(p: &Placed, equiv: &str, hyps: &str, proofs: &[String], dk: &str) -> String {
    let d = "NoCompiler.Deployment";
    let mut s = String::new();
    let (stmt, loaded, proof) = match p.jump {
        Some(j) => {
            let placed = equiv.replacen(
                "PartialEquiv codeL DL eL codeR DR eR",
                "PlacedEquiv codeL DL eL codeJ codeR DR",
                1,
            );
            s += &format!(
                "\n-- The entry jump of the out-of-place placement ({kind}: code at [{start:#x}, {end:#x})).\n\
                 def codeJ : Code := ⟨{e:#x}#64, #[{j:#010x}#32]⟩\n\
                 theorem boundJ : {d}.Binding.rvBind imgR {e:#x} codeJ = true := by {dk}\n\
                 theorem jump_ok : ISA.AArch64.Rel.jumpOk codeJ codeR DL DR eL eR = true := by {dk}\n\
                 /-- The function entered at the original entry: the jump, then the placed code. -/\n\
                 theorem placed_equiv : {placed} :=\n  ISA.AArch64.Rel.placedEquiv_of_jump partial_equiv jump_ok\n",
                kind = p.kind,
                start = p.start,
                end = p.end,
                e = p.entry,
            );
            (
                placed,
                "codeL.LoadedA mL ∧ codeJ.LoadedA mR ∧ codeR.LoadedA mR",
                format!(
                    "⟨parsedL, parsedR, {}, {d}.Binding.a64Bind_loaded boundJ hR xR (by decide), {}, placed_equiv⟩",
                    proofs[0], proofs[1]
                ),
            )
        }
        None => (
            equiv.to_string(),
            "codeL.LoadedA mL ∧ codeR.LoadedA mR",
            format!(
                "⟨parsedL, parsedR, {}, {}, partial_equiv⟩",
                proofs[0], proofs[1]
            ),
        ),
    };
    s += &format!(
        "\n/-- The equivalence of the code the two ELF files deliver: each file parses, its code is in\n    \
         any memory that holds the file's executable bytes at their link-time addresses, and the\n    \
         original function and its replacement (entered at the original entry) are equivalent. -/\n\
         theorem deployed_equiv (mL mR : Arm64.Memory){hyps} :\n    \
         {d}.ELF.Image.parse bytesL = some imgL ∧ {d}.ELF.Image.parse bytesR = some imgR ∧\n    \
         {loaded} ∧\n    ({stmt}) :=\n  {proof}\n"
    );
    let zone: Vec<String> = p
        .zone
        .iter()
        .map(|(a, b)| format!("({a:#x}, {b:#x})"))
        .collect();
    let k = p.note.map_or("none".to_string(), |k| format!("(some {k})"));
    s += &format!(
        "\n/-- The two files agree outside the placement's zone: the same ELF header and entry, the\n    \
         same program headers but for a PT_NOTE turned into a PT_LOAD inside the zone, the same byte\n    \
         and permissions at every link-time address outside the zone. -/\n\
         def zone : List (Nat × Nat) := [{}]\n\
         theorem outside_zone : imgL.entry = imgR.entry ∧\n    \
         ∀ a : Nat, {d}.ELF.Image.inZ zone a = false →\n      \
         imgL.byte a = imgR.byte a ∧ imgL.readable a = imgR.readable a ∧\n        \
         imgL.writable a = imgR.writable a ∧ imgL.executable a = imgR.executable a :=\n  \
         {d}.ELF.Image.Image.sameOutsideZ_sound (k := {k}) (by {dk})\n\
         #print axioms outside_zone\n",
        zone.join(", ")
    );
    s
}

fn insert(module: &str, section: &str, thumb: bool) -> Option<String> {
    let at = module.rfind("end RelCheck")?;
    let head = &module[..at];
    let imports = if thumb {
        "import NoCompiler.Deployment.Replacement.InPlace.L2\nimport NoCompiler.Deployment.Binding.Armv7EM\n"
    } else {
        "import NoCompiler.Deployment.Replacement.InPlace.L2\n"
    };
    Some(format!("{imports}{head}{section}{}", &module[at..]))
}

/// The axioms `#print axioms RelCheck.THEOREM` reported, from exactly one report (none or
/// several: `None`, which the callers treat as not established).
pub(crate) fn axioms(out: &str, theorem: &str) -> Option<Vec<String>> {
    let tag = format!("'RelCheck.{theorem}' depends on axioms:");
    let none = format!("'RelCheck.{theorem}' does not depend on any axioms");
    let mut found = out.match_indices(&tag).chain(out.match_indices(&none));
    let (at, hit) = found.next()?;
    if found.next().is_some() {
        return None;
    }
    if hit == none {
        return Some(vec![]);
    }
    // the list may span several lines (Lean wraps a long one): up to its closing bracket
    let list = out[at + tag.len()..].split_once('[')?.1.split_once(']')?.0;
    Some(
        list.split(',')
            .map(|a| a.trim().to_string())
            .filter(|a| !a.is_empty())
            .collect(),
    )
}

/// Evidence in the selected proof mode (docs/trust.md "Proof modes"): a report, and only the
/// axioms the mode accepts (kernel-only: the standard ones; native, the default: also the
/// compiler's). Never `sorryAx` or a user axiom.
pub(crate) fn kernel_axioms(axs: Option<&Vec<String>>) -> bool {
    mode_axioms(axs, nocompiler_proof::axioms::AxiomPolicy::configured())
}

fn mode_axioms(axs: Option<&Vec<String>>, policy: nocompiler_proof::axioms::AxiomPolicy) -> bool {
    axs.is_some_and(|a| policy.accepts(a))
}

/// A user-supplied certificate module may not change how the checking file elaborates (no
/// syntax, macro, elaborator, instance, alias or initializer: `nocompiler_proof::audit`).
fn lint_certificate(module: &str, trusted: &[&str]) -> Result<(), String> {
    let spec = nocompiler_proof::audit::AuditSpec {
        imports: vec![module.to_owned()],
        trusted: trusted.iter().map(|m| (*m).to_owned()).collect(),
        untrusted: vec![module.to_owned()],
        theorem: None,
        expected: None,
    };
    nocompiler_proof::audit::run_audit(
        &equivalence::lean_dir(),
        &spec,
        nocompiler_proof::axioms::AxiomPolicy::Kernel,
    )
    .verdict
    .map(|_| ())
    .map_err(|e| format!("proof audit failed: {e}"))
}

/// Check the certified Cortex-M firmware pair against the supplied raw ELF files.
pub(crate) fn verify_thumb_l4(
    left: &str,
    right: &str,
    module: Option<&str>,
    keep: Option<&str>,
) -> (Map<String, Value>, u8) {
    use std::{fs, path::Path};

    let mut result = Map::new();
    let fail = |mut result: Map<String, Value>, status: &str, error: String, code| {
        result.insert("status".into(), json!(status));
        result.insert("error".into(), json!(error));
        (result, code)
    };
    if let Some(module) = module
        && !module.split('.').all(|part| {
            let mut chars = part.chars();
            chars
                .next()
                .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
                && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
        })
    {
        return fail(
            result,
            "invalid-input",
            "invalid Lean module name".into(),
            3,
        );
    }
    let read = |path: &str| {
        let bytes = fs::read(path).map_err(|err| format!("{path}: {err}"))?;
        if !bytes.starts_with(b"\x7fELF\x01\x01")
            || u16_le(&bytes, 16) != Some(2)
            || u16_le(&bytes, 18) != Some(EM_ARM)
        {
            return Err(format!("{path}: expected a little-endian ARM ET_EXEC"));
        }
        Ok(bytes)
    };
    let (left_bytes, right_bytes) = match (read(left), read(right)) {
        (Ok(left), Ok(right)) => (left, right),
        (Err(err), _) | (_, Err(err)) => return fail(result, "invalid-input", err, 3),
    };
    let parent = keep.map(Path::new);
    if let Some(parent) = parent
        && let Err(err) = fs::create_dir_all(parent)
    {
        return fail(result, "tool-error", err.to_string(), 6);
    }
    let dir = match lean_runtime::workspace("verify-thumb-l4-", parent) {
        Ok(dir) => dir.keep(),
        Err(err) => return fail(result, "tool-error", err.to_string(), 6),
    };
    let proof = dir.join("Deployed.lean");
    let source = match module {
        Some(module) => {
            include_str!("image/thumb-certificate-l4.lean.in").replace("CERTIFICATE_MODULE", module)
        }
        None => include_str!("image/thumb-verify-l4.lean.in").to_string(),
    };
    let write = || -> std::io::Result<()> {
        fs::write(dir.join("left.elf"), &left_bytes)?;
        fs::write(dir.join("right.elf"), &right_bytes)?;
        fs::write(&proof, source)
    };
    if let Err(err) = write() {
        return fail(result, "tool-error", err.to_string(), 6);
    }
    result.insert("module".into(), json!(proof));
    if let Some(module) = module
        && let Err(e) = lint_certificate(
            module,
            &[
                "NoCompiler.Deployment.Replacement.InPlace.L2",
                "NoCompiler.Deployment.BareMetal.Armv7EM.Replacement",
            ],
        )
    {
        result.insert("reason".into(), json!("audit-failed"));
        return fail(result, "not-established", e, 1);
    }
    let run = lean_runtime::run(
        &equivalence::lean_dir(),
        &proof,
        Mode::Env,
        Limits {
            wall_secs: Some(3600),
            memory: Some("8G"),
            ..Limits::default()
        },
    );
    if !run.success() {
        let (status, code) = if run.completion == lean_runtime::Completion::Failed {
            ("not-established", 1)
        } else {
            ("tool-error", 6)
        };
        return fail(result, status, run.diagnostic().into(), code);
    }
    let Some(used) = axioms(&run.out, "deployed_l4") else {
        return fail(
            result,
            "not-established",
            "missing L4 axiom report".into(),
            1,
        );
    };
    result.insert("axioms".into(), json!(used));
    if !kernel_axioms(Some(&used)) {
        result.insert("reason".into(), json!("audit-failed"));
        return fail(
            result,
            "not-established",
            "axioms not accepted by the proof mode".into(),
            1,
        );
    }
    for (path, bytes) in [(left, &left_bytes), (right, &right_bytes)] {
        if !fs::read(path).is_ok_and(|current| &current == bytes) {
            return fail(
                result,
                "tool-error",
                format!("{path} changed during verification"),
                6,
            );
        }
    }
    result.insert("status".into(), json!("verified-l4"));
    result.insert("target".into(), json!("thumb"));
    result.insert("theorem".into(), json!("RelCheck.deployed_l4"));
    if module.is_some() {
        result.insert("binding".into(), json!("RelCheck.certificate"));
        result.insert(
            "hypotheses".into(),
            json!(["leftReady", "rightReady", "entries", "retR", "pre"]),
        );
    } else {
        result.insert("binding".into(), json!("RelCheck.firmware_inputs"));
    }
    result.insert(
        "images".into(),
        json!({
            "left": {"path": left, "sha256": format!("{:x}", Sha256::digest(&left_bytes))},
            "right": {"path": right, "sha256": format!("{:x}", Sha256::digest(&right_bytes))}
        }),
    );
    (result, 0)
}

/// What the level-1 proof of the two functions takes from the command line (`--infer`, `--cert`
/// at the files' addresses, `--lemmas`, `--strategy`).
#[derive(Default)]
pub struct Level1 {
    pub outs: Option<String>,
    pub infer: String,
    pub cert: Option<String>,
    pub lemmas: Option<String>,
    pub strategy: equivalence::Strategy,
    /// `--goal-secs`, `--goal-rounds`: the path checker's goals to export for hand proofs.
    pub goal_secs: Option<u64>,
    pub goal_rounds: u32,
}

/// `nocompiler equiv prove LEFT.elf RIGHT.elf --function …`: the JSON verdict and the exit code.
pub fn verify(
    left: &str,
    right: &str,
    keep: Option<&str>,
    in_place: bool,
    l1: &Level1,
    placed: Option<&Placed>,
) -> (Map<String, Value>, u8) {
    let mut res = Map::new();
    let fail = |mut res: Map<String, Value>, status: &str, error: String, code: u8| {
        res.insert("status".into(), json!(status));
        res.insert("error".into(), json!(error));
        (res, code)
    };
    // placed: the right side's code is the linked candidate's (its labels), its image the
    // patched file's
    let right = placed.map_or(right, |p| p.cand_spec.as_str());
    let sides = match (read_spec(left), read_spec(right)) {
        (Ok(l), Ok(r)) => (l, r),
        (Err(e), _) | (_, Err(e)) => return fail(res, "invalid-input", e, 3),
    };
    let r_image = match placed {
        Some(p) => image_file(&p.patched, p.start),
        None => image(&sides.1),
    };
    let (l, r) = match (image(&sides.0), r_image) {
        (Ok(l), Ok(r)) => (l, r),
        (Err(e), _) | (_, Err(e)) => return fail(res, "invalid-input", e, 3),
    };
    if l.machine != r.machine {
        return fail(
            res,
            "invalid-input",
            "the two files are for different machines".into(),
            3,
        );
    }
    let region = if in_place && placed.is_none() {
        // ELF32 Thumb-2 (EM_ARM) firmware is compared on its file images (`Image.sameOutside`),
        // as ET_DYN: there is no Linux loader model for it
        if l.exec != r.exec {
            return fail(
                res,
                "invalid-input",
                "--in-place needs two ET_EXEC files (RV64/AArch64: the Linux loader model; Thumb-2: \
                 their file images) or two ET_DYN files (their file images)"
                    .into(),
                3,
            );
        }
        if sides.0.entry != sides.1.entry {
            return fail(
                res,
                "invalid-input",
                format!(
                    "--in-place: the functions start at different addresses ({:#x}, {:#x})",
                    sides.0.entry, sides.1.entry
                ),
                3,
            );
        }
        let hi = (sides.0.entry + sides.0.size).max(sides.1.entry + sides.1.size);
        Some((sides.0.entry, hi))
    } else {
        None
    };
    let dir = match keep {
        Some(k) => std::path::PathBuf::from(k),
        None => match lean_runtime::workspace("verify-elf-", None) {
            Ok(w) => w.keep(),
            Err(e) => return fail(res, "tool-error", format!("proof workspace: {e}"), 6),
        },
    };
    // level 1 in the selected proof mode
    let o = equivalence::Opts {
        left: left.into(),
        right: right.into(),
        mode: equivalence::VerificationMode::Prove,
        keep: Some(dir.to_string_lossy().into_owned()),
        outs: l1.outs.clone().or_else(|| {
            Some(
                match l.machine {
                    EM_AARCH64 => "x0",
                    EM_ARM => "r0",
                    _ => "a0",
                }
                .into(),
            )
        }),
        kernel: nocompiler_proof::axioms::kernel_only(),
        infer: l1.infer.clone(),
        cert: l1.cert.clone(),
        lemmas: l1.lemmas.clone(),
        strategy: l1.strategy,
        goal_secs: l1.goal_secs,
        goal_rounds: l1.goal_rounds,
        ..Default::default()
    };
    let (l1, code) = match equivalence::prove(&o) {
        Ok(x) => x,
        Err(e) => return fail(res, "tool-error", e, 6),
    };
    res.insert("level1".into(), Value::Object(l1.clone()));
    let field = |k: &str| l1.get(k).and_then(Value::as_str);
    if code != 0
        || field("verdict") != Some("accept")
        || field("mode") != Some(if o.kernel { "kernel" } else { "native" })
        || !matches!(field("proof"), Some("partial" | "total"))
    {
        return fail(
            res,
            "not-established",
            "no level-1 equivalence theorem".into(),
            1,
        );
    }
    let Some(module_path) = l1.get("module").and_then(Value::as_str) else {
        return fail(res, "tool-error", "no Stage2 module".into(), 6);
    };
    let module = match std::fs::read_to_string(module_path) {
        Ok(m) => m,
        Err(e) => return fail(res, "tool-error", format!("{module_path}: {e}"), 6),
    };
    let Some(equiv) = partial_statement(&module) else {
        return fail(
            res,
            "tool-error",
            "no partial_equiv in the Stage2 module".into(),
            6,
        );
    };
    let thumb = l.machine == EM_ARM;
    let linux = l.exec && r.exec && !thumb && placed.is_none();
    if placed.is_some() && !equiv.contains("PartialEquiv codeL DL eL codeR DR eR") {
        return fail(
            res,
            "tool-error",
            format!("the level-1 statement is not an AArch64 PartialEquiv: {equiv}"),
            6,
        );
    }
    let out = dir.join("Deployed.lean");
    let run_with = |linux: bool| {
        let text = insert(
            &module,
            &section(&l, &r, &equiv, linux, region, placed),
            thumb,
        )
        .unwrap_or_default();
        std::fs::write(&out, text).map_err(|e| e.to_string())?;
        // a Stage 2 in modules (`prove_split`) imports them from its directory
        let extra = lean_runtime::Extra {
            lean_path: dir
                .join("RelSHead.olean")
                .is_file()
                .then(|| dir.to_path_buf())
                .or_else(|| {
                    module
                        .lines()
                        .any(|l| l.trim() == "import NcCheck.Proof")
                        .then(|| dir.join("hand"))
                }),
            ..Default::default()
        };
        // the module re-checks the Stage 2 theorem: with native proofs, `lake lean` (the
        // imports' compiled code loaded, as Stage 2), not `lake env lean` (the checker interpreted)
        let run = lean_runtime::run_with(
            &equivalence::lean_dir(),
            &out,
            if o.kernel { Mode::Env } else { Mode::Build },
            Limits {
                wall_secs: Some(3600),
                memory: Some("8G"),
                ..Limits::default()
            },
            &extra,
        );
        Ok::<_, String>(run)
    };
    let mut run = match run_with(linux) {
        Ok(r) => r,
        Err(e) => return fail(res, "tool-error", e, 6),
    };
    let mut linux_model = linux;
    if linux && region.is_none() && !(run.success() && equivalence::errors(&run.out).is_empty()) {
        // the Linux model's parser rejects the file: state the binding under `Holds` only (the
        // attempt is kept next to the module, its first error in the verdict)
        linux_model = false;
        let _ = std::fs::copy(&out, dir.join("DeployedLinux.lean"));
        let errs = equivalence::errors(&run.out);
        res.insert(
            "linux_error".into(),
            json!(
                errs.first()
                    .cloned()
                    .unwrap_or_else(|| equivalence::lean_diagnostic(&run.out).to_string())
            ),
        );
        run = match run_with(false) {
            Ok(r) => r,
            Err(e) => return fail(res, "tool-error", e, 6),
        };
    }
    res.insert("module".into(), json!(out));
    if !run.success() || !equivalence::errors(&run.out).is_empty() {
        let errs = equivalence::errors(&run.out);
        let detail = errs
            .first()
            .cloned()
            .unwrap_or_else(|| equivalence::lean_diagnostic(&run.out).to_string());
        if let Some((lo, hi)) = region
            && run.out.contains("sameOutside")
            && run.out.contains("is false")
        {
            return fail(
                res,
                "not-established",
                format!(
                    "not in place: the files differ outside [{lo:#x}, {hi:#x}) (bytes, page \
                     permissions, entry, program headers or segments; sameOutside is false)"
                ),
                1,
            );
        }
        return fail(
            res,
            "not-established",
            format!("the code images are not bound to the files: {detail}"),
            1,
        );
    }
    let axs = axioms(&run.out, "deployed_equiv");
    if !kernel_axioms(axs.as_ref())
        || (region.is_some() && !kernel_axioms(axioms(&run.out, "in_place").as_ref()))
        || (placed.is_some() && !kernel_axioms(axioms(&run.out, "outside_zone").as_ref()))
    {
        res.insert("axioms".into(), json!(axs));
        return fail(
            res,
            "not-established",
            "axioms not accepted by the proof mode, or no axiom report".into(),
            1,
        );
    }
    // the files must still be the ones whose bytes the theorem embeds
    for (file, img) in [
        (sides.0.elf.as_str(), &l),
        (
            placed.map_or(sides.1.elf.as_str(), |p| p.patched.as_str()),
            &r,
        ),
    ] {
        match image_file(file, img.base) {
            Ok(now) if now.sha256 == img.sha256 => {}
            _ => {
                return fail(
                    res,
                    "tool-error",
                    format!("{} changed during verification", img.path),
                    6,
                );
            }
        }
    }
    if let Some(p) = placed {
        res.insert("placement".into(), p.report.clone());
        res.insert(
            "outside_zone".into(),
            json!({
                "theorem": "RelCheck.outside_zone",
                "zone": p.zone.iter().map(|(a, b)| [format!("{a:#x}"), format!("{b:#x}")]).collect::<Vec<_>>(),
                "what": "outside the zone the two files' images (link-time addresses) have the same bytes and permissions, the same ELF header and entry, and the same program headers but for the PT_NOTE turned into the new segment's PT_LOAD",
            }),
        );
        if p.jump.is_some() {
            res.insert(
                "function".into(),
                json!({
                    "theorem": "RelCheck.placed_equiv",
                    "what": "the original function and the patched file's code entered at the original entry (the jump, then the placed code: two ranges) are equivalent",
                }),
            );
        }
    }
    res.insert("status".into(), json!("verified-l2"));
    res.insert("theorem".into(), json!("RelCheck.deployed_equiv"));
    res.insert("axioms".into(), json!(axs.unwrap_or_default()));
    res.insert(
        "target".into(),
        json!(if l.machine == EM_AARCH64 {
            "aarch64"
        } else if l.machine == EM_ARM {
            "thumb"
        } else {
            "riscv64"
        }),
    );
    let kind = |i: &Image| if i.exec { "ET_EXEC" } else { "ET_DYN" };
    res.insert(
        "images".into(),
        json!({
            "left": {"path": l.path, "sha256": l.sha256, "type": kind(&l), "text": l.base},
            "right": {"path": r.path, "sha256": r.sha256, "type": kind(&r), "text": r.base},
        }),
    );
    let mut hyps = vec![json!({"name": "hL", "category": "l2-relocation",
        "what": "the left file's executable bytes are in memory at their link-time addresses"})];
    hyps.push(json!({"name": "hR", "category": "l2-relocation",
        "what": "the right file's executable bytes are in memory at their link-time addresses"}));
    if l.machine == EM_AARCH64 {
        hyps.push(json!({"name": "xL", "category": "l2-relocation", "what": "… and executable"}));
        hyps.push(json!({"name": "xR", "category": "l2-relocation", "what": "… and executable"}));
    }
    res.insert("hypotheses".into(), Value::Array(hyps));
    if let Some((lo, hi)) = region {
        res.insert(
            "in_place".into(),
            json!({
                "theorem": "RelCheck.in_place",
                "region": [format!("{lo:#x}"), format!("{hi:#x}")],
                "what": if linux {
                    "outside the region the two files deliver the same bytes and page permissions, entry and program headers"
                } else if thumb {
                    "outside the region the two firmware images (ELF32, link-time addresses) have the same bytes and permissions, ELF header and program headers"
                } else {
                    "outside the region the two files' images (ET_DYN: link-time addresses) have the same bytes and permissions, ELF header and program headers"
                },
            }),
        );
    }
    res.insert(
        "linux_model".into(),
        json!(if linux_model {
            "RelCheck.linux_loadedL, RelCheck.linux_loadedR: ET_EXEC under the Linux loader model, no hypothesis"
        } else if linux {
            "not established: the Linux model's parser rejects a file"
        } else if thumb {
            "not applicable: Thumb-2 firmware (no OS loader; the binding assumption stays a hypothesis)"
        } else {
            "not applicable: ET_DYN (the relocation assumption stays a hypothesis)"
        }),
    );
    (res, 0)
}

pub(crate) fn read_spec(spec: &str) -> Result<Side, String> {
    elf_side(spec).unwrap_or_else(|| Err(format!("{spec}: not an ELF file")))
}

/// Whether `verify` should take the level-2 path: both sides name ELF files.
pub fn is_elf_pair(left: &str, right: &str) -> bool {
    elf_path(left).is_some() && elf_path(right).is_some()
}

/// Bind a compiled AArch64 replacement certificate to the two exact input files.
pub(crate) fn verify_a64_l4(
    left: &str,
    right: &str,
    module: &str,
    keep: Option<&str>,
) -> (Map<String, Value>, u8) {
    use std::{fs, path::Path};

    let mut result = Map::new();
    let fail = |mut result: Map<String, Value>, status: &str, error: String, code| {
        result.insert("status".into(), json!(status));
        result.insert("error".into(), json!(error));
        (result, code)
    };
    if !module.split('.').all(|part| {
        let mut chars = part.chars();
        chars
            .next()
            .is_some_and(|first| first.is_ascii_alphabetic() || first == '_')
            && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
    }) {
        return fail(
            result,
            "invalid-input",
            "invalid Lean module name".into(),
            3,
        );
    }
    let read_elf = |path: &str| {
        let bytes = fs::read(path).map_err(|err| format!("{path}: {err}"))?;
        if !bytes.starts_with(b"\x7fELF\x02\x01")
            || u16_le(&bytes, 16) != Some(2)
            || u16_le(&bytes, 18) != Some(EM_AARCH64)
        {
            return Err(format!("{path}: expected a little-endian AArch64 ET_EXEC"));
        }
        Ok(bytes)
    };
    let (left_bytes, right_bytes) = match (read_elf(left), read_elf(right)) {
        (Ok(l), Ok(r)) => (l, r),
        (Err(err), _) | (_, Err(err)) => return fail(result, "invalid-input", err, 3),
    };
    let parent = keep.map(Path::new);
    if let Some(parent) = parent {
        if let Err(err) = fs::create_dir_all(parent) {
            return fail(result, "tool-error", err.to_string(), 6);
        }
    }
    let dir = match lean_runtime::workspace("verify-a64-l4-", parent) {
        Ok(dir) => dir.keep(),
        Err(err) => return fail(result, "tool-error", err.to_string(), 6),
    };
    let proof = dir.join("Deployed.lean");
    let source = format!(
        r#"import NoCompiler.Deployment.Replacement.InPlace.L2
import NoCompiler.Deployment.Linux.AArch64.Replacement
import {module}

set_option maxRecDepth 100000
namespace RelCheck
def certificate : NoCompiler.Deployment.Linux.AArch64.ReplacementCertificate
    (elf_file "left.elf") (elf_file "right.elf") := {module}.certificate
theorem deployed_l4 : certificate.Result := certificate.sound
theorem deployed_candidate_hw : certificate.HardwareResult := certificate.hardware
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [`RelCheck.deployed_l4, `RelCheck.deployed_candidate_hw] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "nonstandard axiom in deployment proof: {{axiomName}}"
#print axioms deployed_l4
#print axioms deployed_candidate_hw
end RelCheck
"#
    );
    let write = || -> std::io::Result<()> {
        fs::write(dir.join("left.elf"), &left_bytes)?;
        fs::write(dir.join("right.elf"), &right_bytes)?;
        fs::write(&proof, source)
    };
    if let Err(err) = write() {
        return fail(result, "tool-error", err.to_string(), 6);
    }
    result.insert("module".into(), json!(proof));
    if let Err(e) = lint_certificate(
        module,
        &[
            "NoCompiler.Deployment.Replacement.InPlace.L2",
            "NoCompiler.Deployment.Linux.AArch64.Replacement",
        ],
    ) {
        result.insert("reason".into(), json!("audit-failed"));
        return fail(result, "not-established", e, 1);
    }
    let run = lean_runtime::run(
        &equivalence::lean_dir(),
        &proof,
        Mode::Env,
        Limits {
            wall_secs: Some(3600),
            memory: Some("8G"),
            ..Limits::default()
        },
    );
    if !run.success() {
        let (status, code) = if run.completion == lean_runtime::Completion::Failed {
            ("not-established", 1)
        } else {
            ("tool-error", 6)
        };
        return fail(result, status, run.diagnostic().into(), code);
    }
    let Some(used) = axioms(&run.out, "deployed_l4") else {
        return fail(
            result,
            "not-established",
            "missing L4 axiom report".into(),
            1,
        );
    };
    let Some(hardware_used) = axioms(&run.out, "deployed_candidate_hw") else {
        return fail(
            result,
            "not-established",
            "missing hardware axiom report".into(),
            1,
        );
    };
    if !kernel_axioms(Some(&used)) || !kernel_axioms(Some(&hardware_used)) {
        return fail(
            result,
            "not-established",
            "axioms not accepted by the proof mode".into(),
            1,
        );
    }
    for (path, expected) in [(left, &left_bytes), (right, &right_bytes)] {
        if !fs::read(path).is_ok_and(|now| &now == expected) {
            return fail(
                result,
                "tool-error",
                format!("{path} changed during verification"),
                6,
            );
        }
    }
    result.insert("status".into(), json!("verified-l4"));
    result.insert("target".into(), json!("aarch64"));
    result.insert("theorem".into(), json!("RelCheck.deployed_l4"));
    result.insert("axioms".into(), json!(used));
    result.insert(
        "images".into(),
        json!({
            "left": {"path": left, "sha256": format!("{:x}", Sha256::digest(&left_bytes))},
            "right": {"path": right, "sha256": format!("{:x}", Sha256::digest(&right_bytes))},
        }),
    );
    result.insert(
        "hardware".into(),
        json!({
            "theorem": "RelCheck.deployed_candidate_hw",
            "axioms": hardware_used,
            "hypotheses": [
                {"name": "legal", "category": "environment"},
                {"name": "handler", "category": "environment"},
                {"name": "pre", "category": "input-precondition"},
                {"name": "mapped", "category": "deployment"},
                {"name": "protectCode", "category": "deployment"}
            ]
        }),
    );
    let hypotheses: Vec<_> = ["coupled", "aux", "legalL", "legalR"]
        .into_iter()
        .map(|name| json!({"name": name, "category": "environment"}))
        .collect();
    result.insert("hypotheses".into(), json!(hypotheses));
    (result, 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn thumb_dsp_encodings_choose_the_dsp_profile() {
        let dsp = |h0: u16, h1: u16| has_thumb_dsp(&[h0, h1], 0, 2);
        // pkhbt, pkhtb, sxtab16 (ror #0 / #8), sxtb16, uxtb16, sxtab, uxtah, sadd16, uadd8
        for (h0, h1) in [
            (0xeac3, 0x4c03),
            (0xeac7, 0x4e25),
            (0xfa2c, 0xf784),
            (0xfa2c, 0xf796),
            (0xfa2f, 0xf182),
            (0xfa3f, 0xf182),
            (0xfa41, 0xf082),
            (0xfa11, 0xf082),
            (0xfa91, 0xf002),
            (0xfa81, 0xf042),
            (0xfbc0, 0xcec1), // smlald
            (0xfbc0, 0xced1), // smlaldx
        ] {
            assert!(dsp(h0, h1), "{h0:04x} {h1:04x}");
        }
        // base ARMv7-M: sxtb.w, uxth.w ror #8, and.w, orr.w lsl #16, lsl.w (register)
        for (h0, h1) in [
            (0xfa4f, 0xf081),
            (0xfa1f, 0xf091),
            (0xea01, 0x0002),
            (0xea41, 0x4002),
            (0xfa01, 0xf002),
            (0xfbc0, 0xce01), // smlal
        ] {
            assert!(!dsp(h0, h1), "{h0:04x} {h1:04x}");
        }
    }

    #[test]
    fn statement_and_insert() {
        let m =
            "import X\nnamespace RelCheck\ntheorem partial_equiv : A\n    B := foo\nend RelCheck\n";
        assert_eq!(partial_statement(m).unwrap(), "A\n    B");
        let out = insert(m, "SECTION\n", false).unwrap();
        assert!(out.starts_with("import NoCompiler.Deployment.Replacement.InPlace.L2\nimport X"));
        assert!(out.ends_with("SECTION\nend RelCheck\n"));
    }

    #[test]
    fn axiom_line() {
        let out = "info: x.lean:1:0: 'RelCheck.deployed_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]";
        assert_eq!(
            axioms(out, "deployed_equiv").unwrap(),
            vec!["propext", "Classical.choice", "Quot.sound"]
        );
        assert!(axioms("nothing", "deployed_equiv").is_none());
        assert!(kernel_axioms(axioms(out, "deployed_equiv").as_ref()));
        // missing report: not established
        assert!(!kernel_axioms(None));
        // two reports (one could be printed by an imported module): fail closed
        assert!(axioms(&format!("{out}\n{out}"), "deployed_equiv").is_none());
        // sorry, a custom axiom, a native axiom: rejected in kernel mode; native mode refuses
        // only the first two
        use nocompiler_proof::axioms::{AxiomPolicy, NATIVE_KINDS};
        for bad in ["sorryAx", "Cert.myAxiom", "Lean.ofReduceBool"] {
            let o = format!("'RelCheck.deployed_l4' depends on axioms: [propext, {bad}]");
            let axs = axioms(&o, "deployed_l4");
            assert!(!mode_axioms(axs.as_ref(), AxiomPolicy::Kernel), "{bad}");
            let native = mode_axioms(axs.as_ref(), AxiomPolicy::Native(&NATIVE_KINDS));
            assert_eq!(native, bad == "Lean.ofReduceBool", "{bad}");
        }
        let none = "'RelCheck.deployed_l4' does not depend on any axioms";
        assert_eq!(axioms(none, "deployed_l4"), Some(vec![]));
        // another theorem's report does not count
        assert!(axioms(out, "deployed_l4").is_none());
    }

    #[test]
    fn explicit_range_in_sectionless_executable_load() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("placed.so");
        let mut image = [0u8; 124];
        image[..6].copy_from_slice(b"\x7fELF\x02\x01");
        image[16] = 3;
        image[18] = EM_AARCH64 as u8;
        image[32] = 64;
        image[54] = 56;
        image[56] = 1;
        image[64] = 1;
        image[68] = 5;
        image[72] = 120;
        image[80..88].copy_from_slice(&0x1000u64.to_le_bytes());
        image[96] = 4;
        image[104] = 8;
        image[120..].copy_from_slice(&0xd65f03c0u32.to_le_bytes());
        std::fs::write(&file, image).unwrap();
        let read = |range: &str| {
            read_side(
                &format!("{}:{range}", file.display()),
                file.to_str().unwrap(),
            )
        };
        assert_eq!(read("0x1000:0x1004").unwrap().words, [0xd65f03c0]);
        assert!(read("0x1000:0x1008").is_err());
        assert!(read("0x1001:0x1004").is_err());
        image[68] = 4;
        std::fs::write(&file, image).unwrap();
        assert!(read("0x1000:0x1004").is_err());
    }

    #[test]
    fn not_elf() {
        assert!(elf_path("Cargo.toml:f").is_none());
        assert!(num("0x10").unwrap() == 16 && num("12").unwrap() == 12 && num("x").is_err());
    }
}

#[cfg(test)]
mod axiom_report_tests {
    use super::axioms;

    #[test]
    fn a_wrapped_list_is_read_whole() {
        let out = "info: Deployed.lean:9:0: 'RelCheck.deployed_equiv' depends on axioms: [propext,\n  Classical.choice,\n  sorryAx,\n  Quot.sound]\n";
        assert_eq!(
            axioms(out, "deployed_equiv").unwrap(),
            vec!["propext", "Classical.choice", "sorryAx", "Quot.sound"]
        );
        let one = "'RelCheck.in_place' depends on axioms: [propext, Quot.sound]";
        assert_eq!(
            axioms(one, "in_place").unwrap(),
            vec!["propext", "Quot.sound"]
        );
        assert_eq!(
            axioms("'RelCheck.x' does not depend on any axioms", "x").unwrap(),
            Vec::<String>::new()
        );
        assert!(axioms("'RelCheck.x' depends on axioms: [propext", "x").is_none());
        assert!(axioms(&format!("{one}\n{one}"), "in_place").is_none());
    }
}
