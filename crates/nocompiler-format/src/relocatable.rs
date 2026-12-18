//! Raw little-endian ELF relocatable functions. No relocations are applied here.
use std::ops::Range;

use crate::archive;

/// Supported object ABIs. RV64 functions may contain RVC.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Isa {
    /// 64-bit RISC-V, optionally with RVC.
    Rv64,
    /// 64-bit Arm.
    AArch64,
    /// 32-bit Thumb/Thumb-2.
    Thumb,
}

impl Isa {
    /// Minimum instruction alignment in bytes.
    pub fn alignment(self) -> usize {
        match self {
            Self::AArch64 => 4,
            Self::Rv64 | Self::Thumb => 2,
        }
    }

    /// Clang target triple for bare-metal assembly.
    pub fn triple(self) -> &'static str {
        match self {
            Self::Rv64 => "riscv64-unknown-elf",
            Self::AArch64 => "aarch64-none-elf",
            Self::Thumb => "thumbv7em-none-eabi",
        }
    }
}

#[derive(Clone, Debug)]
struct Section {
    kind: u32,
    flags: u64,
    file: Range<usize>,
    address: u64,
    index: usize,
    link: usize,
    info: usize,
    stride: usize,
    align: u64,
}

/// An ELF relocation. The offset is relative to the affected input section.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Relocation {
    /// Offset within the input section.
    pub offset: u64,
    /// Architecture-specific ELF relocation number.
    pub kind: u32,
    /// Referenced symbol-table index.
    pub symbol: u64,
    /// ELF section index of the relocation's symbol table.
    pub symbol_table: usize,
    /// The explicit addend of a RELA entry.
    pub addend: Option<i64>,
}

/// A defined executable function and the exact file bytes that form its body.
#[derive(Clone, Debug)]
pub struct Function<'a> {
    /// The defining symbol name.
    pub name: &'a str,
    /// Index of the executable input section.
    pub section: usize,
    /// Offset within the input section.
    pub offset: u64,
    /// Alignment requested by the ELF input section.
    pub section_align: u64,
    /// Function range within the object file.
    pub file: Range<usize>,
    /// Raw function bytes before linking.
    pub bytes: &'a [u8],
    /// All relocations of the containing section, including those outside the function.
    pub relocations: Vec<Relocation>,
}

/// A defined Thumb function symbol from an object or a linked image.
#[derive(Clone, Copy, Debug)]
pub struct ThumbSymbol<'a> {
    /// ELF symbol name.
    pub name: &'a str,
    /// Symbol value after clearing the Thumb-mode bit.
    pub address: u32,
    /// Symbol size in bytes.
    pub size: u32,
    /// Index of the defining section.
    pub section: usize,
}

struct FunctionSymbol<'a> {
    name: &'a str,
    value: u64,
    size: u64,
    section: usize,
}

/// A linked little-endian ARM ELF32 executable.
pub struct LinkedThumb<'a>(Object<'a>);

impl<'a> LinkedThumb<'a> {
    /// Parse an ARM ELF32 executable.
    pub fn parse(data: &'a [u8]) -> Result<Self, String> {
        Object::parse_kind(data, 2).map(Self)
    }

    /// List defined Thumb function symbols.
    pub fn functions(&self) -> Result<Vec<ThumbSymbol<'a>>, String> {
        self.0.thumb_symbols()
    }

    /// Validate a linked code range and return its file offsets.
    pub fn code_range(
        &self,
        section: usize,
        address: u32,
        length: u32,
    ) -> Result<Range<usize>, String> {
        self.0.thumb_code_range(section, address, length)
    }
}

/// An ELF relocatable object that borrows its input bytes.
pub struct Object<'a> {
    data: &'a [u8],
    /// Decoded ISA.
    pub isa: Isa,
    /// ELF flags, including the RISC-V compressed-instruction flag.
    pub flags: u32,
    wide: bool,
    headers: Range<usize>,
    sections: Vec<Section>,
}

fn read<const N: usize>(d: &[u8], at: usize) -> Result<[u8; N], String> {
    let end = at.checked_add(N).ok_or("ELF field offset overflow")?;
    d.get(at..end)
        .and_then(|b| b.try_into().ok())
        .ok_or_else(|| format!("truncated ELF at {at:#x}"))
}

fn u16_at(d: &[u8], at: usize) -> Result<u16, String> {
    read(d, at).map(u16::from_le_bytes)
}

fn u32_at(d: &[u8], at: usize) -> Result<u32, String> {
    read(d, at).map(u32::from_le_bytes)
}

fn u64_at(d: &[u8], at: usize) -> Result<u64, String> {
    read(d, at).map(u64::from_le_bytes)
}

fn size(value: u64) -> Result<usize, String> {
    usize::try_from(value).map_err(|_| "ELF value does not fit in a file offset".into())
}

fn cstr(data: &[u8], offset: usize) -> Result<&str, String> {
    let suffix = data.get(offset..).ok_or("invalid symbol name offset")?;
    let end = suffix
        .iter()
        .position(|b| *b == 0)
        .ok_or("unterminated symbol name")?;
    std::str::from_utf8(&suffix[..end]).map_err(|e| e.to_string())
}

fn intersects(a: &Range<usize>, b: &Range<usize>) -> bool {
    !a.is_empty() && !b.is_empty() && a.start < b.end && b.start < a.end
}

impl<'a> Object<'a> {
    /// Parse ET_REL directly, keeping section offsets and relocation records raw.
    pub fn parse(data: &'a [u8]) -> Result<Self, String> {
        Self::parse_kind(data, 1)
    }

    fn parse_kind(data: &'a [u8], file_type: u16) -> Result<Self, String> {
        if data.get(..4) != Some(b"\x7fELF")
            || data.get(5..7) != Some(&[1, 1])
            || u16_at(data, 16)? != file_type
        {
            return Err("unexpected ELF type or byte order".into());
        }
        let (isa, wide) = match (data[4], u16_at(data, 18)?) {
            (1, 40) => (Isa::Thumb, false),
            (2, 183) => (Isa::AArch64, true),
            (2, 243) => (Isa::Rv64, true),
            _ => return Err("unsupported class or machine for an object".into()),
        };
        if file_type == 2 && isa != Isa::Thumb {
            return Err("expected a little-endian ARM ELF32 executable".into());
        }
        let (start, stride, count, flags) = if wide {
            (
                size(u64_at(data, 40)?)?,
                usize::from(u16_at(data, 58)?),
                usize::from(u16_at(data, 60)?),
                u32_at(data, 48)?,
            )
        } else {
            (
                u32_at(data, 32)? as usize,
                usize::from(u16_at(data, 46)?),
                usize::from(u16_at(data, 48)?),
                u32_at(data, 36)?,
            )
        };
        if stride != if wide { 64 } else { 40 } || count == 0 {
            return Err("unsupported section header table".into());
        }
        let end = start
            .checked_add(stride * count)
            .filter(|end| *end <= data.len())
            .ok_or("section header table is outside the file")?;
        let mut sections = Vec::with_capacity(count);
        for (index, at) in (start..end).step_by(stride).enumerate() {
            let kind = u32_at(data, at + 4)?;
            let (flags, offset, length, link, info, align, entry) = if wide {
                (
                    u64_at(data, at + 8)?,
                    u64_at(data, at + 24)?,
                    u64_at(data, at + 32)?,
                    u32_at(data, at + 40)?,
                    u32_at(data, at + 44)?,
                    u64_at(data, at + 48)?,
                    u64_at(data, at + 56)?,
                )
            } else {
                (
                    u64::from(u32_at(data, at + 8)?),
                    u64::from(u32_at(data, at + 16)?),
                    u64::from(u32_at(data, at + 20)?),
                    u32_at(data, at + 24)?,
                    u32_at(data, at + 28)?,
                    u64::from(u32_at(data, at + 32)?),
                    u64::from(u32_at(data, at + 36)?),
                )
            };
            let offset = size(offset)?;
            let end = offset
                .checked_add(size(length)?)
                .ok_or("section size overflow")?;
            if kind != 8 && end > data.len() {
                return Err("file-backed section extends beyond the object".into());
            }
            let address = if wide {
                u64_at(data, at + 16)?
            } else {
                u64::from(u32_at(data, at + 12)?)
            };
            sections.push(Section {
                kind,
                address,
                flags,
                file: offset..end,
                index,
                link: link as usize,
                info: info as usize,
                stride: size(entry)?,
                align,
            });
        }
        Ok(Self {
            data,
            isa,
            flags,
            wide,
            headers: start..end,
            sections,
        })
    }

    fn read_relocations(&self, index: usize) -> Result<Vec<Relocation>, String> {
        let mut relocations = Vec::new();
        for section in self
            .sections
            .iter()
            .filter(|s| matches!(s.kind, 4 | 9) && s.info == index)
        {
            let explicit = section.kind == 4;
            let stride = match (self.wide, explicit) {
                (false, false) => 8,
                (false, true) => 12,
                (true, false) => 16,
                (true, true) => 24,
            };
            if section.stride != stride || section.file.len() % stride != 0 {
                return Err("invalid entry size for a relocation table".into());
            }
            for at in section.file.clone().step_by(stride) {
                let (offset, kind, symbol, addend) = if self.wide {
                    let info = u64_at(self.data, at + 8)?;
                    let addend = if explicit {
                        Some(u64_at(self.data, at + 16)? as i64)
                    } else {
                        None
                    };
                    (u64_at(self.data, at)?, info as u32, info >> 32, addend)
                } else {
                    let info = u32_at(self.data, at + 4)?;
                    let addend = if explicit {
                        Some(i64::from(u32_at(self.data, at + 8)? as i32))
                    } else {
                        None
                    };
                    (
                        u64::from(u32_at(self.data, at)?),
                        info & 255,
                        u64::from(info >> 8),
                        addend,
                    )
                };
                relocations.push(Relocation {
                    offset,
                    kind,
                    symbol,
                    symbol_table: section.link,
                    addend,
                });
            }
        }
        Ok(relocations)
    }

    fn symbol_fields(&self, at: usize) -> Result<(u8, u16, u64, u64), String> {
        Ok(if self.wide {
            (
                self.data[at + 4],
                u16_at(self.data, at + 6)?,
                u64_at(self.data, at + 8)?,
                u64_at(self.data, at + 16)?,
            )
        } else {
            (
                self.data[at + 12],
                u16_at(self.data, at + 14)?,
                u64::from(u32_at(self.data, at + 4)?),
                u64::from(u32_at(self.data, at + 8)?),
            )
        })
    }

    fn function_symbols(&self) -> Result<Vec<FunctionSymbol<'a>>, String> {
        let mut symbols = Vec::new();
        let stride = if self.wide { 24 } else { 16 };
        for table in self.sections.iter().filter(|s| s.kind == 2) {
            let strings = self
                .sections
                .get(table.link)
                .filter(|s| s.kind == 3)
                .ok_or("invalid symbol string table")?;
            let strings = &self.data[strings.file.clone()];
            if table.stride != stride || table.file.len() % stride != 0 {
                return Err("invalid symbol entry size".into());
            }
            for at in table.file.clone().step_by(stride) {
                let (info, section, offset, length) = self.symbol_fields(at)?;
                if info & 15 == 2 && section != 0 {
                    symbols.push(FunctionSymbol {
                        name: cstr(strings, u32_at(self.data, at)? as usize)?,
                        value: offset,
                        size: length,
                        section: usize::from(section),
                    });
                }
            }
        }
        Ok(symbols)
    }

    /// List defined Thumb-mode function symbols for archive-to-image binding.
    pub fn thumb_symbols(&self) -> Result<Vec<ThumbSymbol<'a>>, String> {
        if self.isa != Isa::Thumb {
            return Err("expected little-endian ARM ELF32".into());
        }
        Ok(self
            .function_symbols()?
            .into_iter()
            .filter(|symbol| symbol.section < self.sections.len() && symbol.value & 1 == 1)
            .map(|symbol| ThumbSymbol {
                name: symbol.name,
                address: (symbol.value as u32) & !1,
                size: symbol.size as u32,
                section: symbol.section,
            })
            .collect())
    }

    fn code_range(
        &self,
        section: &Section,
        offset: u64,
        length: u64,
    ) -> Result<Range<usize>, String> {
        if section.kind != 1 || section.flags & 4 == 0 {
            return Err("expected executable PROGBITS".into());
        }
        let start = section
            .file
            .start
            .checked_add(size(offset)?)
            .ok_or("function offset overflow")?;
        let end = start
            .checked_add(size(length)?)
            .ok_or("function length overflow")?;
        let file = start..end;
        if end > section.file.end
            || start < if self.wide { 64 } else { 52 }
            || intersects(&file, &self.headers)
            || self
                .sections
                .iter()
                .any(|s| s.index != section.index && s.kind != 8 && intersects(&s.file, &file))
        {
            return Err("code overlaps ELF metadata or exceeds its section".into());
        }
        Ok(file)
    }

    /// Locate an ARM ELF32 code range by address within a section.
    pub fn thumb_code_range(
        &self,
        section: usize,
        address: u32,
        length: u32,
    ) -> Result<Range<usize>, String> {
        if self.isa != Isa::Thumb {
            return Err("expected little-endian ARM ELF32".into());
        }
        let section = self
            .sections
            .get(section)
            .ok_or("invalid function section")?;
        let offset = u64::from(address)
            .checked_sub(section.address)
            .ok_or("code precedes its section")?;
        self.code_range(section, offset, u64::from(length))
    }

    /// Resolve an exact STT_FUNC name (including a named local function).
    pub fn function(&self, name: &str) -> Result<Option<Function<'a>>, String> {
        let mut found = None;
        for symbol in self
            .function_symbols()?
            .into_iter()
            .filter(|s| s.name == name)
        {
            let section = self
                .sections
                .get(symbol.section)
                .ok_or("invalid function section")?;
            if symbol.size == 0 {
                return Err(format!("{name}: expected a nonempty function"));
            }
            let offset = if self.isa == Isa::Thumb {
                if symbol.value & 1 == 0 {
                    return Err(format!("{name}: expected a Thumb-mode function"));
                }
                symbol.value & !1
            } else {
                symbol.value
            };
            let file = self
                .code_range(section, offset, symbol.size)
                .map_err(|err| format!("{name}: {err}"))?;
            if size(offset)? % self.isa.alignment() != 0 || file.len() % self.isa.alignment() != 0 {
                return Err(format!("{name}: misaligned function offset or size"));
            }
            if found.is_some() {
                return Err(format!("{name}: ambiguous defined symbol"));
            }
            found = Some(Function {
                name: symbol.name,
                section: section.index,
                offset,
                section_align: section.align,
                bytes: &self.data[file.clone()],
                file,
                relocations: self.read_relocations(section.index)?,
            });
        }
        Ok(found)
    }

    /// Instruction starts in a selected function, plus the end sentinel. Walk from
    /// the symbol, never from a user-supplied halfword. Check both cuts of IT blocks.
    pub fn instruction_starts(
        &self,
        f: &Function<'_>,
        window: Range<usize>,
    ) -> Result<Vec<usize>, String> {
        let mut pc = 0;
        let mut it = 0;
        let mut starts = Vec::new();
        while pc < f.bytes.len() {
            starts.push(pc);
            let h = u16_at(f.bytes, pc)?;
            let width = match self.isa {
                Isa::AArch64 => 4,
                Isa::Rv64 if self.flags & 1 == 0 => 4,
                Isa::Rv64 if h & 3 != 3 => 2,
                Isa::Rv64 if h & 31 == 31 => {
                    return Err("unsupported long RISC-V instruction".into());
                }
                Isa::Rv64 => 4,
                Isa::Thumb => {
                    if it != 0 {
                        if pc == window.start || pc == window.end {
                            return Err("region splits a Thumb IT block".into());
                        }
                        it -= 1;
                    } else if h & 0xff00 == 0xbf00 && h & 15 != 0 {
                        it = 4 - h.trailing_zeros();
                    }
                    if h >= 0xe800 { 4 } else { 2 }
                }
            };
            pc += width;
        }
        if pc != f.bytes.len() || it != 0 {
            return Err("truncated instruction or IT block at function end".into());
        }
        starts.push(pc);
        for cut in [window.start, window.end] {
            if starts.binary_search(&cut).is_err() {
                return Err(format!(
                    "offset {cut:#x} is not an instruction boundary in {}",
                    f.name
                ));
            }
        }
        // A second function or exported label can enter without traversing
        // the selected entry. Local branch labels are checked by the CFG scan.
        let start = f.offset + window.start as u64;
        let end = f.offset + window.end as u64;
        for table in self.sections.iter().filter(|s| s.kind == 2) {
            let stride = if self.wide { 24 } else { 16 };
            if table.stride != stride || table.file.len() % stride != 0 {
                return Err("invalid symbol entry size".into());
            }
            for at in table.file.clone().step_by(stride) {
                let (info, section, mut value, _) = self.symbol_fields(at)?;
                if usize::from(section) != f.section || (info & 15 != 2 && info >> 4 == 0) {
                    continue;
                }
                if self.isa == Isa::Thumb {
                    value &= !1;
                }
                if start < value && value < end {
                    return Err("alternate symbol enters the region interior".into());
                }
            }
        }
        Ok(starts)
    }

    fn checked_window(
        &self,
        f: &Function<'_>,
        offset: usize,
        length: usize,
    ) -> Result<Range<usize>, String> {
        let end = offset
            .checked_add(length)
            .filter(|end| *end <= f.file.len())
            .ok_or("patch exceeds the function")?;
        if length == 0 || offset % self.isa.alignment() != 0 || end % self.isa.alignment() != 0 {
            return Err("patch must be nonempty and instruction-aligned".into());
        }
        self.instruction_starts(f, offset..end)?;
        let function = size(f.offset)?;
        Ok(function + offset..function + end)
    }

    fn relocation_field(
        &self,
        section: usize,
        relocation: &Relocation,
    ) -> Result<Option<Range<usize>>, String> {
        let width = match (self.isa, relocation.kind) {
            (_, 0) => return Ok(None),
            (Isa::Rv64, 18 | 19) => 8,
            (Isa::Rv64, 44 | 45) => 2,
            (Isa::Rv64, 2) | (Isa::AArch64, 257) => 8,
            (Isa::AArch64, 259 | 262) => 2,
            (Isa::Rv64, 1 | 16 | 17 | 23..=28 | 57)
            | (Isa::AArch64, 258 | 261 | 273..=280 | 282..=286 | 299)
            | (Isa::Thumb, 2 | 3 | 10 | 28..=30 | 42..=51) => 4,
            (_, kind) => {
                return Err(format!(
                    "unsupported relocation {kind} in the patched section"
                ));
            }
        };
        let start = size(relocation.offset)?;
        let finish = start
            .checked_add(width)
            .ok_or("relocation field overflow")?;
        if finish > self.sections[section].file.len() {
            return Err("relocation field exceeds its section".into());
        }
        Ok(Some(start..finish))
    }

    /// Match the entire input symbol to its linked code outside relocation
    /// fields. The caller must still validate the relocation semantics before
    /// transporting any result across link configurations.
    pub fn check_linked_context(&self, f: &Function<'_>, linked: &[u8]) -> Result<(), String> {
        if linked.len() != f.bytes.len() {
            return Err("linked function size differs".into());
        }
        let base = size(f.offset)?;
        let region = base..base + linked.len();
        let fields = self.window_relocations(f, &region)?;
        for (index, (a, b)) in f.bytes.iter().zip(linked).enumerate() {
            if a != b
                && !fields
                    .iter()
                    .any(|(_, field)| field.contains(&(base + index)))
            {
                return Err(format!(
                    "{}: linked context differs at function offset {index:#x}",
                    f.name
                ));
            }
        }
        Ok(())
    }

    fn window_relocations<'f>(
        &self,
        f: &'f Function<'_>,
        region: &Range<usize>,
    ) -> Result<Vec<(&'f Relocation, Range<usize>)>, String> {
        if self.isa == Isa::Rv64 && f.relocations.iter().any(|r| matches!(r.kind, 43 | 51)) {
            return Err("RISC-V ALIGN/RELAX in the patched section".into());
        }
        let mut result = Vec::new();
        for relocation in &f.relocations {
            let Some(field) = self.relocation_field(f.section, relocation)? else {
                continue;
            };
            if intersects(region, &field) {
                result.push((relocation, field));
            }
        }
        Ok(result)
    }

    /// Reject writes to relocation fields and sections eligible for linker relaxation.
    pub fn check_patch(
        &self,
        f: &Function<'_>,
        offset: usize,
        length: usize,
    ) -> Result<(), String> {
        let region = self.checked_window(f, offset, length)?;
        if let Some((relocation, field)) = self.window_relocations(f, &region)?.first() {
            return Err(format!(
                "patch overlaps relocation {} at section offset {:#x}",
                relocation.kind, field.start
            ));
        }
        Ok(())
    }

    /// Check for a supported terminal call relocation.
    pub fn terminal_call(
        &self,
        f: &Function<'_>,
        offset: usize,
        length: usize,
    ) -> Result<Option<&'a [u8]>, String> {
        let width = match self.isa {
            Isa::AArch64 | Isa::Thumb => 4,
            Isa::Rv64 if self.flags & 1 == 0 => 8,
            _ => return Ok(None),
        };
        if length <= width {
            return Ok(None);
        }
        let region = self.checked_window(f, offset, length)?;
        let fields = self.window_relocations(f, &region)?;
        let [(relocation, field)] = fields.as_slice() else {
            return Ok(None);
        };
        let expected = match self.isa {
            Isa::AArch64 => relocation.kind == 283 && relocation.addend.is_some(),
            Isa::Rv64 => matches!(relocation.kind, 18 | 19) && relocation.addend.is_some(),
            Isa::Thumb => relocation.kind == 10 && relocation.addend.is_none(),
        };
        let alignment = if self.isa == Isa::Thumb { 2 } else { 4 };
        if !expected
            || field.end != region.end
            || field.len() != width
            || region.start % alignment != 0
            || length % alignment != 0
        {
            return Ok(None);
        }
        let site = self.sections[f.section].file.start + field.start;
        let valid = match self.isa {
            Isa::AArch64 => u32_at(self.data, site)? & 0xfc000000 == 0x94000000,
            Isa::Rv64 => {
                u32_at(self.data, site)? & 0xfff == 0x97
                    && u32_at(self.data, site + 4)? & 0xfffff == 0x000080e7
            }
            Isa::Thumb => u32_at(self.data, site)? & 0xd000f800 == 0xd000f000,
        };
        if !valid {
            return Err("terminal call relocation has an unsupported instruction encoding".into());
        }
        Ok(Some(&self.data[site..site + width]))
    }

    /// Check for a supported terminal pair that materializes a single address.
    pub fn terminal_data(
        &self,
        f: &Function<'_>,
        offset: usize,
        length: usize,
    ) -> Result<Option<&'a [u8]>, String> {
        let (first_kind, second_kind) = match self.isa {
            Isa::AArch64 => (275..=276, 277),
            Isa::Rv64 if self.flags & 1 == 0 => (23..=23, 24),
            Isa::Thumb => (47..=47, 48),
            _ => return Ok(None),
        };
        let align = if self.isa == Isa::Thumb { 2 } else { 4 };
        if length <= 8 || length % align != 0 {
            return Ok(None);
        }
        let region = self.checked_window(f, offset, length)?;
        let fields = self.window_relocations(f, &region)?;
        if fields.len() != 2 || region.start % align != 0 {
            return Ok(None);
        }
        let first = fields.iter().find(|(r, field)| {
            first_kind.contains(&r.kind) && field.len() == 4 && field.end == region.end - 4
        });
        let second = fields.iter().find(|(r, field)| {
            r.kind == second_kind && field.len() == 4 && field.end == region.end
        });
        let (Some((first, field)), Some((second, _))) = (first, second) else {
            return Ok(None);
        };
        let matched = match self.isa {
            Isa::AArch64 => {
                first.addend.is_some()
                    && first.symbol_table == second.symbol_table
                    && first.symbol == second.symbol
                    && first.addend == second.addend
            }
            Isa::Rv64 => {
                first.addend.is_some()
                    && second.addend == Some(0)
                    && self.local_symbol(second, f.section)? == Some(field.start as u64)
            }
            Isa::Thumb => {
                first.addend.is_none()
                    && second.addend.is_none()
                    && first.symbol_table == second.symbol_table
                    && first.symbol == second.symbol
            }
        };
        if !matched {
            return Ok(None);
        }
        let site = self.sections[f.section].file.start + field.start;
        let first_word = u32_at(self.data, site)?;
        let second_word = u32_at(self.data, site + 4)?;
        let valid = match self.isa {
            Isa::AArch64 => {
                let reg = first_word & 31;
                first_word & 0x9f000000 == 0x90000000
                    && second_word & 0xffc00000 == 0x91000000
                    && reg != 31
                    && second_word & 31 == reg
                    && (second_word >> 5) & 31 == reg
            }
            Isa::Rv64 => {
                let reg = (first_word >> 7) & 31;
                first_word & 0x7f == 0x17
                    && second_word & 0x707f == 0x13
                    && reg != 0
                    && (second_word >> 7) & 31 == reg
                    && (second_word >> 15) & 31 == reg
            }
            Isa::Thumb => {
                let reg = (first_word >> 24) & 15;
                first_word & 0xf0ffffff == 0x0000f240
                    && second_word & 0xf0ffffff == 0x0000f2c0
                    && (second_word >> 24) & 15 == reg
                    && !matches!(reg, 13 | 15)
            }
        };
        if !valid {
            return Err(
                "terminal data relocations have an unsupported instruction encoding".into(),
            );
        }
        Ok(Some(&self.data[site..site + 8]))
    }

    fn local_symbol(&self, relocation: &Relocation, section: usize) -> Result<Option<u64>, String> {
        let (stride, info, shndx) = if self.wide { (24, 4, 6) } else { (16, 12, 14) };
        let Some(table) = self.sections.get(relocation.symbol_table).filter(|table| {
            table.kind == 2 && table.stride == stride && table.file.len() % stride == 0
        }) else {
            return Ok(None);
        };
        let symbol = size(relocation.symbol)?;
        if symbol >= table.file.len() / stride {
            return Ok(None);
        }
        let entry = table.file.start + symbol * stride;
        if !matches!(self.data[entry + info], 0 | 2 | 3)
            || usize::from(u16_at(self.data, entry + shndx)?) != section
        {
            return Ok(None);
        }
        let value = if self.wide {
            u64_at(self.data, entry + 8)?
        } else {
            u64::from(u32_at(self.data, entry + 4)?)
        };
        Ok(Some(value))
    }

    /// Resolve supported, complete intra-section PC-relative branch fields in a
    /// proof window. Each field must stay byte-for-byte unchanged in a patch.
    pub fn local_branches(
        &self,
        f: &Function<'_>,
        offset: usize,
        length: usize,
    ) -> Result<Vec<LocalBranch>, String> {
        let region = self.checked_window(f, offset, length)?;
        let mut result: Vec<LocalBranch> = Vec::new();
        for (relocation, field) in self.window_relocations(f, &region)? {
            let problem = || {
                format!(
                    "patch overlaps relocation {} at section offset {:#x} without a supported local branch",
                    relocation.kind, field.start
                )
            };
            let (mask, opcode, bound, align) = match (self.isa, relocation.kind) {
                (Isa::Rv64, 16) => (0x7f, 0x63, 4096, 2),
                (Isa::Rv64, 17) => (0x7f, 0x6f, 1048576, 2),
                (Isa::Rv64, 45) => (0xe003, 0xa001, 2048, 2),
                (Isa::AArch64, 280) => (0xff000010, 0x54000000, 1048576, 4),
                (Isa::AArch64, 282) => (0xfc000000, 0x14000000, 134217728, 4),
                (Isa::Thumb, 30) => (0xd000f800, 0x9000f000, 16777216, 2),
                _ => return Err(problem()),
            };
            if field.start < region.start || field.end > region.end {
                return Err(problem());
            }
            let at = field.start - region.start;
            let width = field.len();
            if result
                .iter()
                .any(|b| intersects(&(at..at + width), &(b.at..b.at + b.width)))
            {
                return Err("overlapping local branch relocation fields".into());
            }

            let section = &self.sections[f.section];
            if section.flags & 0x10 != 0 {
                return Err("local branch relocation in a mergeable section".into());
            }
            let symbol = self
                .local_symbol(relocation, f.section)?
                .ok_or_else(problem)?;
            let site = section.file.start + field.start;
            let raw = if width == 2 {
                u32::from(u16_at(self.data, site)?)
            } else {
                u32_at(self.data, site)?
            };
            let (addend, pc_bias) = match (self.isa, relocation.addend) {
                (Isa::Thumb, None) if symbol & 1 == 0 => (i64::from(thumb_branch_addend(raw)), 4),
                (Isa::Thumb, _) | (_, None) => return Err(problem()),
                (_, Some(addend)) => (addend, 0),
            };
            let target = i128::from(symbol) + i128::from(addend) + pc_bias;
            let delta = target - pc_bias - field.start as i128;
            let opcode_matches = raw & mask == opcode
                || (self.isa == Isa::AArch64
                    && relocation.kind == 280
                    && raw & 0x7e000000 == 0x34000000);
            if !(0..section.file.len() as i128).contains(&target)
                || !(-bound..bound).contains(&delta)
                || delta % align != 0
                || !opcode_matches
            {
                return Err(problem());
            }
            let bits = delta as u32;
            let linked = match relocation.kind {
                30 => thumb_branch_word(raw, bits),
                45 => {
                    (raw & !0x1ffc)
                        | ((bits & 0x800) << 1)
                        | ((bits & 0x10) << 7)
                        | ((bits & 0x300) << 1)
                        | ((bits & 0x400) >> 2)
                        | ((bits & 0x40) << 1)
                        | ((bits & 0x80) >> 1)
                        | ((bits & 0xe) << 2)
                        | ((bits & 0x20) >> 3)
                }
                16 => {
                    (raw & !0xfe000f80)
                        | ((bits & 0x1000) << 19)
                        | ((bits & 0x7e0) << 20)
                        | ((bits & 0x1e) << 7)
                        | ((bits & 0x800) >> 4)
                }
                17 => {
                    (raw & !0xfffff000)
                        | ((bits & 0x100000) << 11)
                        | ((bits & 0x7fe) << 20)
                        | ((bits & 0x800) << 9)
                        | (bits & 0xff000)
                }
                280 => (raw & !0x00ffffe0) | (((bits >> 2) << 5) & 0x00ffffe0),
                282 => (raw & !0x03ffffff) | ((bits >> 2) & 0x03ffffff),
                _ => unreachable!("checked local branch kind"),
            };
            result.push(LocalBranch {
                at,
                width,
                raw: raw.to_le_bytes(),
                linked: linked.to_le_bytes(),
            });
        }
        Ok(result)
    }
}

fn thumb_branch_addend(word: u32) -> i32 {
    let sign = (word >> 10) & 1;
    let i1 = !((word >> 29) ^ sign) & 1;
    let i2 = !((word >> 27) ^ sign) & 1;
    let bits = (sign << 24)
        | (i1 << 23)
        | (i2 << 22)
        | ((word & 0x3ff) << 12)
        | (((word >> 16) & 0x7ff) << 1);
    ((bits << 7) as i32) >> 7
}

fn thumb_branch_word(word: u32, delta: u32) -> u32 {
    let sign = (delta >> 24) & 1;
    let j1 = !((delta >> 23) ^ sign) & 1;
    let j2 = !((delta >> 22) ^ sign) & 1;
    (word & !0x2fff07ff)
        | (sign << 10)
        | ((delta >> 12) & 0x3ff)
        | (j1 << 29)
        | (j2 << 27)
        | (((delta >> 1) & 0x7ff) << 16)
}

/// A verified relocation footprint and its section-relative linked encoding.
pub struct LocalBranch {
    at: usize,
    width: usize,
    raw: [u8; 4],
    linked: [u8; 4],
}

impl LocalBranch {
    /// Substitute linked bytes in a proof-only copy and enforce the raw field.
    pub fn normalize(&self, code: &mut [u8]) -> Result<(), String> {
        let field = code
            .get_mut(self.at..self.at + self.width)
            .ok_or("local branch is outside the region")?;
        if field != &self.raw[..self.width] {
            return Err(format!(
                "patch changes a local branch relocation field at region offset {:#x}",
                self.at
            ));
        }
        field.copy_from_slice(&self.linked[..self.width]);
        Ok(())
    }
}

/// A function in an object or in one ordinary archive member.
pub struct Located<'a> {
    /// The object containing the selected function.
    pub object: Object<'a>,
    /// The selected function.
    pub function: Function<'a>,
    /// Member name when the object came from an archive.
    pub member: Option<String>,
    /// Start of the object within the file or archive.
    pub member_offset: usize,
}

impl Located<'_> {
    /// Byte range of the parsed object within its original container.
    pub fn member_range(&self) -> Range<usize> {
        self.member_offset..self.member_offset + self.object.data.len()
    }
}

/// Locate a named function in a single object or a unique archive member.
pub fn locate<'a>(
    bytes: &'a [u8],
    member: Option<&str>,
    name: &str,
) -> Result<Located<'a>, String> {
    if !archive::is_archive(bytes) {
        if member.is_some() {
            return Err("a member selector requires an archive".into());
        }
        let object = Object::parse(bytes)?;
        let function = object
            .function(name)?
            .ok_or_else(|| format!("undefined function {name}"))?;
        return Ok(Located {
            object,
            function,
            member: None,
            member_offset: 0,
        });
    }

    let archive = archive::open(bytes).map_err(|e| e.to_string())?;
    if archive.thin || !archive.warnings.is_empty() {
        return Err("expected an intact ordinary archive".into());
    }
    let mut found = None;
    for (_, part) in archive
        .objects()
        .filter(|(_, p)| member.is_none_or(|m| m == p.name))
    {
        let object = Object::parse(part.data()).map_err(|e| format!("{}: {e}", part.name))?;
        if let Some(function) = object.function(name)? {
            if found.is_some() {
                return Err(format!(
                    "ambiguous archive function {name}; select a member"
                ));
            }
            found = Some(Located {
                object,
                function,
                member: Some(part.name.clone()),
                member_offset: size(part.offset)?,
            });
        }
    }
    found.ok_or_else(|| format!("undefined archive function {name}"))
}
