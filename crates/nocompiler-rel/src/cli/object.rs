//! Inspect and patch relocatable ELF objects and ordinary archives.
mod window;
pub(super) use crate::deployment::relocatable::{Selector, locate, read, selector};

use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
};

use clap::{Args, Subcommand};
use nocompiler_format::relocatable::{self, Isa, Located};
use serde_json::json;
use sha2::{Digest, Sha256};

#[derive(Subcommand)]
pub enum ObjectCommand {
    /// Read bytes, symbols, and relocations without applying a layout.
    Inspect {
        /// FILE.o:FUNCTION, FILE.a:FUNCTION, or FILE.a:MEMBER:FUNCTION.
        input: String,
    },
    /// Write an in-place object/archive patch after checking its relocation fields.
    Patch(Patch),
    /// Prove an object slice with the section placement left arbitrary.
    #[command(hide = true)]
    Prove(ObjectProof),
}

#[derive(Args)]
pub struct Patch {
    /// FILE.o:FUNCTION, FILE.a:FUNCTION, or FILE.a:MEMBER:FUNCTION.
    original: String,
    /// FILE.o:FUNCTION, FILE.a[:MEMBER]:FUNCTION, or FILE.s[:FUNCTION].
    candidate: String,
    /// Byte offset within the original function.
    #[arg(long, default_value_t = 0)]
    offset: usize,
    /// Length of the region being replaced. Defaults to the rest of the function.
    #[arg(long)]
    size: Option<usize>,
    /// Write to a new file. The archive index and all other members are preserved.
    #[arg(long)]
    patched: PathBuf,
}

fn inspect(input: &str) -> Result<(), String> {
    let src = selector(input).ok_or("expected FILE.o:FUNCTION or FILE.a[:MEMBER]:FUNCTION")?;
    let bytes = read(src.file)?;
    let found = locate(&bytes, &src)?;
    let f = found.function;
    println!(
        "{}",
        json!({
            "file": src.file, "member": found.member, "isa": format!("{:?}", found.object.isa),
            "name": f.name, "section": f.section, "section_offset": f.offset, "size": f.file.len(),
            "section_alignment": f.section_align, "member_file_offset": f.file.start,
            "code": hex(f.bytes),
            "relocations": f.relocations.iter().map(|r| json!({
                "offset": r.offset, "kind": r.kind, "symbol": r.symbol, "addend": r.addend,
            })).collect::<Vec<_>>(),
        })
    );
    Ok(())
}

fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

pub(super) fn assemble(source: &str, isa: Isa, flags: u32) -> Result<Vec<u8>, String> {
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let output = dir.path().join("candidate.o");
    let mut clang = Command::new(std::env::var_os("CLANG").unwrap_or_else(|| "clang".into()));
    clang.arg(format!("--target={}", isa.triple()));
    match isa {
        Isa::Thumb => {
            clang.arg("-mcpu=cortex-m7");
        }
        Isa::Rv64 => {
            clang.args([
                if flags & 1 == 0 {
                    "-march=rv64g"
                } else {
                    "-march=rv64gc"
                },
                "-mno-relax",
            ]);
        }
        Isa::AArch64 => {}
    }
    let result = clang
        .args(["-x", "assembler", "-c"])
        .arg(source)
        .arg("-o")
        .arg(&output)
        .output()
        .map_err(|e| format!("cannot run clang: {e}"))?;
    if !result.status.success() {
        return Err(format!(
            "assembling {source}: {}",
            String::from_utf8_lossy(&result.stderr).trim()
        ));
    }
    fs::read(output).map_err(|e| e.to_string())
}

pub(super) fn read_candidate(
    specification: &str,
    original: &Selector<'_>,
    isa: Isa,
    flags: u32,
) -> Result<Vec<u8>, String> {
    if let Some(src) = selector(specification) {
        let bytes = read(src.file)?;
        let found = locate(&bytes, &src)?;
        if found.object.isa != isa {
            return Err("candidate and original target different ISAs".into());
        }
        if isa == Isa::Rv64 && flags & 1 == 0 && found.object.flags & 1 != 0 {
            return Err("compressed candidate requires RVC on the original object".into());
        }
        found
            .object
            .check_patch(&found.function, 0, found.function.bytes.len())?;
        return Ok(found.function.bytes.to_vec());
    }
    let explicit = specification.split_once(':');
    let (file, name) = explicit.unwrap_or((specification, original.function));
    if Path::new(file).extension().and_then(|s| s.to_str()) != Some("s") {
        return Err(
            "expected FILE.o:FUNCTION, FILE.a[:MEMBER]:FUNCTION or FILE.s[:FUNCTION]".into(),
        );
    }
    let bytes = assemble(file, isa, flags)?;
    let object = relocatable::Object::parse(&bytes)?;
    if let Some(function) = object.function(name)? {
        object.check_patch(&function, 0, function.bytes.len())?;
        return Ok(function.bytes.to_vec());
    }
    if explicit.is_some() {
        return Err(format!("{file}: no defined function {name}"));
    }
    // Plain assembly snippets need no function declarations at the call site.
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let source = dir.path().join("snippet.s");
    let body = fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
    let mode = if isa == Isa::Thumb {
        ".syntax unified\n.thumb\n.thumb_func\n"
    } else {
        ""
    };
    let wrapped = format!(
        ".text\n.globl nc_patch_snippet\n.type nc_patch_snippet, %function\n{mode}\
         nc_patch_snippet:\n{body}\n.size nc_patch_snippet, .-nc_patch_snippet\n"
    );
    fs::write(&source, wrapped).map_err(|e| e.to_string())?;
    let bytes = assemble(source.to_str().ok_or("invalid temporary path")?, isa, flags)?;
    let selected = relocatable::locate(&bytes, None, "nc_patch_snippet")?;
    selected
        .object
        .check_patch(&selected.function, 0, selected.function.bytes.len())?;
    Ok(selected.function.bytes.to_vec())
}

pub(super) fn padded(
    mut code: Vec<u8>,
    size: usize,
    isa: Isa,
    flags: u32,
) -> Result<Vec<u8>, String> {
    if code.len() > size {
        return Err("candidate is larger than the selected region".into());
    }
    let nop: &[u8] = match isa {
        Isa::AArch64 => &[0x1f, 0x20, 0x03, 0xd5],
        Isa::Thumb => &[0x00, 0xbf],
        Isa::Rv64 if flags & 1 != 0 => &[0x01, 0x00],
        Isa::Rv64 => &[0x13, 0x00, 0x00, 0x00],
    };
    if (size - code.len()) % nop.len() != 0 {
        return Err("the replacement cannot be padded to the selected size".into());
    }
    while code.len() < size {
        code.extend_from_slice(nop);
    }
    Ok(code)
}

fn write_new(path: &Path, data: &[u8]) -> Result<(), String> {
    let parent = path
        .parent()
        .filter(|dir| !dir.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let result = (|| -> std::io::Result<()> {
        let mut temporary = tempfile::NamedTempFile::new_in(parent)?;
        temporary.write_all(data)?;
        temporary.persist_noclobber(path)?;
        Ok(())
    })();
    result.map_err(|e| format!("{}: {e}", path.display()))
}

fn patch(args: &Patch) -> Result<(), String> {
    let selector = selector(&args.original).ok_or("invalid original object selector")?;
    let mut original = read(selector.file)?;
    let found = locate(&original, &selector)?;
    let size = args
        .size
        .unwrap_or_else(|| found.function.bytes.len().saturating_sub(args.offset));
    found
        .object
        .check_patch(&found.function, args.offset, size)?;
    window::check(&found, args.offset..args.offset + size)?;
    let candidate = padded(
        read_candidate(
            &args.candidate,
            &selector,
            found.object.isa,
            found.object.flags,
        )?,
        size,
        found.object.isa,
        found.object.flags,
    )?;
    let base = found.member_offset + found.function.file.start + args.offset;
    let member = found.member.clone();
    original[base..base + size].copy_from_slice(&candidate);
    window::check(
        &locate(&original, &selector)?,
        args.offset..args.offset + size,
    )?;
    write_new(&args.patched, &original)?;
    println!(
        "{}",
        json!({
            "status": "tool-checked", "member": member, "function": selector.function,
            "file_offset": base, "size": size, "sha256": format!("{:x}", Sha256::digest(&original)),
        })
    );
    Ok(())
}

impl ObjectCommand {
    pub fn run(self) -> ExitCode {
        let result = match self {
            Self::Inspect { input } => inspect(&input),
            Self::Patch(args) => patch(&args),
            Self::Prove(args) => return args.run(),
        };
        match result {
            Ok(()) => ExitCode::SUCCESS,
            Err(err) => {
                eprintln!("equiv object: {err}");
                ExitCode::from(3)
            }
        }
    }
}

/// Options for a file-bound object proof. This path never reports ordinary
/// fixed-address equivalence as a placement-independent result.
#[derive(Args)]
pub struct ObjectProof {
    /// Compare independent function containers without asserting an in-place edit.
    #[arg(skip)]
    pub compare_functions: bool,
    #[arg(skip)]
    pub function_scope: bool,
    #[arg(skip)]
    pub refinement: bool,
    pub original: String,
    pub candidate: String,
    #[arg(long, default_value_t = 0)]
    pub offset: usize,
    #[arg(long)]
    pub size: Option<usize>,
    #[arg(long)]
    pub patched: Option<PathBuf>,
    #[arg(long)]
    pub keep: Option<PathBuf>,
    #[arg(long)]
    pub lean_dir: Option<PathBuf>,
    /// Existing path-checker certificate with addresses relative to the selected slice.
    #[arg(long)]
    pub cert: Option<PathBuf>,
    /// Hand-proved Thumb path-checker goals.
    #[arg(long)]
    pub lemmas: Option<PathBuf>,
}

enum RelocationBinding {
    Plain,
    LocalBranch,
    TerminalCall,
    TerminalData,
}

// The normal path checker uses the same section-relative offset on both
// sides. Each section is selected independently, including archive members.
fn bind_pair(left: &Located<'_>, right: &Located<'_>, original: &[u8], candidate: &[u8]) -> String {
    let isa = match left.object.isa {
        Isa::Rv64 => "rv64",
        Isa::AArch64 => "aarch64",
        Isa::Thumb => "thumb",
    };
    let file = |data: &[u8]| {
        if nocompiler_proof::axioms::kernel_only() {
            format!("ByteArray.mk #{data:?}")
        } else {
            format!("hexBytes \"{}\"", hex(data))
        }
    };
    let l = file(original);
    let r = file(candidate);
    let (i, j) = (left.function.section, right.function.section);
    let (a, b) = (left.member_range(), right.member_range());
    let (al, ah, bl, bh) = (a.start, a.end, b.start, b.end);
    let offset = left.function.offset;
    format!(
        r#"import NoCompiler.Deployment.Binding.ObjectCode
import NoCompiler.Core.Equiv
open NoCompiler NoCompiler.Deployment.Binding NoCompiler.Deployment.Binding.Relocatable
namespace ObjectProof
set_option maxRecDepth 200000
def leftSection := parse (({l}).extract {al} {ah}) .{isa} {i}
def rightSection := parse (({r}).extract {bl} {bh}) .{isa} {j}
theorem left_ok : leftSection.isSome = true := by native_decide
theorem right_ok : rightSection.isSome = true := by native_decide
def originalSection := leftSection.get left_ok
def patchedSection := rightSection.get right_ok
def sectionOffset : Nat := {offset}
def FileMatches : Prop := leftSection = some originalSection ∧ rightSection = some patchedSection
theorem selected_sections : FileMatches := ⟨(Option.some_get _).symm, (Option.some_get _).symm⟩
"#
    )
}

fn bind_object(
    original: &[u8],
    patched: &[u8],
    member: &std::ops::Range<usize>,
    window: &std::ops::Range<usize>,
    code_region: &std::ops::Range<usize>,
    isa: Isa,
    section: (usize, u64, RelocationBinding),
) -> String {
    let (index, offset, binding) = section;
    let machine = match isa {
        Isa::Thumb => "thumb",
        Isa::Rv64 => "rv64",
        Isa::AArch64 => "aarch64",
    };
    let byte_array = |data: &[u8]| {
        if nocompiler_proof::axioms::kernel_only() {
            let bytes = data
                .iter()
                .map(|byte| byte.to_string())
                .collect::<Vec<_>>()
                .join(", ");
            format!("ByteArray.mk #[{bytes}]")
        } else {
            format!("hexBytes \"{}\"", hex(data))
        }
    };
    let start = member.start;
    let stop = member.end;
    let window_start = window.start;
    let edit_size = window.len();
    let window_size = code_region.len();
    let (files, outside) = if nocompiler_proof::axioms::kernel_only() {
        let header = byte_array(&original[..window.start]);
        let trailer = byte_array(&original[window.end..]);
        let left = byte_array(&original[window.clone()]);
        let right = byte_array(&patched[window.clone()]);
        (
            format!(
                r#"
def fileHeader : ByteArray := {header}
def fileTrailer : ByteArray := {trailer}
def leftWindow : ByteArray := {left}
def rightWindow : ByteArray := {right}
def originalFile : ByteArray := fileHeader ++ (leftWindow ++ fileTrailer)
def patchedFile : ByteArray := fileHeader ++ (rightWindow ++ fileTrailer)

private theorem sameOutsideConcat (header left right trailer : ByteArray)
    (length : left.size = right.size) :
    sameOutside (header ++ (left ++ trailer)) (header ++ (right ++ trailer))
      header.size left.size = true := by
  have suffix (middle : ByteArray) :
      (header ++ (middle ++ trailer)).extract (header.size + middle.size)
        (header ++ (middle ++ trailer)).size = trailer := by
    rw [ByteArray.size_append, ByteArray.extract_append_size_add]
    exact ByteArray.extract_append_eq_right rfl ByteArray.size_append
  rw [sameOutside, suffix, length, suffix]
  simp [ByteArray.extract_append_eq_left, length]
"#
            ),
            "sameOutsideConcat fileHeader leftWindow rightWindow fileTrailer rfl",
        )
    } else {
        (
            format!(
                "def originalFile : ByteArray := {}\ndef patchedFile : ByteArray := {}",
                byte_array(original),
                byte_array(patched)
            ),
            "by native_decide",
        )
    };
    let file_section_start = code_region.start - start - offset as usize;
    let (imports, rules, constraints) = match binding {
        RelocationBinding::LocalBranch => (
            "import NoCompiler.Deployment.Binding.LocalBranch",
            format!(
                "def localL := (LocalBranch.resolve originalMember .{machine} {index} sectionOffset {window_size}).getD []\n\
                 def localR := (LocalBranch.resolve patchedMember .{machine} {index} sectionOffset {window_size}).getD []"
            ),
            format!(
                " ∧\n    LocalBranch.resolve originalMember .{machine} {index} sectionOffset {window_size} = some localL ∧\n    \
                 LocalBranch.resolve patchedMember .{machine} {index} sectionOffset {window_size} = some localR ∧\n    \
                 LocalBranch.preserves localL localR = true"
            ),
        ),
        RelocationBinding::TerminalCall => {
            let (module, fields, imports) = match isa {
                Isa::AArch64 => (
                    "AArch64Call",
                    "0, 0, 0, 0, 0",
                    "import NoCompiler.Deployment.Binding.AArch64Call",
                ),
                Isa::Rv64 => (
                    "RV64CallPair",
                    "0, 0, 0, 0, 0, 0, 0",
                    "import NoCompiler.Deployment.Binding.RV64CallPair",
                ),
                Isa::Thumb => (
                    "ThumbCall",
                    "0, 0, 0, 0",
                    "import NoCompiler.Deployment.Binding.ThumbCall",
                ),
            };
            (
                imports,
                format!(
                    "def callL := ({module}.resolve originalMember {index} sectionOffset {window_size}).getD ⟨{fields}⟩\n\
                     def callR := ({module}.resolve patchedMember {index} sectionOffset {window_size}).getD ⟨{fields}⟩"
                ),
                format!(
                    " ∧\n    {module}.resolve originalMember {index} sectionOffset {window_size} = some callL ∧\n    \
                     {module}.resolve patchedMember {index} sectionOffset {window_size} = some callR ∧\n    \
                     {module}.preserves callL callR = true"
                ),
            )
        }
        RelocationBinding::TerminalData => {
            let (imports, module, fields) = match isa {
                Isa::AArch64 => (
                    "import NoCompiler.Deployment.Binding.AArch64DataPair",
                    "AArch64DataPair",
                    "0, 0, 0, 0, 0, 0",
                ),
                Isa::Rv64 => (
                    "import NoCompiler.Deployment.Binding.RV64DataPair",
                    "RV64DataPair",
                    "0, 0, 0, 0, 0, 0, 0, 0",
                ),
                Isa::Thumb => (
                    "import NoCompiler.Deployment.Binding.ThumbData",
                    "ThumbData",
                    "0, 0, 0, 0",
                ),
            };
            (
                imports,
                format!(
                    "def dataL := ({module}.resolve originalMember {index} sectionOffset {window_size}).getD ⟨{fields}⟩\n\
                     def dataR := ({module}.resolve patchedMember {index} sectionOffset {window_size}).getD ⟨{fields}⟩"
                ),
                format!(
                    " ∧\n    {module}.resolve originalMember {index} sectionOffset {window_size} = some dataL ∧\n    \
                     {module}.resolve patchedMember {index} sectionOffset {window_size} = some dataR ∧\n    \
                     {module}.preserves dataL dataR = true"
                ),
            )
        }
        RelocationBinding::Plain => ("", String::new(), String::new()),
    };
    format!(
        r#"import NoCompiler.Deployment.Binding.ObjectCode
import NoCompiler.Core.Equiv
{imports}

open NoCompiler
open NoCompiler.Deployment.Binding
open NoCompiler.Deployment.Binding.Relocatable

namespace ObjectProof
set_option maxRecDepth 4096

{files}
def originalMember : ByteArray := originalFile.extract {start} {stop}
def patchedMember : ByteArray := patchedFile.extract {start} {stop}
def originalSection : Section := (parse originalMember .{machine} {index}).getD ⟨#[], []⟩
def patchedSection : Section := (parse patchedMember .{machine} {index}).getD ⟨#[], []⟩

def sectionOffset : Nat := {offset}
{rules}

def FileMatches : Prop :=
    sameOutside originalFile patchedFile {window_start} {edit_size} = true ∧
    parseAt originalMember .{machine} {index} = some ({file_section_start}, originalSection) ∧
    parseAt patchedMember .{machine} {index} = some ({file_section_start}, patchedSection){constraints}

private theorem parsedSection (file : ByteArray) (isa : Relocatable.Isa) (index offset : Nat)
    (checked : (Relocatable.parseAt file isa index).map Prod.fst = some offset) :
    Relocatable.parseAt file isa index = some (offset, (Relocatable.parse file isa index).getD ⟨#[], []⟩) := by
  unfold Relocatable.parse
  cases result : Relocatable.parseAt file isa index with
  | none => simp [result] at checked
  | some pair =>
    obtain ⟨found, sec⟩ := pair
    have offsetEq : found = offset := by simpa [result] using checked
    simp [offsetEq]

theorem in_place : FileMatches := by
  refine ⟨{outside}, parsedSection _ _ _ _ (by native_decide), ?_⟩
  first
  | exact parsedSection _ _ _ _ (by native_decide)
  | exact ⟨parsedSection _ _ _ _ (by native_decide), by native_decide⟩

"#
    )
}

impl ObjectProof {
    fn prove(self) -> Result<(), String> {
        let selected = selector(&self.original).ok_or("invalid original object selector")?;
        let original = read(selected.file)?;
        let left = locate(&original, &selected)?;
        if self.lemmas.is_some() && (left.object.isa != Isa::Thumb || self.cert.is_none()) {
            return Err("--lemmas on relocatable objects requires Thumb and --cert".into());
        }
        let size = self
            .size
            .unwrap_or_else(|| left.function.bytes.len().saturating_sub(self.offset));
        if size == 0 {
            return Err("object proof range must contain code".into());
        }
        if self
            .offset
            .checked_add(size)
            .is_none_or(|end| end > left.function.bytes.len())
        {
            return Err("object proof range extends beyond the selected function".into());
        }
        let edit = self.offset..self.offset + size;
        let domain = if self.function_scope {
            0..left.function.bytes.len()
        } else {
            edit.clone()
        };
        // The writable window stays narrow even when the code domain expands.
        // Check both instruction streams, then let the whole-function checker
        // follow the prefix, all interior edges and the continuation.
        let validate = |side: &Located<'_>| {
            if self.function_scope {
                side.object
                    .instruction_starts(&side.function, edit.clone())?;
            }
            window::check(side, domain.clone())
        };
        validate(&left)?;
        let terminal = left
            .object
            .terminal_call(&left.function, domain.start, domain.len())?;
        let data = if terminal.is_none() {
            left.object
                .terminal_data(&left.function, domain.start, domain.len())?
        } else {
            None
        };
        if self.function_scope
            && (terminal.is_some()
                || data.is_some()
                || (left.object.isa == Isa::Rv64 && left.object.flags & 1 != 0))
        {
            return Err(
                "function replay requires a canonical leaf without terminal relocation".into(),
            );
        }
        let branches = if terminal.is_some() || data.is_some() {
            Vec::new()
        } else {
            left.object
                .local_branches(&left.function, domain.start, domain.len())?
        };
        let local = !branches.is_empty();
        let isa = left.object.isa;

        let base = left.member_offset + left.function.file.start;
        let code_region = base + domain.start..base + domain.end;
        let begin = base + self.offset;
        let window = begin..begin + size;
        let mut patched = original.clone();
        let mut pair = None;
        if let Some(path) = &self.patched {
            let code = padded(
                read_candidate(&self.candidate, &selected, isa, left.object.flags)?,
                size,
                isa,
                left.object.flags,
            )?;
            patched[window.clone()].copy_from_slice(&code);
            if path.exists() {
                return Err(format!("output already exists: {}", path.display()));
            }
        } else {
            let candidate =
                selector(&self.candidate).ok_or("a source candidate requires --patched")?;
            patched = read(candidate.file)?;
            let right = locate(&patched, &candidate)?;
            if !self.compare_functions && terminal.is_none() && data.is_none() {
                right
                    .object
                    .local_branches(&right.function, domain.start, domain.len())?;
            }
            if self.compare_functions {
                if right.object.isa != isa
                    || right.function.offset != left.function.offset
                    || !left.function.relocations.is_empty()
                    || !right.function.relocations.is_empty()
                    || right.function.bytes.is_empty()
                    || right.function.bytes.len() % (if isa == Isa::Thumb { 2 } else { 4 }) != 0
                    || (isa == Isa::Rv64 && right.object.flags & 1 != 0)
                {
                    return Err("independent comparison requires relocation-free functions at matching section offsets and compatible instruction widths".into());
                }
                window::check(&right, 0..right.function.bytes.len())?;
                pair = Some((
                    bind_pair(&left, &right, &original, &patched),
                    right.function.bytes.to_vec(),
                ));
            } else if right.object.isa != isa
                || right.member_offset != left.member_offset
                || right.function.section != left.function.section
                || right.function.offset != left.function.offset
                || right.function.file != left.function.file
            {
                return Err("in-place object or archive layout differs".into());
            }
        }
        if !self.compare_functions
            && (patched.len() != original.len()
                || original[..window.start] != patched[..window.start]
                || original[window.end..] != patched[window.end..])
        {
            return Err("files differ outside the selected region".into());
        }
        if !self.compare_functions {
            validate(&locate(&patched, &selected)?)?;
        }
        let mut old_code = original[code_region.clone()].to_vec();
        let mut new_code = pair.as_ref().map_or_else(
            || patched[code_region.clone()].to_vec(),
            |(_, code)| code.clone(),
        );
        let changed = old_code != new_code;
        for branch in &branches {
            branch.normalize(&mut old_code)?;
            branch.normalize(&mut new_code)?;
        }
        let proof = crate::deployment::relocatable::ImagePair {
            isa,
            left: &old_code,
            right: &new_code,
            offset: left.function.offset + domain.start as u64,
            compressed: isa == Isa::Rv64 && left.object.flags & 1 != 0,
            terminal,
            data,
            local,
        }
        .prove(
            self.cert.as_deref(),
            self.lemmas.is_some(),
            self.function_scope,
            self.refinement,
        )?;
        let canonical = proof.canonical;
        let mixed_block = proof.mixed_block;
        let member_range = left.member_range();
        let mut module = if let Some((binding, _)) = pair {
            binding
        } else {
            bind_object(
                &original,
                &patched,
                &member_range,
                &window,
                &code_region,
                isa,
                (
                    left.function.section,
                    left.function.offset + domain.start as u64,
                    if terminal.is_some() {
                        RelocationBinding::TerminalCall
                    } else if data.is_some() {
                        RelocationBinding::TerminalData
                    } else if local {
                        RelocationBinding::LocalBranch
                    } else {
                        RelocationBinding::Plain
                    },
                ),
            )
        };
        module.insert_str(0, proof.imports);
        let mut semantic = proof
            .semantic
            .replace("WINDOW_SIZE", &domain.len().to_string());
        if self.compare_functions {
            semantic = semantic.replace("in_place", "selected_sections");
        }
        if local {
            for (section, rules) in [("originalSection", "localL"), ("patchedSection", "localR")] {
                for binding in ["check", "Holds"] {
                    semantic = semantic.replace(
                        &format!("Relocatable.{binding} {section}"),
                        &format!("LocalBranch.{binding} {section} {rules}"),
                    );
                }
            }
            semantic = semantic.replace("Relocatable.inMem", "LocalBranch.inMem");
        }
        let statement = semantic
            .split_once("\ntheorem deployed_equiv")
            .and_then(|(_, after)| {
                after
                    .split_once(" :=")
                    .map(|(statement, _)| statement.trim())
            })
            .ok_or("missing generated object theorem statement")?;
        let decide = nocompiler_proof::axioms::decide_tactic();
        module = module.replace("native_decide", decide);
        let semantic_for_mode = semantic.replace("native_decide", decide);
        let mut hand_workspace = None;
        if let Some(file) = self.lemmas.as_deref() {
            use crate::checker::general::{goals_head, load_goals_from};

            let tmp = nocompiler_proof::lean_runtime::workspace("nocompiler-object-goals-", None)
                .map_err(|e| e.to_string())?;
            let goals = load_goals_from(file, nocompiler_proof::axioms::kernel_only(), tmp.path())?;
            if goals.is_empty() || goals.iter().any(|goal| !goal.proof.proved()) {
                return Err(
                    "the object proof requires at least one proved goal in --lemmas".into(),
                );
            }
            module.insert_str(0, "import NoCompiler.ISA.Armv7EM.Rel.Hand\n");
            module.push_str("\nopen NoCompiler.Rel\n");
            module = goals_head(&module, &goals)?;
            hand_workspace = Some(tmp);
        }
        module.push_str(&semantic_for_mode);
        if let Some(dir) = &self.keep {
            fs::create_dir_all(dir).map_err(|e| e.to_string())?;
            if let Some(tmp) = &hand_workspace {
                for relative in crate::api::reuse::local_imports(&module) {
                    let source_path = Path::new(&relative).with_extension("lean");
                    let dest = dir.join(&source_path);
                    if let Some(parent) = dest.parent() {
                        fs::create_dir_all(parent).map_err(|e| e.to_string())?;
                    }
                    let source = fs::read(tmp.path().join("hand").join(source_path))
                        .map_err(|e| e.to_string())?;
                    write_new(&dest, &source)?;
                }
            }
            write_new(&dir.join("ObjectProof.lean"), module.as_bytes())?;
        }
        let lean_dir = self
            .lean_dir
            .unwrap_or_else(nocompiler_proof::lean_dir::default_lean_dir);
        let memory = crate::equivalence::env_or("REL_MEM", "4G");
        let wall = crate::equivalence::env_or("REL_TIMEOUT", "3600")
            .parse()
            .unwrap_or(3600);
        let deadline = (wall != 0).then_some(wall);
        let limits = nocompiler_proof::lean_runtime::Limits {
            wall_secs: deadline,
            scope_secs: deadline,
            memory: Some(&memory),
            ..Default::default()
        };
        let axioms = nocompiler_proof::axioms::run_lean_with_imports(
            &lean_dir,
            &module,
            "ObjectProof.deployed_equiv",
            limits,
            hand_workspace
                .as_ref()
                .map(|t| t.path().join("hand"))
                .as_deref(),
        )?;
        if let Some(path) = &self.patched {
            write_new(path, &patched)?;
        }
        let contextual = self.function_scope && canonical && changed;
        println!(
            "{}",
            json!({
                "hand_proof_check": hand_workspace.as_ref().filter(|t|t.path().join("hand/NcCheck/Proof.olean").is_file()).map(|_| if crate::checker::general::independent_audit(nocompiler_proof::axioms::kernel_only()) {"independent"}else{"local"}),
                "outside_window_verified": !self.compare_functions,
                "status": if !changed { "unchanged" } else if terminal.is_some() { "proved-boundary" } else if contextual { "function-proved" } else { "region-proved" },
                "optimization_verified": false,
                "scope": if terminal.is_some() { "relocatable-call-boundary" } else if contextual { "relocatable-function" } else { "relocatable-region" },
                "isa": format!("{isa:?}"),
                "member": left.member, "function": selected.function, "offset": self.offset, "size": size,
                "resolved_local_relocations": branches.len(),
                "terminal_call_relocation": terminal.is_some(),
                "terminal_data_relocation": data.is_some(),
                "mode": if nocompiler_proof::axioms::kernel_only() { "kernel" } else { "native" },
                "redistribution_verified": false,
                "checker": if canonical { "relational-path" } else if mixed_block { "relational-mixed-block" }
                    else { "reflexive" },
                "total_function_equivalence": false,
                "entry_and_live_out_verified": contextual,
                "original_run_implies_candidate_run": self.refinement,
                "independent_placements": self.function_scope,
                "candidate_return_verified": self.refinement,
                "proof_domain": [domain.start,domain.end],
                "covers_whole_function": domain.start == 0 && domain.end == left.function.bytes.len(),
                "theorem": "ObjectProof.deployed_equiv", "theorem_statement": statement, "axioms": axioms,
                "sha256": format!("{:x}", Sha256::digest(&patched)),
            })
        );
        Ok(())
    }

    pub fn run(self) -> ExitCode {
        match self.prove() {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("equiv prove: {error}");
                ExitCode::from(1)
            }
        }
    }
}
