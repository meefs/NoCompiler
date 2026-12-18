//! Decode the selected function at its link address or a section-relative entry.
use crate::{
    deployment::{image, relocatable as object},
    equivalence::Side,
};
use nocompiler_format::relocatable::Isa;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

pub(crate) fn source(selector: &str, file: &str) -> Result<String, String> {
    let name = if let Some(obj) = object::selector(selector) {
        obj.function
    } else {
        let (path, name) = selector.split_once(':').ok_or("expected FILE:FUNCTION")?;
        if image::elf_path(selector) != Some(path) || name.contains(':') || name.is_empty() {
            return Err("typed image inputs must select whole named functions".into());
        }
        name
    };
    if !file.ends_with(".s") || file.contains([':', ',']) || name.contains([',', ':']) {
        return Err("expected --annotations LEFT.s,RIGHT.s".into());
    }
    Ok(format!("{file}:{name}"))
}

fn bytes(s: &Side) -> Result<Vec<u8>, String> {
    if s.size == 0 || !s.callees.is_empty() {
        return Err("typed image comparison requires a nonempty standalone function".into());
    }
    if !s.halfwords.is_empty() {
        if s.base != s.entry || s.size != s.halfwords.len() as u64 * 2 {
            return Err("unexpected Thumb extent".into());
        }
        return Ok(s.halfwords.iter().flat_map(|h| h.to_le_bytes()).collect());
    }
    let start = s.entry.checked_sub(s.base).ok_or("invalid entry")?;
    let end = start.checked_add(s.size).ok_or("function range overflow")?;
    if start % 4 != 0 || end % 4 != 0 {
        return Err("expected whole instruction words".into());
    }
    let words = s
        .words
        .get((start / 4) as usize..(end / 4) as usize)
        .ok_or("typed function outside image")?;
    Ok(words.iter().flat_map(|w| w.to_le_bytes()).collect())
}

fn check_pin(name: &str, digest: &str) -> Result<(), String> {
    match std::env::var_os(name) {
        Some(pin) if pin.to_str() != Some(digest) => {
            Err(format!("input does not match trusted {name}"))
        }
        None if std::env::var_os("NOCOMPILER_AUDIT_HAND").is_some() => {
            Err(format!("independent verification requires trusted {name}"))
        }
        _ => Ok(()),
    }
}

pub(crate) fn annotated(
    selector: &str,
    annotations: &str,
    tag: &str,
    tmp: &std::path::Path,
    approx: bool,
) -> Result<(Side, Value, String), String> {
    let (file, name) = annotations
        .rsplit_once(':')
        .ok_or("expected annotation selector")?;
    let source = object::read(file)?;
    let digest_source = format!("{:x}", Sha256::digest(&source));
    if tag == "left" {
        check_pin("NOCOMPILER_ANNOTATIONS_SHA256", &digest_source)?;
    }
    let snapshot = tmp.join(format!("{tag}-annotations.s"));
    std::fs::write(&snapshot, &source).map_err(|e| e.to_string())?;
    let mut s = crate::equivalence::side(&format!("{}:{name}", snapshot.display()), tag, tmp)?;

    if crate::isa::armv7em::is_thumb(&s) {
        crate::isa::armv7em::export(&mut s, tag, tmp)?;
    }
    if s.export.is_none() {
        return Err(format!("{selector}: missing typed export for {}", s.src));
    }
    let expected = bytes(&s)?;
    let machine = if crate::isa::armv7em::is_thumb(&s) {
        Isa::Thumb
    } else if crate::isa::aarch64::is_a64(&s) {
        Isa::AArch64
    } else {
        Isa::Rv64
    };
    let side = if tag == "left" { "L" } else { "R" };
    let path = tmp.join(format!("artifact-{side}.bin"));
    let Artifact {
        digest,
        entry,
        code,
        parse,
        offset,
        isa,
        name,
    } = artifact(selector, side, &path)?;
    if isa != machine || name != s.func || code != expected {
        return Err(format!("{selector}: typed function bytes or target differ"));
    }
    if tag == "left" {
        check_pin("NOCOMPILER_ORIGINAL_SHA256", &digest)?;
    }
    let width = if machine == Isa::Thumb { 2 } else { 4 };
    if entry % width != 0
        || entry.checked_add(s.size).is_none()
        || (machine == Isa::Thumb && entry + s.size > u32::MAX as u64)
    {
        return Err("invalid typed code placement".into());
    }
    let previous = s.entry;
    s.labels.retain(|_, pc| {
        if let Some(off) = pc.checked_sub(previous).filter(|v| *v <= s.size) {
            *pc = entry + off;
            true
        } else {
            false
        }
    });
    s.entry = entry;
    s.base = entry;
    if machine == Isa::Thumb {
        s.halfwords = code
            .chunks_exact(2)
            .map(|h| u16::from_le_bytes([h[0], h[1]]))
            .collect();
    } else {
        s.words = code
            .chunks_exact(4)
            .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
            .collect();
    }
    // Integer typed observations do not compare vector or FP results.
    if !approx
        && s.words.iter().any(|w| match machine {
            Isa::AArch64 => {
                matches!((w >> 25) & 15, 7 | 15) || ((w >> 25) & 5 == 4 && (w >> 26) & 1 == 1)
            }
            Isa::Rv64 => matches!(w & 127, 7 | 39 | 67 | 71 | 75 | 79 | 83 | 87),
            _ => true,
        })
    {
        return Err("typed integer observation does not cover FP/SIMD instructions".into());
    }
    let binding = json!({"selector":selector,"typed_source_sha256":digest_source,"sha256":digest,"function_sha256":format!("{:x}",Sha256::digest(&code)),
        "typed_source":file,"proof_entry":entry,"size":s.size});
    let path = serde_json::to_string(path.to_str().ok_or("invalid snapshot path")?)
        .map_err(|e| e.to_string())?;
    let bytes = if machine == Isa::Thumb {
        "thumbBytes"
    } else {
        "rvBytes"
    };
    let check = format!("({parse}).any fun src => src.check ({bytes} {offset} code{side})");
    let defs = format!(
        "\ndef input{side} : ByteArray := elf_file {path}\nopen NoCompiler.Deployment.Binding in\ndef binds{side} : Bool :=\n  {check}\n"
    );
    Ok((s, binding, defs))
}

pub(crate) struct Artifact {
    pub digest: String,
    pub entry: u64,
    pub code: Vec<u8>,
    pub parse: String,
    pub offset: u64,
    pub isa: Isa,
    pub name: String,
}

/// Snapshot and generate the same Lean binding for initial proof and later reuse.
pub(crate) fn artifact(
    selector: &str,
    side: &str,
    path: &std::path::Path,
) -> Result<Artifact, String> {
    let parse;
    let offset;
    let machine;
    let name;
    let (digest, entry, code) = if let Some(obj) = object::selector(selector) {
        let data = object::read(obj.file)?;
        let found = object::locate(&data, &obj)?;
        if !found.function.relocations.is_empty() {
            return Err(format!("{selector}: unresolved section relocations"));
        }
        machine = found.object.isa;
        name = found.function.name.to_string();
        let std::ops::Range { start, end } = found.member_range();
        let section = found.function.section;
        let off = found.function.offset;
        let target = match machine {
            Isa::Thumb => "thumb",
            Isa::AArch64 => "aarch64",
            Isa::Rv64 => "rv64",
        };
        std::fs::write(path, &data).map_err(|e| e.to_string())?;
        offset = off;
        parse = format!(
            "(Relocatable.parse (input{side}.extract {start} {end}) .{target} {section}).map CodeSource.reloc"
        );
        (
            format!("{:x}", Sha256::digest(&data)),
            0,
            found.function.bytes.to_vec(),
        )
    } else {
        let selected = image::elf_side(selector).ok_or("expected a named ELF function")??;
        let thumb = crate::isa::armv7em::is_thumb(&selected);
        if !thumb {
            let found = image::enclosing_function(&selected)?;
            if selected.entry != found.entry
                || selected.size != found.size
                || selected.func != found.func
            {
                return Err(format!("{selector}: expected the complete named function"));
            }
        }
        let code = bytes(&selected)?;
        machine = if thumb {
            Isa::Thumb
        } else if crate::isa::aarch64::is_a64(&selected) {
            Isa::AArch64
        } else {
            Isa::Rv64
        };
        name = selected.func.clone();
        let data = object::read(image::elf_path(selector).ok_or("expected ELF path")?)?;
        if format!("{:x}", Sha256::digest(&data)) != selected.elf_sha256 {
            return Err("ELF changed during typed extraction".into());
        }
        std::fs::write(path, &data).map_err(|e| e.to_string())?;
        offset = selected.entry;
        parse = format!(
            "(NoCompiler.Deployment.ELF.Image.parse input{side}).map CodeSource.executable"
        );
        (selected.elf_sha256, selected.entry, code)
    };
    Ok(Artifact {
        digest,
        entry,
        code,
        parse,
        offset,
        isa: machine,
        name,
    })
}
