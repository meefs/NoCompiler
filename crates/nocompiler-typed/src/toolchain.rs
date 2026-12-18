//! The assembler/linker toolchain and settings shared by the checkers' drivers (moved from
//! `nocompiler-rel`: prove.rs, deployment/image.rs, cli.rs).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The memory-safety checker's command line: `nocompiler safe` when this is the unified
/// `nocompiler` (no other binary needed), else the `nocompiler-typed` binary
/// (`NOCOMPILER_TYPED`, or next to this one). The error names what is missing.
pub fn typed_command() -> Result<Command, String> {
    let me = std::env::current_exe().map_err(|e| e.to_string())?;
    let name = me
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    if !name.starts_with("nocompiler-rel") {
        let mut c = Command::new(&me);
        c.arg("safe");
        return Ok(c);
    }
    let ck = checker();
    if ck.exists() {
        Ok(Command::new(ck))
    } else {
        Err(ck.display().to_string())
    }
}

/// The source tree: `NOCOMPILER_ROOT`, else the checkout this binary was built from. A released
/// or `cargo install`ed binary was built somewhere that does not exist here, so a path that does
/// not canonicalize is returned as it is rather than unwrapped; its callers only join onto it
/// and strip it as a prefix.
pub fn root() -> PathBuf {
    if let Some(r) = std::env::var_os("NOCOMPILER_ROOT") {
        return r.into();
    }
    let built_in = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    built_in.canonicalize().unwrap_or(built_in)
}

pub fn lean_dir() -> PathBuf {
    let dir = env_or("REL_LEAN_DIR", "");
    if dir.is_empty() {
        nocompiler_proof::lean_dir::default_lean_dir()
    } else {
        dir.into()
    }
}

/// Settings given as flags (`--mem 8G` sets `REL_MEM`); they take precedence over the
/// environment.
pub static SETTINGS: std::sync::Mutex<BTreeMap<String, String>> =
    std::sync::Mutex::new(BTreeMap::new());

/// The setting `k`: a flag's value, else the environment variable `k`, else `d`.
pub fn env_or(k: &str, d: &str) -> String {
    if let Some(v) = SETTINGS.lock().ok().and_then(|s| s.get(k).cloned()) {
        return v;
    }
    std::env::var(k).unwrap_or_else(|_| d.to_string())
}

pub fn set_setting(k: &str, v: String) {
    if let Ok(mut s) = SETTINGS.lock() {
        s.insert(k.to_string(), v);
    }
}

pub fn which(p: &str) -> Option<PathBuf> {
    std::env::var_os("PATH").and_then(|ps| {
        std::env::split_paths(&ps)
            .map(|d| d.join(p))
            .find(|f| f.is_file())
    })
}

pub const CFLAGS: [&str; 5] = [
    "--target=riscv64-unknown-elf",
    "-march=rv64im_zba_zbb",
    "-mabi=lp64",
    "-mno-relax",
    "-c",
];

/// The flags for an AArch64 file (`crate::target`): the same pipeline, the other
/// target, with the assembler accepting the instructions of nocompiler's extension layer (dot
/// product, FEAT_DotProd: clang's assembler takes it only from `-march`, not from a directive).
/// Every other instruction assembles to the same word.
pub const A64_CFLAGS: [&str; 3] = [
    "--target=aarch64-unknown-elf",
    "-march=armv8.2-a+dotprod",
    "-c",
];

pub const THUMB_CFLAGS: [&str; 5] = [
    "--target=thumbv7em-none-eabi",
    "-mcpu=cortex-m4",
    "-mthumb",
    "-mfloat-abi=soft",
    "-c",
];

/// The target of an assembly file: `--target` (REL_TARGET), else recognised from its text.
pub fn target_of(text: &str) -> Option<crate::target::Target> {
    let env = env_or("REL_TARGET", "");
    if !env.is_empty()
        && let Some(t) = crate::target::Target::parse(&env)
    {
        return Some(t);
    }
    crate::target::Target::detect(text)
}

/// The assembler flags for a typed assembly file's target, recognised from its text.
pub fn cflags_for(text: &str) -> &'static [&'static str] {
    match target_of(text) {
        Some(crate::target::Target::Aarch64) => &A64_CFLAGS,
        Some(crate::target::Target::Thumb) => &THUMB_CFLAGS,
        _ => &CFLAGS,
    }
}

/// The linker flags for a file's target: AArch64 links with `--no-relax`, so that ld.lld
/// keeps `adrp` + `add :lo12:` as written instead of rewriting the pair to `nop` + `adr`
/// (the checker reads the source's instructions; the Lean checker reads the image's).
pub fn ldflags_for(text: &str) -> &'static [&'static str] {
    match target_of(text) {
        Some(crate::target::Target::Aarch64) => &["--no-relax"],
        _ => &[],
    }
}

pub fn clang() -> String {
    env_or("CLANG", "clang")
}

pub fn ld_lld() -> String {
    std::env::var("LD_LLD").unwrap_or_else(|_| {
        if which("ld.lld-20").is_some() {
            "ld.lld-20".into()
        } else {
            "ld.lld".into()
        }
    })
}

pub fn checker() -> PathBuf {
    if let Ok(p) = std::env::var("NOCOMPILER_TYPED") {
        return p.into();
    }
    // next to this binary, else in the source tree's release directory
    let sibling = std::env::current_exe()
        .ok()
        .and_then(|e| e.parent().map(|d| d.join("nocompiler-typed")))
        .filter(|p| p.exists());
    sibling.unwrap_or_else(|| root().join("target/release/nocompiler-typed"))
}

pub fn run(cmd: &mut Command) -> Result<std::process::Output, String> {
    cmd.output().map_err(|e| format!("{cmd:?}: {e}"))
}

/// Link the object (entry `_start` if the file defines it) with a stub `ret` for every symbol it
/// leaves undefined.
pub fn link(text: &str, obj: &Path, elf: &Path, tmp: &Path, stem: &str) -> Result<(), String> {
    let entry: Vec<&str> = if text.lines().any(|l| l.starts_with("_start:")) {
        vec!["-e", "_start"]
    } else {
        vec!["--entry=0"]
    };
    let ob = std::fs::read(obj).map_err(|e| e.to_string())?;
    let is_thumb_obj = ob.get(4) == Some(&1) && ob.get(18..20) == Some(&[40, 0]);
    let undef: Vec<String> = if is_thumb_obj {
        elf32_undef_symbols(&ob)?
    } else {
        let o = nocompiler_format::elf64::Elf::parse(&ob).map_err(|e| e.to_string())?;
        let mut u: Vec<String> = o
            .symbols
            .iter()
            .filter(|s| s.shndx == 0 && !s.name.is_empty() && !s.name.starts_with('.'))
            .map(|s| s.name.clone())
            .collect();
        u.sort();
        u.dedup();
        u
    };
    let mut objs = vec![obj.to_path_buf()];
    if !undef.is_empty() {
        let stub_s = tmp.join(format!("{stem}.stubs.s"));
        let mut s = if is_thumb_obj {
            String::from("    .syntax unified\n    .thumb\n    .text\n")
        } else {
            String::from("    .text\n")
        };
        for u in &undef {
            if is_thumb_obj {
                s.push_str(&format!(
                    "    .p2align 1\n    .globl {u}\n    .thumb_func\n    .type {u},%function\n{u}:\n    bx lr\n"
                ));
            } else {
                s.push_str(&format!(
                    "    .p2align 2\n    .globl {u}\n    .type {u},@function\n{u}:\n    ret\n"
                ));
            }
        }
        std::fs::write(&stub_s, s).map_err(|e| e.to_string())?;
        let stub_o = tmp.join(format!("{stem}.stubs.o"));
        if run(Command::new(clang())
            .args(cflags_for(text))
            .arg(&stub_s)
            .arg("-o")
            .arg(&stub_o))?
        .status
        .success()
        {
            objs.push(stub_o);
        }
    }
    let r = run(Command::new(ld_lld())
        .args(&entry)
        .args(ldflags_for(text))
        .arg("--unresolved-symbols=ignore-all")
        .arg("-o")
        .arg(elf)
        .args(&objs))?;
    if !r.status.success() || !elf.exists() {
        return Err(format!(
            "link failed\n{}",
            String::from_utf8_lossy(&r.stderr)
        ));
    }
    Ok(())
}

use nocompiler_core::reader::{cstr_lossy as cstr, u16_le, u32_le};

/// Parse undefined symbol names from an ELF32 relocatable object (for Thumb stub generation).
pub fn elf32_undef_symbols(bytes: &[u8]) -> Result<Vec<String>, String> {
    if bytes.get(0..4) != Some(b"\x7fELF") || bytes.get(4) != Some(&1) || bytes.get(5) != Some(&1) {
        return Err("not a little-endian ELF32 file".into());
    }
    let bad = || "truncated ELF32".to_string();
    let shoff = u32_le(bytes, 0x20).ok_or_else(bad)? as usize;
    let shentsize = u16_le(bytes, 0x2e).ok_or_else(bad)? as usize;
    let shnum = u16_le(bytes, 0x30).ok_or_else(bad)? as usize;
    let mut secs = Vec::with_capacity(shnum);
    for i in 0..shnum {
        let h = shoff + i * shentsize;
        secs.push((
            u32_le(bytes, h + 4).ok_or_else(bad)?,
            u32_le(bytes, h + 16).ok_or_else(bad)? as usize,
            u32_le(bytes, h + 20).ok_or_else(bad)? as usize,
            u32_le(bytes, h + 24).ok_or_else(bad)? as usize,
        ));
    }
    let mut undef = Vec::new();
    for &(ty, off, size, link) in &secs {
        if ty != 2 {
            continue;
        }
        let str_off = secs.get(link).map(|s| s.1).unwrap_or(0);
        for k in 0..size / 16 {
            let e = off + k * 16;
            let (Some(n), Some(sh)) = (u32_le(bytes, e), u16_le(bytes, e + 14)) else {
                continue;
            };
            if sh == 0 {
                let name = cstr(bytes, str_off + n as usize).unwrap_or_default();
                if !name.is_empty() && !name.starts_with('.') {
                    undef.push(name);
                }
            }
        }
    }
    undef.sort();
    undef.dedup();
    Ok(undef)
}
