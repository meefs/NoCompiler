use crate::{Result, RustArgs, target::Target};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

pub const TOOLCHAIN: &str = "nightly-2026-09-17";

pub fn flags(target: Target, debug: bool) -> Vec<&'static str> {
    target.rust_flags(debug)
}

pub fn output(command: &mut Command) -> Result<String> {
    let result = command.output().map_err(|error| {
        format!(
            "failed to run {}: {error}",
            command.get_program().to_string_lossy()
        )
    })?;
    if !result.status.success() {
        return Err(format!(
            "{command:?}: {}\n{}",
            result.status,
            String::from_utf8_lossy(&result.stderr)
        )
        .into());
    }
    Ok(String::from_utf8(result.stdout)?)
}
pub type Symbols = BTreeMap<String, (u64, u64)>;
pub struct Build {
    pub assembly: String,
    pub image: PathBuf,
    pub symbols: Symbols,
    pub version: String,
    /// Resolved target triple used by the build.
    pub target_triple: String,
    pub llvm_hints: crate::llvm::Hints,
    /// Functions the compiler marks as never returning to their caller.
    pub noreturn: std::collections::BTreeSet<String>,
    /// Dependency crates compiled in the checked profile.
    pub dependencies: Dependencies,
    /// `annotate` strings on functions, by function.
    pub annotations: BTreeMap<String, Vec<String>>,
    /// Thumb: the static data each function reaches (its own and its callees'), lent by its
    /// contract (`thumb_data`).
    pub data: BTreeMap<String, std::collections::BTreeSet<crate::thumb_data::Global>>,
    /// Thumb: the callees each function's `blx` may reach (`thumb_data::indirect`).
    pub indirect: BTreeMap<String, std::collections::BTreeSet<String>>,
    /// Thumb: the data symbols of the image by name (`thumb_data::data_symbols`).
    pub globals: BTreeMap<String, crate::thumb_data::Global>,
}

#[derive(Default)]
pub struct Dependencies {
    /// The assembly of each dependency crate.
    pub assembly: Vec<String>,
    /// `path \t symbol \t layout` rows for the dependencies' monomorphic functions.
    pub layouts: Vec<String>,
    /// `path \t symbol \t reason` rows for functions without a supported layout.
    pub unsupported: Vec<String>,
}

/// Assembly, IR and layouts the rustc adapter wrote for the dependency crates.
fn dependencies(
    sysroot: &Path,
    deps: &Path,
    abi: &Path,
    noreturn: &mut std::collections::BTreeSet<String>,
) -> Result<Dependencies> {
    let mut result = Dependencies::default();
    // Cargo places each unit's outputs below the profile directory.
    let mut files = vec![];
    let mut todo = vec![deps.to_owned()];
    while let Some(directory) = todo.pop() {
        for entry in fs::read_dir(&directory).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.is_dir() {
                todo.push(path);
            } else {
                files.push(path);
            }
        }
    }
    files.sort();
    for path in files {
        match path.extension().and_then(|e| e.to_str()) {
            Some("s") => result.assembly.push(fs::read_to_string(&path)?),
            Some("ll") => noreturn.extend(crate::llvm_ir::noreturn_functions(
                sysroot,
                &fs::read_to_string(&path)?,
            )?),
            _ => {}
        }
    }
    let mut rows: Vec<_> = fs::read_dir(abi)
        .into_iter()
        .flatten()
        .filter_map(|entry| Some(entry.ok()?.path()))
        .collect();
    rows.sort();
    for path in rows {
        let rows = fs::read_to_string(&path)?;
        let rows = rows.lines().map(str::to_owned);
        match path.extension().and_then(|e| e.to_str()) {
            Some("tsv") => result.layouts.extend(rows),
            Some("unsupported") => result.unsupported.extend(rows),
            _ => {}
        }
    }
    Ok(result)
}
pub fn toolchain() -> Result<(String, PathBuf, PathBuf)> {
    let pin = format!("+{TOOLCHAIN}");
    let sysroot = output(Command::new("rustc").args([&pin, "--print", "sysroot"]))?;
    let sysroot = PathBuf::from(sysroot.trim());
    let version = output(Command::new("rustc").args([&pin, "-vV"]))?;
    let host = version
        .lines()
        .find_map(|l| l.strip_prefix("host: "))
        .ok_or("rustc did not report a host")?;
    let bin = sysroot.join("lib/rustlib").join(host).join("bin");
    Ok((version, sysroot, bin))
}

/// Pick an installed rustup target triple matching `target`, or report how to install it.
pub fn resolve_rust_target(sysroot: &Path, target: Target) -> Result<&'static str> {
    let rustlib = sysroot.join("lib/rustlib");
    for &candidate in target.rust_target_candidates() {
        if rustlib.join(candidate).is_dir() {
            return Ok(candidate);
        }
    }
    let primary = target.rust_target();
    Err(format!(
        "Rust target {primary} is not installed for {TOOLCHAIN}; \
         install it with `rustup +{TOOLCHAIN} target add {primary}`"
    )
    .into())
}

/// `order`: a file of symbols that the linker places first and in this order.
pub fn compile(
    args: &RustArgs,
    debug: bool,
    functions: &[String],
    dir: &Path,
    order: Option<&Path>,
    target: Target,
) -> Result<Build> {
    let pin = format!("+{TOOLCHAIN}");
    let (version, sysroot, llvm_bin) = toolchain()?;
    let rust_target = resolve_rust_target(&sysroot, target)?;
    let driver_source = dir.join("capture.rs");
    fs::write(&driver_source, include_str!("rustc_driver.rs"))?;
    fs::write(dir.join("capture_mir.rs"), include_str!("capture_mir.rs"))?;
    fs::write(dir.join("contract_ir.rs"), include_str!("contract_ir.rs"))?;
    fs::write(dir.join("abi.rs"), include_str!("abi.rs"))?;
    let driver = dir.join("capture-rustc");
    let lib = sysroot.join("lib");
    output(
        Command::new("rustc")
            .args([&pin, "--edition=2024", "-C", "opt-level=2", "-L"])
            .arg(format!("native={}", lib.display()))
            .args([
                "-C",
                &format!("link-arg=-Wl,-rpath,{}", lib.display()),
                "-o",
            ])
            .arg(&driver)
            .arg(&driver_source),
    )?;
    let assembly = dir.join("rustc.s");
    let llvm_ir = dir.join("rustc.ll");
    // The IR records function attributes such as `noreturn` for every callee.
    let emit = format!(
        "--emit=asm={},llvm-ir={}",
        assembly.display(),
        llvm_ir.display()
    );
    let mut command = Command::new("cargo");
    command
        .args([&pin, "rustc", "--manifest-path"])
        .arg(&args.manifest_path)
        .args(["--target", rust_target, "--target-dir"])
        .arg(dir.join("target"))
        .args([
            "--profile",
            &args.profile,
            "--bin",
            &args.bin,
            "--message-format=json",
        ]);
    if let Some(package) = &args.package {
        command.args(["--package", package]);
    }
    if !args.features.is_empty() {
        command.arg("--features").arg(args.features.join(","));
    }
    for (enabled, flag) in [
        (args.no_default_features, "--no-default-features"),
        (args.all_features, "--all-features"),
        (args.locked, "--locked"),
    ] {
        if enabled {
            command.arg(flag);
        }
    }
    let result = command
        .args(["--", "--nocompiler-capture", &emit])
        .args(flags(target, debug))
        .args(order.map(|path| format!("-Clink-arg=--symbol-ordering-file={}", path.display())))
        .env("RUSTC_WRAPPER", &driver)
        .env("RUSTC_WORKSPACE_WRAPPER", "")
        .env("RUSTC", sysroot.join("bin/rustc"))
        .env("NOCOMPILER_CAPTURE_PATH", dir)
        .env("NOCOMPILER_CAPTURE_TARGETS", functions.join("\n"))
        .env("NOCOMPILER_RUST_SYSROOT", &sysroot)
        .env("NOCOMPILER_TARGET", target.as_str())
        .env("NOCOMPILER_RUST_TARGET", rust_target)
        .stderr(Stdio::inherit())
        .output()?;
    let mut executables = vec![];
    let mut artifacts = vec![];
    for line in String::from_utf8(result.stdout)?.lines() {
        let event: Value = serde_json::from_str(line)?;
        if event["reason"] == "compiler-message" {
            if let Some(msg) = event["message"]["rendered"]
                .as_str()
                .or_else(|| event["message"]["message"].as_str())
            {
                eprint!("{msg}");
            }
        } else if event["reason"] == "compiler-artifact" {
            artifacts.push(json!({
                "package_id": event["package_id"],
                "target": event["target"]["name"],
                "kind": event["target"]["kind"],
                "features": event["features"],
                "profile": event["profile"],
            }));
            if event["target"]["name"] == args.bin
                && event["target"]["kind"]
                    .as_array()
                    .is_some_and(|v| v.iter().any(|x| x == "bin"))
                && let Some(path) = event["executable"].as_str()
            {
                executables.push(path.to_owned());
            }
        }
    }
    if !result.status.success() {
        return Err(format!("Cargo build {}", result.status).into());
    }
    let [path] = executables.as_slice() else {
        return Err("Cargo did not produce exactly one selected executable".into());
    };
    crate::write_json(
        &dir.join("cargo-build.json"),
        &json!({"artifacts": artifacts}),
    )?;
    let image = dir.join("linked.elf");
    fs::copy(path, &image)?;
    let llvm_hints = if args.llvm_hints {
        crate::llvm::capture(&sysroot, &llvm_bin, &llvm_ir, dir, target)?
    } else {
        crate::llvm::Hints::default()
    };
    let symbols = symbols(&llvm_bin, &image)?;
    let mut noreturn =
        crate::llvm_ir::noreturn_functions(&sysroot, &fs::read_to_string(&llvm_ir)?)?;
    let profile = match args.profile.as_str() {
        "dev" | "test" => "debug",
        "bench" => "release",
        other => other,
    };
    let dependencies = dependencies(
        &sysroot,
        &dir.join("target").join(rust_target).join(profile),
        &dir.join("dependency-abi"),
        &mut noreturn,
    )?;
    Ok(Build {
        assembly: fs::read_to_string(assembly)?,
        noreturn,
        dependencies,
        annotations: BTreeMap::new(),
        llvm_hints,
        image,
        symbols,
        version: version.lines().next().unwrap_or_default().into(),
        target_triple: rust_target.into(),
        data: Default::default(),
        indirect: Default::default(),
        globals: Default::default(),
    })
}

pub fn symbols(llvm_bin: &Path, image: &Path) -> Result<Symbols> {
    Ok(text_symbols(&symbol_table(llvm_bin, image)?))
}

pub fn symbol_table(llvm_bin: &Path, image: &Path) -> Result<String> {
    let nm = llvm_bin.join("llvm-nm");
    output(
        Command::new(nm)
            .args(["--defined-only", "--format=posix"])
            .arg(image),
    )
}

pub fn text_symbols(table: &str) -> Symbols {
    table
        .lines()
        .filter_map(|line| {
            let mut fields = line.split_whitespace();
            let name = fields.next()?;
            // `W`: a weak definition is the one the image links when no strong one is there
            if !matches!(fields.next()?, "T" | "t" | "W") {
                return None;
            }
            Some((
                name.into(),
                (
                    u64::from_str_radix(fields.next()?, 16).ok()?,
                    u64::from_str_radix(fields.next()?, 16).ok()?,
                ),
            ))
        })
        .collect()
}

pub fn trace(
    tool: &Path,
    image: &Path,
    linked: &Symbols,
    targets: &BTreeMap<String, String>,
    target: Target,
) -> Result<Value> {
    let step = target.trace_step();
    let step_u64 = step as u64;
    let mut addresses = BTreeMap::<u64, Vec<&str>>::new();
    for (path, name) in targets {
        if let Some(&(raw_start, size)) = linked.get(name) {
            let start = if target == Target::Thumb {
                raw_start & !1
            } else {
                raw_start
            };
            let end = start.checked_add(size).ok_or("symbol range overflows")?;
            for address in (start..end).step_by(step) {
                addresses.entry(address).or_default().push(path);
            }
        }
    }
    let mut traces = BTreeMap::<String, Vec<Value>>::new();
    if addresses.is_empty() {
        return Ok(json!(traces));
    }
    let mut child = Command::new(tool)
        .args(["--inlines", "--output-style=JSON", "--obj"])
        .arg(image)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let mut input = child
        .stdin
        .take()
        .ok_or("could not open symbolizer stdin")?;
    let request: String = addresses
        .keys()
        .map(|addr| format!("{addr:#x}\n"))
        .collect();
    let writer = std::thread::spawn(move || input.write_all(request.as_bytes()));
    let output = child.wait_with_output()?;
    writer
        .join()
        .map_err(|_| "symbolizer input thread failed")??;
    if !output.status.success() {
        return Err(format!("symbolizer {}", output.status).into());
    }
    for line in String::from_utf8(output.stdout)?.lines() {
        let event: Value = serde_json::from_str(line)?;
        let Some(frames) = event["Symbol"].as_array().filter(|frames| frames.len() > 1) else {
            continue;
        };
        let addr = u64::from_str_radix(
            event["Address"]
                .as_str()
                .ok_or("missing DWARF address")?
                .trim_start_matches("0x"),
            16,
        )?;
        let stack:Vec<_>=frames.iter().map(|f|json!({"function":f["FunctionName"],"file":f["FileName"],"line":f["Line"],"column":f["Column"]})).collect();
        let Some(paths) = addresses.get(&addr) else {
            return Err("unexpected DWARF address".into());
        };
        for path in paths {
            let ranges = traces.entry((*path).into()).or_default();
            if let Some(last) = ranges.last_mut()
                && last["end"] == addr
                && last["frames"].as_array() == Some(&stack)
            {
                last["end"] = json!(addr + step_u64);
            } else {
                ranges.push(json!({"start":addr,"end":addr+step_u64,"frames":stack}));
            }
        }
    }
    Ok(json!(traces))
}
