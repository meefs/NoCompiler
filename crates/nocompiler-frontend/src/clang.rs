use crate::{Result, build, llvm, target::Target};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

#[derive(clap::Args)]
pub struct ClangArgs {
    /// C or C++ translation unit; repeat for several. Clang selects the language by
    /// file extension. The units are linked into one LLVM module.
    #[arg(long, required = true)]
    pub source: Vec<PathBuf>,
    /// An object or archive to link into the checked image, such as a C library built
    /// for the checked profile. Its functions need contracts (`--extern-contracts`).
    #[arg(long = "link", value_name = "FILE")]
    pub link: Vec<PathBuf>,
    /// The C/C++ compiler.
    #[arg(long, default_value = "clang")]
    compiler: PathBuf,
    /// Add a header search directory.
    #[arg(short = 'I', value_name = "DIR")]
    include: Vec<PathBuf>,
    /// Define a preprocessor macro.
    #[arg(short = 'D', value_name = "MACRO")]
    define: Vec<String>,
    /// Thumb: memory-mapped device blocks, one `NAME BASE SIZE rw|ro` line each (`#` comments).
    /// A function that forms an address inside a block with `movw`/`movt` (or calls one that
    /// does) is lent the whole block by its contract; the checker checks each access against it.
    #[arg(long = "device-regions", value_name = "FILE")]
    pub device_regions: Option<PathBuf>,
    /// Clang optimization level: `1`, `2`, `3`, `s` (size, as most firmware is built) or `z`.
    /// llc stays at `-O3`. `s` and `z` mark the functions `optsize`/`minsize`, which the backend also honours.
    #[arg(long = "opt-level", value_name = "LEVEL", default_value = "2",
          value_parser = ["1", "2", "3", "s", "z"])]
    pub opt_level: String,
    /// Thumb: the processor the checked build is compiled for. `cortex-m4` is ARMv7E-M;
    /// `cortex-m33` is ARMv8-M Mainline with the DSP extension (soft float in both). The Lean
    /// model's ARMv7E-M semantics are the ARMv8-M Mainline semantics of every instruction it
    /// decodes; ARMv8-M-only encodings (security state, `tt`, acquire/release) fail closed.
    #[arg(long = "cpu", value_name = "CPU", default_value = "cortex-m4",
          value_parser = ["cortex-m4", "cortex-m33"])]
    pub cpu: String,
    /// Thumb, `--cpu cortex-m33`: compile with `-mcmse` (a TrustZone secure image). Functions
    /// that use the security extension (`cmse_nonsecure_entry`, `cmse_nonsecure_call`) compile
    /// to `sg`/`bxns`/`blxns`, which the checker refuses.
    #[arg(long = "cmse")]
    pub cmse: bool,
}

impl ClangArgs {
    /// The clang `-target` triple and the processor flags of the checked build.
    fn arch(&self, target: Target) -> (&'static str, Vec<&'static str>) {
        let base = target.clang_arch_flags();
        if target != Target::Thumb {
            return (target.clang_target(), base.to_vec());
        }
        let (triple, cpu) = match self.cpu.as_str() {
            "cortex-m33" => ("thumbv8m.main-none-eabi", "-mcpu=cortex-m33"),
            _ => (target.clang_target(), "-mcpu=cortex-m4"),
        };
        let mut flags: Vec<&'static str> = base
            .iter()
            .map(|flag| {
                if flag.starts_with("-mcpu=") {
                    cpu
                } else {
                    flag
                }
            })
            .collect();
        if self.cmse {
            flags.push("-mcmse");
        }
        (triple, flags)
    }
}

pub fn compile(args: &ClangArgs, debug: bool, dir: &Path, target: Target) -> Result<build::Build> {
    let (_, sysroot, llvm_bin) = build::toolchain()?;
    let version = build::output(Command::new(&args.compiler).arg("--version"))?;
    let ir = dir.join("clang.ll");
    let mut units = vec![];
    for (index, source) in args.source.iter().enumerate() {
        let unit = if args.source.len() == 1 {
            ir.clone()
        } else {
            dir.join(format!("clang-{index}.ll"))
        };
        compile_unit(args, debug, source, &unit, target)?;
        units.push(unit);
    }
    if units.len() > 1 {
        build::output(
            Command::new(llvm_bin.join("llvm-link"))
                .arg("-S")
                .arg("-o")
                .arg(&ir)
                .args(&units),
        )?;
    }

    if target == Target::Thumb {
        // String literals and other private constants (`@.str`, `@__const.f.x`,
        // `@switch.table.f`) are assembler-temporary `.L` labels with no symbol in the image:
        // as internal globals they keep a local symbol with its size and section, and resolve
        // like named static data (`thumb_data`).
        let text = fs::read_to_string(&ir)?;
        fs::write(&ir, crate::thumb_data::private_data_internal(&text))?;
    }
    let assembly = dir.join("clang.s");
    let object = dir.join("clang.o");
    // Use the same backend and options as post-allocation hint capture.
    // The checker compares the selected assembly against the linked ELF.
    for (kind, path) in [("asm", &assembly), ("obj", &object)] {
        build::output(
            Command::new(llvm_bin.join("llc"))
                .args(["-O3", "--asm-verbose=false"])
                .args(target.llc_flags())
                .arg(format!("--filetype={kind}"))
                .arg("-o")
                .arg(path)
                .arg(&ir),
        )?;
    }
    if target == Target::Thumb {
        // Blocks in the order the checkers read loops in (`thumb_layout`): when a function's
        // layout changes, the object is assembled from the laid-out assembly (llc's is kept as
        // clang-llc.s), so the linked image is the code that is checked.
        let (laid_out, changed) = crate::thumb_layout::layout(&fs::read_to_string(&assembly)?);
        if !changed.is_empty() {
            fs::copy(&assembly, dir.join("clang-llc.s"))?;
            fs::write(&assembly, laid_out)?;
            fs::write(dir.join("thumb-layout.txt"), changed.join("\n") + "\n")?;
            let (triple, arch) = args.arch(target);
            build::output(
                Command::new(&args.compiler)
                    .args(["-target", triple])
                    .args(arch.iter().filter(|flag| flag.starts_with("-m")))
                    .args(["-c", "-x", "assembler"])
                    .arg(&assembly)
                    .arg("-o")
                    .arg(&object),
            )?;
        }
    }
    let image = dir.join("linked.elf");
    build::output(
        Command::new(llvm_bin.join("rust-lld"))
            .args(["-flavor", "gnu"])
            .args(target.lld_flags())
            .arg("-o")
            .arg(&image)
            .arg(&object)
            .args(&args.link),
    )?;
    let mut assembly = fs::read_to_string(assembly)?;
    let mut data = BTreeMap::new();
    let mut indirect = BTreeMap::new();
    let mut globals = BTreeMap::new();
    if target == Target::Thumb {
        let nm = build::output(
            Command::new(llvm_bin.join("llvm-nm"))
                .args(["--defined-only", "--print-size", "--format=posix"])
                .arg(&image),
        )?;
        globals = crate::thumb_data::data_symbols(&nm);
        let devices = match &args.device_regions {
            Some(path) => crate::thumb_data::device_regions(&fs::read_to_string(path)?)?,
            None => Vec::new(),
        };
        let contents = crate::thumb_data::Image::read(&fs::read(&image)?, &nm);
        let functions: BTreeMap<String, u64> = contents
            .iter()
            .flat_map(|c| c.functions.iter().map(|(a, n)| (n.clone(), *a)))
            .collect();
        let (resolved, mut uses) =
            crate::thumb_data::resolve(&assembly, &globals, &functions, &devices);
        let calls = crate::thumb_data::calls(&resolved);
        // Function pointers in the data: lent as known read-only words, so a `blx` through one
        // resolves to a callee (`thumb_data::Image::split`).
        // Only a function with such a `blx` borrows the words split out; another (a setter that
        // stores a new pointer) keeps each word in its own mode.
        if let Some(contents) = contents {
            let split = contents.split_all(uses.clone());
            indirect = crate::thumb_data::indirect(&resolved, &split, &contents);
            for (name, globals) in split {
                if indirect.contains_key(&name) {
                    uses.insert(name, globals);
                }
            }
        }
        data =
            crate::thumb_data::reached(&uses, &crate::thumb_data::with_indirect(calls, &indirect));
        assembly = resolved;
    }
    let table = build::symbol_table(&llvm_bin, &image)?;
    let mut llvm_hints = llvm::capture(&sysroot, &llvm_bin, &ir, dir, target)?;
    let mut noreturn = crate::llvm_ir::noreturn_functions(&sysroot, &fs::read_to_string(&ir)?)?;
    if !args.link.is_empty() {
        // A linked strong definition supersedes the local weak body and its ABI hints.
        let obj = build::symbol_table(&llvm_bin, &object)?;
        let weak: std::collections::BTreeSet<_> = obj
            .lines()
            .filter_map(|line| {
                let mut fields = line.split_whitespace();
                let name = fields.next()?;
                (fields.next()? == "W").then_some(name)
            })
            .collect();
        for line in table.lines() {
            let mut fields = line.split_whitespace();
            let Some(name) = fields.next() else { continue };
            if weak.contains(name) && fields.next() == Some("T") {
                llvm_hints.defined.remove(name);
                llvm_hints.entry_layouts.remove(name);
                llvm_hints.layout_unsupported.insert(
                    name.to_owned(),
                    "weak definition overridden by a linked object".into(),
                );
                noreturn.remove(name);
            }
        }
    }
    Ok(build::Build {
        assembly,
        data,
        indirect,
        globals,
        noreturn,
        dependencies: Default::default(),
        annotations: crate::llvm_ir::function_annotations(&sysroot, &fs::read_to_string(&ir)?)?,
        symbols: build::text_symbols(&table),
        llvm_hints,
        image,
        version: version.lines().next().unwrap_or_default().into(),
        target_triple: args.arch(target).0.into(),
    })
}

/// Compile one translation unit to optimized LLVM IR in the checked profile.
fn compile_unit(
    args: &ClangArgs,
    debug: bool,
    source: &Path,
    ir: &Path,
    target: Target,
) -> Result<()> {
    let (triple, arch) = args.arch(target);
    let mut clang = Command::new(&args.compiler);
    clang.args(["-target", triple]).args(arch).args([
        "-ffreestanding",
        "-fno-pic",
        // A switch lowered to a table is a computed jump, outside the checked profile
        // (S1); branch trees are checked like any other conditional code.
        "-fno-jump-tables",
        "-S",
        "-emit-llvm",
        "-fno-discard-value-names",
    ]);
    clang.arg(format!("-O{}", args.opt_level));
    // Debug information describes the parameters' C types; it does not change the code.
    let _ = debug;
    clang.arg("-g");
    for path in &args.include {
        clang.arg("-I").arg(path);
    }
    for definition in &args.define {
        clang.arg("-D").arg(definition);
    }
    build::output(clang.arg("-o").arg(ir).arg("--").arg(source))?;
    Ok(())
}
