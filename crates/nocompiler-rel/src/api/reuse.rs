//! Bind an audited typed function refinement to a pair of static link images.
//! The caller pins the module digest from a trusted build. Importing arbitrary
//! Lean modules is unsafe even when their theorems pass an axiom audit.
use nocompiler_format::relocatable;
use nocompiler_proof::{axioms, lean_dir};
use sha2::{Digest, Sha256};
use std::{fmt::Write, fs, path::Path};

pub struct Link<'a> {
    pub object: &'a Path,
    pub member: Option<&'a str>,
    pub function: &'a str,
    pub image: &'a Path,
    pub entry: u32,
}

/// Identity of the exact bytes snapshotted for Lean. Member and symbol
/// selection use the Rust parser, while Lean checks the selected ranges.
#[derive(Debug, serde::Serialize)]
pub struct BoundImage {
    pub object_sha256: String,
    pub member: Option<String>,
    pub function: String,
    pub section: usize,
    pub offset: u64,
    pub length: usize,
    pub image_sha256: String,
    pub link_entry: u32,
}

/// Audit record, not an authorization to import a module or skip verification.
#[derive(Debug, serde::Serialize)]
pub struct LinkReport {
    pub theorem: &'static str,
    pub property: &'static str,
    pub load_bias: &'static str,
    pub dynamic_relocations_verified: bool,
    pub redistribution_verified: bool,
    pub module_sha256: String,
    pub bundle_sha256: String,
    pub tool_version: &'static str,
    pub lean_toolchain: String,
    pub left: BoundImage,
    pub right: BoundImage,
    pub axioms: Vec<String>,
}

pub(crate) fn bundle_digest(module: &str, hand: &str) -> String {
    format!(
        "{:x}",
        Sha256::digest(format!("Stage2:{module}\nNcCheck.Proof:{hand}"))
    )
}

/// Workspace-local modules referenced by generated relational sources.
pub(crate) fn local_imports(source: &str) -> Vec<String> {
    let mut imports = source
        .lines()
        .filter_map(|line| {
            let module = line.trim().strip_prefix("import ")?;
            if module == "NcCheck.Proof" {
                return Some("NcCheck/Proof.olean".to_owned());
            }
            if module == "RelSHead"
                || module.strip_prefix("RelSPart").is_some_and(|part| {
                    !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit())
                })
            {
                return Some(format!("{module}.olean"));
            }
            let name = module.strip_prefix("NcAutoGoal_")?;
            (!name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'))
                .then(|| format!("{module}.olean"))
        })
        .collect::<Vec<_>>();
    imports.sort();
    imports.dedup();
    imports
}

pub(crate) fn dependency_path(root: &Path, name: &str) -> std::path::PathBuf {
    if name.starts_with("RelS") {
        root.join(name)
    } else {
        root.join("hand").join(name)
    }
}

pub(crate) fn dependency_digest(module: &str, dependencies: &[(String, String)]) -> String {
    if dependencies.is_empty() {
        return module.to_owned();
    }
    if let [(name, digest)] = dependencies
        && name == "NcCheck/Proof.olean"
    {
        return bundle_digest(module, digest);
    }
    format!(
        "{:x}",
        Sha256::digest(
            serde_json::to_vec(&(module, dependencies)).expect("string digests serialize"),
        )
    )
}

// Only import snapshots covered by the caller's pin, never the prover's directory.
fn stage_import(proof: &Path, trusted: &str, tmp: &Path) -> Result<(String, Vec<String>), String> {
    let io = |e: std::io::Error| e.to_string();
    let module = fs::read(proof).map_err(io)?;
    let digest = format!("{:x}", Sha256::digest(&module));
    let manifest = fs::read(proof.with_file_name("Stage2.imports.json"));
    let dependencies = match manifest {
        Ok(bytes) => serde_json::from_slice::<Vec<String>>(&bytes).map_err(|e| e.to_string())?,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound && digest == trusted => Vec::new(),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            if !proof
                .with_file_name("hand")
                .join("NcCheck/Proof.olean")
                .is_file()
            {
                return Err("unexpected Stage2 module digest".into());
            }
            vec!["NcCheck/Proof.olean".into()]
        }
        Err(e) => return Err(io(e)),
    };
    {
        let root = proof.parent().ok_or("missing proof directory")?;
        let allowed = local_imports(
            &dependencies
                .iter()
                .map(|name| {
                    format!(
                        "import {}",
                        name.trim_end_matches(".olean").replace('/', ".")
                    )
                })
                .collect::<Vec<_>>()
                .join("\n"),
        );
        if allowed != dependencies {
            return Err("invalid proof dependency manifest".into());
        }
        let mut snapshots = Vec::new();
        let mut hashes = Vec::new();
        for name in &dependencies {
            let bytes = fs::read(dependency_path(root, name)).map_err(io)?;
            hashes.push((name.clone(), format!("{:x}", Sha256::digest(&bytes))));
            snapshots.push((name, bytes));
        }
        if dependency_digest(&digest, &hashes) != trusted {
            return Err("unexpected Stage2 module digest".into());
        }
        for (name, bytes) in snapshots {
            let path = tmp.join(name);
            fs::create_dir_all(path.parent().expect("snapshot has a parent")).map_err(io)?;
            fs::write(path, bytes).map_err(io)?;
        }
    }
    fs::write(tmp.join("Stage2.olean"), module).map_err(io)?;
    Ok((digest, dependencies))
}

/// Recheck object bytes and executable segments without rerunning the
/// relational checker. Returns a serializable report after audit.
pub fn thumb_refinement(
    proof: &Path,
    trusted_sha256: &str,
    left: Link<'_>,
    right: Link<'_>,
) -> Result<LinkReport, String> {
    let io = |e: std::io::Error| e.to_string();
    let tmp = tempfile::tempdir().map_err(io)?;
    let (module_sha256, _) = stage_import(proof, trusted_sha256, tmp.path())?;
    let mut module = String::from(
        "import Stage2\nimport NoCompiler.ISA.Armv7EM.Rel.Memory\nimport NoCompiler.Deployment.Binding.ThumbFramed\nimport NoCompiler.Deployment.Binding.ThumbObject\nimport NoCompiler.Deployment.ELF.FilePath\n\
        open NoCompiler NoCompiler.Deployment.Binding NoCompiler.Deployment.Binding.ThumbCanonical NoCompiler.ISA.Armv7EM RelCheck\n\
        set_option maxRecDepth 200000\nset_option maxHeartbeats 0\n",
    );
    let mut bind = |side: &str, link: Link<'_>| -> Result<BoundImage, String> {
        let path = tmp.path().join(format!("object{side}"));
        let bytes = fs::read(link.object).map_err(io)?;
        fs::write(&path, &bytes).map_err(io)?;
        let found = relocatable::locate(&bytes, link.member, link.function)?;
        let std::ops::Range { start, end } = found.member_range();
        let f = found.function;
        if !f.relocations.is_empty() {
            return Err("unresolved object relocation".into());
        }
        let off = f.offset;
        let index = f.section;
        let len = f.bytes.len();
        let elf = tmp.path().join(format!("image{side}"));
        let image = fs::read(link.image).map_err(io)?;
        fs::write(&elf, &image).map_err(io)?;
        let entry = link.entry;
        writeln!(
            module,
            r#"
def offset{side} : Nat := {off}
def member{side} := (elf_file {path:?}).extract {start} {end}
def sec{side} := (ThumbObject.parse member{side} {index}).getD ⟨#[], []⟩
def matches{side} : Prop :=
  ThumbObject.parse member{side} {index} = some sec{side} ∧
  ThumbObject.check sec{side} {off} (thumbBytes {off} code{side}).bytes = true ∧
  code{side}.halfwords.size * 2 = {len} ∧ code{side}.base = e{side} ∧
  D{side} = [(e{side}, {len})]
theorem bound{side} : matches{side} := by unfold matches{side}; native_decide
theorem loaded{side} (p : Nat) (m : Addr32 → Machine.Byte)
    (placed : ThumbObject.Holds sec{side} p m)
    : (⟨BitVec.ofNat 32 (p + {off}), code{side}.halfwords⟩ : ISA.Armv7EM.Code).Loaded m :=
  ThumbObject.loaded bound{side}.1 bound{side}.2.1 placed rfl

def addr{side} : Nat := {entry}
def base{side} (lb : Nat) := BitVec.ofNat 32 (lb + addr{side})
def linked{side} (lb : Nat) : ISA.Armv7EM.Code :=
  ⟨e{side} + base{side} lb, code{side}.halfwords⟩
def image{side} := Deployment.ELF.Image.parse (elf_file {elf:?})
theorem link{side} :
    (image{side}.any fun img => thumbBind img {entry} (linked{side} 0)) = true := by native_decide
theorem executable{side} (lb : Nat) (even : (base{side} lb).getLsbD 0 = false)
    (img : Deployment.ELF.Image.Image) (m : Addr32 → Machine.Byte)
    (parsed : image{side} = some img) (holds : Holds img lb m) : (linked{side} lb).Loaded m := by
  have h := link{side}
  rw [parsed] at h
  change thumbBind img {entry} (linked{side} 0) = true at h
  exact thumbBind_rebase h holds rfl
    (by simp [linked{side}, e{side}, base{side}, addr{side}])
    (by simpa only [linked{side}, e{side}, BitVec.zero_add] using even)
 "#
        )
        .unwrap();
        Ok(BoundImage {
            object_sha256: format!("{:x}", Sha256::digest(&bytes)),
            member: link.member.map(str::to_owned),
            function: link.function.to_owned(),
            section: index,
            offset: off,
            length: len,
            image_sha256: format!("{:x}", Sha256::digest(&image)),
            link_entry: entry,
        })
    };
    let left = bind("L", left)?;
    let right = bind("R", right)?;
    module.push_str(r#"
open ISA.Armv7EM.Rel ISA.Armv7EM.Typed
theorem archive_at_link :
    matchesL ∧ matchesR ∧
    (∀ p m, ThumbObject.Holds secL p m →
      (⟨BitVec.ofNat 32 (p + offsetL), codeL.halfwords⟩ : ISA.Armv7EM.Code).Loaded m) ∧
    (∀ p m, ThumbObject.Holds secR p m →
      (⟨BitVec.ofNat 32 (p + offsetR), codeR.halfwords⟩ : ISA.Armv7EM.Code).Loaded m) ∧
    (imageL.any fun img => thumbBind img addrL (linkedL 0)) = true ∧
    (imageR.any fun img => thumbBind img addrR (linkedR 0)) = true ∧
    ∀ imgL imgR (lbL lbR : Nat) (T : TokEnv32) (a : Logic.Val × TokFp32)
      (s : State) (m : Addr32 → Machine.Byte),
      imageL = some imgL → imageR = some imgR →
      Holds imgL lbL s.mem → Holds imgR lbR m →
      (baseL lbL).getLsbD 0 = false → (baseR lbR).getLsbD 0 = false →
      lbL + addrL + 2 * codeL.halfwords.size ≤ 2^32 →
      lbR + addrR + 2 * codeR.halfwords.size ≤ 2^32 →
      Entry DL eL s → Entry DR eR (s.setPc eR) →
      (Sig32.spec fnL.sig T).pre a s →
      Protected codeL ((Sig32.spec fnL.sig T).perm a s) →
      Protected codeR ((Sig32.spec fnR.sig T).perm a (s.setPc eR)) →
      Protected (linkedL lbL) ((Sig32.spec fnL.sig T).perm a s) →
      Protected (linkedR lbR) ((Sig32.spec fnR.sig T).perm a (s.setPc eR)) →
      ¬ (dom (linkedL lbL).base codeL.halfwords).mem (returnPc (s.reg Reg4.lr)) →
      ¬ (dom (linkedR lbR).base codeR.halfwords).mem (returnPc (s.reg Reg4.lr)) →
      AgreeOnInputs ((Sig32.spec fnL.sig T).perm a s)
       ((Sig32.spec fnR.sig T).perm a (s.setPc eR)) s.mem m →
      Core.TotalRefine (HwStep prof) (HwStep prof)
        (InD (dom (linkedL lbL).base codeL.halfwords)) (InD (dom (linkedR lbR).base codeR.halfwords))
        ((obsOf cert).framedData ((Sig32.spec fnL.sig T).perm a s)
          ((Sig32.spec fnR.sig T).perm a (s.setPc eR)) s.mem m s)
        (shiftPc (baseL lbL) s) ((shiftPc (baseR lbR) (s.setPc eR)).setMem m) := by
  refine ⟨boundL, boundR, loadedL, loadedR, linkL, linkR, ?_⟩
  intro imgL imgR lbL lbR T a s m parsedL parsedR holdsL holdsR evenL evenR _fitsL _fitsR left right hp hl hr pl pr ol oright images
  have pair := placed_refinement T a s left right hp hl hr
    (baseL lbL) (baseR lbR) evenL evenR pl pr ol oright
  exact pair.2.2.2 m images (executableL lbL evenL imgL s.mem parsedL holdsL) (executableR lbR evenR imgR m parsedR holdsR)
"#);
    let theorem = "archive_at_link";
    let axioms = axioms::run_lean_with_imports(
        &lean_dir::default_lean_dir(),
        &module,
        theorem,
        Default::default(),
        Some(tmp.path()),
    )?;
    Ok(LinkReport {
        theorem,
        property: "conditional-hardware-total-refinement",
        load_bias: "independent-aligned-nonwrapping",
        dynamic_relocations_verified: false,
        redistribution_verified: false,
        module_sha256,
        tool_version: env!("CARGO_PKG_VERSION"),
        lean_toolchain: toolchain(),
        bundle_sha256: trusted_sha256.to_owned(),
        left,
        right,
        axioms,
    })
}

/// Bind both sides of a trusted placement theorem to new containers. The
/// original module must come from an independently approved proof audit.
pub fn bind(
    proof: &Path,
    trusted_sha256: &str,
    selectors: [&str; 2],
) -> Result<serde_json::Value, String> {
    bind_with_output(proof, trusted_sha256, selectors, None)
}

pub fn bind_with_output(
    proof: &Path,
    trusted_sha256: &str,
    selectors: [&str; 2],
    output: Option<&Path>,
) -> Result<serde_json::Value, String> {
    use crate::deployment::typed_image::artifact;
    use nocompiler_format::relocatable::Isa;
    use serde_json::json;
    let io = |e: std::io::Error| e.to_string();
    let tmp = tempfile::tempdir().map_err(io)?;
    let (module_sha256, dependencies) =
        stage_import(&proof.join("Stage2.olean"), trusted_sha256, tmp.path())?;
    let paths = ["L", "R"].map(|s| tmp.path().join(format!("target{s}")));
    let l = artifact(selectors[0], "L", &paths[0])?;
    let r = artifact(selectors[1], "R", &paths[1])?;
    if l.isa != r.isa {
        return Err("different target architectures".into());
    }
    let (target, opens, template, arguments) = match l.isa {
        Isa::Rv64 => (
            "rv64",
            "open NoCompiler.ISA.RV64 NoCompiler.ISA.RV64.Rel",
            include_str!("../isa/rv64/placement.lean.in"),
            "T s a left hp right x y hx hy ol oright",
        ),
        Isa::AArch64 => (
            "aarch64",
            "",
            include_str!("../isa/aarch64/placement.lean.in"),
            "T s a left hp hm right hl hr x y _alignedL _alignedR _protectL _protectR ol oright",
        ),
        Isa::Thumb => (
            "thumb",
            "open NoCompiler.ISA.Armv7EM NoCompiler.ISA.Armv7EM.Typed NoCompiler.ISA.Armv7EM.Rel",
            include_str!("../isa/armv7em/placement.lean.in"),
            "T a s left right hp hl hr x y hx hy _protectL _protectR ol oright",
        ),
    };
    let (width, unit, field) = if l.isa == Isa::Thumb {
        (32, 2, "halfwords")
    } else {
        (64, 4, "words")
    };
    let mut source = format!(
        "import Stage2\nimport NoCompiler.Deployment.ELF.FilePath\nimport NoCompiler.Deployment.Binding.ObjectCode\nopen NoCompiler NoCompiler.Rel RelCheck\n{opens}\nset_option maxRecDepth 200000\nset_option maxHeartbeats 0\n"
    );
    let mut reports = vec![];
    let mut premises = String::new();
    for (i, side, delta, input) in [(0, "L", "x", l), (1, "R", "y", r)] {
        let path = &paths[i];
        let size = input.code.len();
        let offset = input.offset;
        let parse = input
            .parse
            .replace(&format!("input{side}"), &format!("target{side}"));
        let (bytes, ty, mem, view, extra, loaded, apply) = match input.isa {
            Isa::Rv64 => (
                "rvBytes",
                "NoCompiler.Code",
                "Word → Machine.Byte",
                "m",
                String::new(),
                "Loaded",
                "rvLoaded",
            ),
            Isa::Thumb => (
                "thumbBytes",
                "ISA.Armv7EM.Code",
                "Addr32 → Machine.Byte",
                "m",
                String::new(),
                "Loaded",
                "thumbLoaded",
            ),
            Isa::AArch64 => (
                "rvBytes",
                "NoCompiler.Code",
                "Arm64.Memory",
                "(ISA.AArch64.Rel.view m)",
                format!("(exec : ExecMem cb{side} base m) (al : aligned (at{side} base).base 4)"),
                "LoadedA",
                "armLoaded",
            ),
        };
        writeln!(
            source,
            "def target{side} : ByteArray := elf_file {path:?}
open NoCompiler.Deployment.Binding
def parsed{side} := {parse}
theorem parsed{side}_ok : parsed{side}.isSome = true := by native_decide
@[irreducible] def source{side} := parsed{side}.get parsed{side}_ok
def cb{side} := {bytes} {offset} code{side}
def at{side} (base : Nat) : {ty} := ⟨BitVec.ofNat {width} (base + {offset}), code{side}.{field}⟩
def matches{side} := decide ({unit} * code{side}.{field}.size = {size}) && source{side}.check cb{side}
theorem bytes{side} : matches{side} = true := by native_decide
def realizes{side} (base : Nat) : Prop := ∀ (m : {mem}) {extra},
  source{side}.loaded base {view} → (at{side} base).{loaded} m
theorem loaded{side} (base : Nat) : realizes{side} base := by
  intro m {args} holds
  have hin := CodeSource.inMem (source := source{side}) (cb := cb{side}) (base := base) (m := {view}) (Bool.and_eq_true_iff.mp bytes{side}).2 holds
  exact CodeSource.{apply} (c := code{side}) hin {rest}",rest=if input.isa == Isa::AArch64 {"exec al"} else {""},args=if input.isa == Isa::AArch64 {"exec al"} else {""}
        ).unwrap();
        writeln!(
            premises,
            "    (base{side} : Nat) (_fits{side} : base{side} + {offset} + {size} ≤ 2^{width})
    (_at{side} : e{side}+{delta} = BitVec.ofNat {width} (base{side} + {offset}))"
        )
        .unwrap();
        reports.push(json!({"selector":selectors[i],"sha256":input.digest,"function":input.name,
            "offset_or_address":offset,"size":size,"function_sha256":format!("{:x}",Sha256::digest(&input.code))}));
    }
    // Reuse the checker's exact statement, independently of the imported
    // module. A different contract shape must fail Lean elaboration.
    let (statement, _) = template
        .split_once(" := by\n")
        .ok_or("invalid placement template")?;
    let (args, result) = statement
        .split_once(" :\n    bindsL")
        .ok_or("invalid placement conclusion")?;
    let args = args.replace("theorem placed_refinement", "theorem rebound");
    writeln!(
        source,
        "{args}\n{premises} :\n    matchesL = true ∧ matchesR = true ∧\n    realizesL baseL ∧ realizesR baseR ∧\n    bindsL{result} := by
  exact ⟨bytesL, bytesR, loadedL baseL, loadedR baseR, RelCheck.placed_refinement {arguments}⟩"
    )
    .unwrap();
    if axioms::kernel_only() {
        source = source.replace("by native_decide", "by decide +kernel");
    }
    let lean = lean_dir::default_lean_dir();
    let axioms = axioms::run_lean_with_imports(
        &lean,
        &source,
        "rebound",
        Default::default(),
        Some(tmp.path()),
    )?;
    let mut report = json!({"status":"typed-code-bound","target":target,"theorem":"rebound",
        "property":"conditional-placed-total-refinement","module_sha256":module_sha256,"bundle_sha256":trusted_sha256,"tool_version":env!("CARGO_PKG_VERSION"),"lean_toolchain":toolchain(),
        "left":reports[0],"right":reports[1],"axioms":axioms,"loaded_memory_verified":false,"conditional_loading_verified":true,
        "symbol_selection_verified":false,"redistribution_verified":false,"dynamic_relocations_verified":false});
    if let Some(dir) = output {
        fs::create_dir(dir).map_err(io)?;
        for (i, path) in paths.iter().enumerate() {
            let name = if i == 0 { "targetL" } else { "targetR" };
            source = source.replace(
                &format!("elf_file {path:?}"),
                &format!("elf_file \"{name}\""),
            );
            fs::copy(path, dir.join(name)).map_err(io)?;
        }
        save_stage_bundle(proof, tmp.path(), dir, &dependencies)?;
        fs::write(dir.join("LinkProof.lean"), source).map_err(io)?;
        report["proof_source"] = json!(dir.join("LinkProof.lean"));
        fs::write(dir.join("report.json"), report.to_string()).map_err(io)?;
    }
    Ok(report)
}

// The saved bundle uses the same layout as the proof produced by equiv prove.
fn save_stage_bundle(
    proof: &Path,
    verified: &Path,
    output: &Path,
    dependencies: &[String],
) -> Result<(), String> {
    let io = |e: std::io::Error| e.to_string();
    fs::copy(verified.join("Stage2.olean"), output.join("Stage2.olean")).map_err(io)?;
    for name in dependencies {
        let dest = dependency_path(output, name);
        fs::create_dir_all(dest.parent().expect("dependency has a parent")).map_err(io)?;
        fs::copy(verified.join(name), &dest).map_err(io)?;
        let source = dependency_path(proof, name).with_extension("lean");
        if source.is_file() {
            fs::copy(source, dest.with_extension("lean")).map_err(io)?;
        }
    }
    fs::write(
        output.join("Stage2.imports.json"),
        serde_json::to_vec(dependencies).map_err(|e| e.to_string())?,
    )
    .map_err(io)?;
    Ok(())
}

fn toolchain() -> String {
    fs::read_to_string(lean_dir::default_lean_dir().join("lean-toolchain"))
        .unwrap_or_default()
        .trim()
        .into()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dependency_pin_covers_compiled_goals_and_named_proofs() {
        let bundle = tempfile::tempdir().unwrap();
        let directory = bundle.path();
        let stage = directory.join("Stage2.olean");
        let dependencies = local_imports("import NcCheck.Proof\nimport NcAutoGoal_test_omega\n");
        fs::write(&stage, b"stage").unwrap();
        fs::write(
            directory.join("Stage2.imports.json"),
            serde_json::to_vec(&dependencies).unwrap(),
        )
        .unwrap();
        let hashes = dependencies
            .iter()
            .map(|name| {
                let path = dependency_path(directory, name);
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                fs::write(path, name).unwrap();
                (
                    name.clone(),
                    format!("{:x}", Sha256::digest(name.as_bytes())),
                )
            })
            .collect::<Vec<_>>();
        let module = format!("{:x}", Sha256::digest(b"stage"));
        let pin = dependency_digest(&module, &hashes);
        let snapshot = tempfile::tempdir().unwrap();
        let (digest, imports) = stage_import(&stage, &pin, snapshot.path()).unwrap();
        assert_eq!(digest, module);
        let saved = tempfile::tempdir().unwrap();
        save_stage_bundle(directory, snapshot.path(), saved.path(), &imports).unwrap();
        let restored = tempfile::tempdir().unwrap();
        assert_eq!(
            stage_import(&saved.path().join("Stage2.olean"), &pin, restored.path()).unwrap(),
            (module.clone(), imports)
        );
        assert!(stage_import(&stage, &module, snapshot.path()).is_err());
        fs::write(dependency_path(directory, &dependencies[0]), b"changed").unwrap();
        assert!(stage_import(&stage, &pin, snapshot.path()).is_err());
    }
}
