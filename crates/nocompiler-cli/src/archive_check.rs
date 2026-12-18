//! Bind Thumb firmware ranges to relocation-free archive ranges, optionally replaying L2 proofs.
use std::{
    fs,
    ops::Range,
    path::PathBuf,
    process::{Command, ExitCode},
};

use clap::Args;
use nocompiler_format::{
    archive,
    relocatable::{LinkedThumb, Object, ThumbSymbol},
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

#[derive(Args, Debug)]
pub struct ArchiveCheck {
    baseline: PathBuf,
    candidate: PathBuf,
    firmware: PathBuf,
    patched_firmware: PathBuf,
    verdict: PathBuf,
    /// Write the byte-exact candidate archive before comparing it.
    #[arg(long)]
    write: bool,
    /// Omit an explicitly selected region when its bytes cannot be carried into an object.
    #[arg(long, value_parser = region_address)]
    exclude_start: Vec<u32>,
    /// Re-run the L2 Lean proofs for the receipt's regions before binding the archive.
    #[arg(long)]
    replay_proof: bool,
    /// Certificate mapping for the replay, in equiv prove's RANGE=FILE syntax.
    #[arg(long, requires = "replay_proof")]
    cert: Option<String>,
    /// Proved goals for the replay, in equiv prove's RANGE=FILE syntax.
    #[arg(long, requires = "replay_proof")]
    lemmas: Option<String>,
    /// Explicit Thumb observations for the replay, in equiv prove's RANGE=REGS syntax.
    #[arg(long, requires = "replay_proof")]
    outs: Option<String>,
    /// Emit Lean statements binding the object bytes at arbitrary placements.
    #[arg(long)]
    emit_binding: Option<PathBuf>,
}

#[derive(Deserialize)]
struct Image {
    sha256: String,
}

#[derive(Deserialize)]
struct Images {
    left: Image,
    right: Image,
}

#[derive(Deserialize)]
struct Verdict {
    status: String,
    level: String,
    images: Images,
    in_place: InPlace,
    run: Run,
    functions: Vec<ProvedRegion>,
}

#[derive(Deserialize)]
struct InPlace {
    theorem: String,
    zone: Vec<[String; 2]>,
}

#[derive(Deserialize)]
struct Run {
    exit_code: u8,
}

#[derive(Deserialize, PartialEq, Eq)]
struct ProvedRegion {
    status: String,
    theorem: String,
    region: [String; 2],
    #[serde(default)]
    function: Option<String>,
    #[serde(default)]
    precondition: Vec<String>,
    #[serde(default)]
    requested_outputs: Option<String>,
}

fn overlap<T: Ord>(a: &Range<T>, b: &Range<T>) -> bool {
    a.start < b.end && b.start < a.end
}

fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn region_address(value: &str) -> Result<u32, String> {
    let value = value
        .strip_prefix("0x")
        .ok_or("expected hexadecimal region address")?;
    u32::from_str_radix(value, 16).map_err(|e| e.to_string())
}

#[derive(Serialize)]
struct Binding {
    member: String,
    function: String,
    scope: &'static str,
    member_file_offset: usize,
    section_index: usize,
    section_offset: u32,
    size: usize,
    firmware_start: u32,
}

fn read(path: &PathBuf) -> Result<Vec<u8>, String> {
    fs::read(path).map_err(|err| format!("{}: {err}", path.display()))
}

fn emit_binding(
    path: &PathBuf,
    bindings: &[Binding],
    older: &archive::Archive<'_>,
    candidate: &[u8],
) -> Result<(), String> {
    use std::io::Write as _;

    let newer = archive::open(candidate).map_err(|e| e.to_string())?;
    let mut output = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .map_err(|e| e.to_string())?;
    let write = |result: std::io::Result<()>| result.map_err(|err| err.to_string());
    write(writeln!(
        output,
        "import NoCompiler.Deployment.Binding.ThumbObject\n"
    ))?;
    write(writeln!(
        output,
        "open NoCompiler.Deployment.Binding NoCompiler.ISA.Armv7EM"
    ))?;
    write(writeln!(
        output,
        "namespace ArchiveBinding\nset_option maxRecDepth 4096\n"
    ))?;
    let mut emitted = std::collections::BTreeMap::new();
    for (region, binding) in bindings.iter().enumerate() {
        let key = (binding.member.as_str(), binding.section_index);
        let old = older
            .member(&binding.member)
            .ok_or("missing original member")?;
        let new = newer
            .member(&binding.member)
            .ok_or("missing patched member")?;
        let index = emitted.len();
        let index = match emitted.entry(key) {
            std::collections::btree_map::Entry::Occupied(entry) => *entry.get(),
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert(index);
                for (side, bytes) in [("old", old.data()), ("new", new.data())] {
                    use std::fmt::Write as _;
                    let mut bytes_hex = String::with_capacity(2 * bytes.len());
                    for byte in bytes {
                        let _ = write!(bytes_hex, "{byte:02x}");
                    }
                    write(writeln!(
                        output,
                        "private def file_{side}_{index} : ByteArray := Relocatable.hexBytes \"{bytes_hex}\""
                    ))?;
                    write(writeln!(
                        output,
                        "private def section_{side}_{index} : ThumbObject.Section :="
                    ))?;
                    write(writeln!(
                        output,
                        "  (ThumbObject.parse file_{side}_{index} {}).getD ⟨#[], []⟩",
                        binding.section_index
                    ))?;
                    write(writeln!(
                        output,
                        "private theorem parsed_{side}_{index} : ThumbObject.parse file_{side}_{index} {} = some section_{side}_{index} := by native_decide",
                        binding.section_index
                    ))?;
                }
                index
            }
        };
        for (side, bytes) in [("old", old.data()), ("new", new.data())] {
            let slice =
                &bytes[binding.member_file_offset..binding.member_file_offset + binding.size];
            if slice.len() % 2 != 0 {
                return Err("Thumb binding slice has an odd byte length".into());
            }
            let halfwords = slice
                .chunks_exact(2)
                .map(|p| format!("0x{:04x}#16", u16::from_le_bytes([p[0], p[1]])))
                .collect::<Vec<_>>()
                .join(", ");
            let offset = binding.section_offset;
            let code = format!("⟨BitVec.ofNat 32 (base + {offset}), #[{halfwords}]⟩");
            write(writeln!(
                output,
                "def code_{side}_{region} (base : Nat) : Code := {code}"
            ))?;
            write(writeln!(
                output,
                "private theorem bound_{side}_{region} : ThumbObject.check section_{side}_{index} {offset} (thumbBytes {offset} (code_{side}_{region} 0)).bytes = true := by native_decide"
            ))?;
            write(writeln!(
                output,
                "theorem loaded_{side}_{region} (base : Nat) (mem : Addr32 → Byte)"
            ))?;
            write(writeln!(
                output,
                "    (placed : ThumbObject.Holds section_{side}_{index} base mem) : (code_{side}_{region} base).Loaded mem :="
            ))?;
            write(writeln!(
                output,
                "  ThumbObject.loaded parsed_{side}_{index} bound_{side}_{region} placed rfl\n"
            ))?;
        }
    }
    write(writeln!(output, "end ArchiveBinding"))
}

impl ArchiveCheck {
    fn replay(&self, verdict: &Verdict) -> Result<serde_json::Value, String> {
        let mut ranges = Vec::new();
        for item in &verdict.functions {
            let [start, end] = [
                region_address(&item.region[0])?,
                region_address(&item.region[1])?,
            ];
            if start >= end {
                return Err("empty or inverted replay region".into());
            }
            ranges.push(
                item.function
                    .clone()
                    .unwrap_or_else(|| format!("{start:#x}:{end:#x}")),
            );
        }
        let mut command = Command::new(std::env::current_exe().map_err(|e| e.to_string())?);
        command
            .args(["equiv", "prove"])
            .arg(&self.firmware)
            .arg(&self.patched_firmware)
            .args([
                "--in-place",
                "--scope",
                "region",
                "--function",
                &ranges.join(","),
            ]);
        for (flag, value) in [
            ("--cert", &self.cert),
            ("--lemmas", &self.lemmas),
            ("--outs", &self.outs),
        ] {
            if let Some(value) = value {
                command.args([flag, value]);
            }
        }
        let output = command
            .output()
            .map_err(|e| format!("Lean proof replay: {e}"))?;
        if !output.status.success() {
            return Err(format!(
                "Lean proof replay failed: {}{}",
                String::from_utf8_lossy(&output.stderr),
                String::from_utf8_lossy(&output.stdout)
            ));
        }
        let report: serde_json::Value = serde_json::from_slice(&output.stdout)
            .map_err(|e| format!("Lean proof replay report: {e}"))?;
        let fresh: Verdict = serde_json::from_value(report.clone())
            .map_err(|e| format!("Lean proof replay report: {e}"))?;
        // Historical L2 receipts used "proved" even for byte ranges.
        if !(fresh.status == verdict.status
            || (fresh.status == "region-proved" && verdict.status == "proved"))
            || fresh.level != verdict.level
            || fresh.run.exit_code != 0
            || fresh.in_place.theorem != verdict.in_place.theorem
            || fresh.images.left.sha256 != verdict.images.left.sha256
            || fresh.images.right.sha256 != verdict.images.right.sha256
            || fresh.functions.len() != verdict.functions.len()
            || fresh
                .functions
                .iter()
                .zip(&verdict.functions)
                .any(|(a, b)| {
                    a.status != b.status
                        || a.theorem != b.theorem
                        || a.region != b.region
                        || a.precondition != b.precondition
                        || b.requested_outputs
                            .as_ref()
                            .is_some_and(|outs| Some(outs) != a.requested_outputs.as_ref())
                })
            || fresh.in_place.zone != verdict.in_place.zone
        {
            return Err(
                "Lean proof replay does not match the receipt's images, theorems and ranges".into(),
            );
        }
        Ok(report)
    }

    fn check(self) -> Result<(), String> {
        let baseline = read(&self.baseline)?;
        let firmware = read(&self.firmware)?;
        let patched = read(&self.patched_firmware)?;
        let verdict: Verdict =
            serde_json::from_slice(&read(&self.verdict)?).map_err(|err| err.to_string())?;
        if !matches!(verdict.status.as_str(), "proved" | "region-proved")
            || verdict.level != "L2"
            || verdict.run.exit_code != 0
            || verdict.in_place.theorem != "RelCheck.in_place"
            || verdict.images.left.sha256 != sha(&firmware)
            || verdict.images.right.sha256 != sha(&patched)
            || verdict.functions.is_empty()
        {
            return Err(
                "verdict must be a successful L2 in-place proof for these firmware files".into(),
            );
        }
        let old = LinkedThumb::parse(&firmware)?;
        let new = LinkedThumb::parse(&patched)?;
        let linked = old.functions()?;
        let linked_new = new.functions()?;
        let ar = archive::open(&baseline).map_err(|e| e.to_string())?;
        if ar.thin || !ar.warnings.is_empty() {
            return Err("expected an intact ordinary archive".into());
        }
        let mut objects = Vec::new();
        for (_, member) in ar.objects() {
            let object =
                Object::parse(member.data()).map_err(|e| format!("{}: {e}", member.name))?;
            let functions = object.thumb_symbols()?;
            objects.push((member, object, functions));
        }
        let mut expected = baseline.clone();
        let mut bindings = Vec::new();
        let mut written = Vec::new();
        let mut excluded = Vec::new();
        for region in &verdict.functions {
            if region.status != "verified-l2"
                || region.theorem != "RelCheck.deployed_equiv"
                || !verdict.in_place.zone.contains(&region.region)
            {
                return Err(format!("unproved or unbound region {:?}", region.region));
            }
            let start = region_address(&region.region[0])?;
            let end = region_address(&region.region[1])?;
            if self.exclude_start.contains(&start) {
                excluded.push(start);
                continue;
            }
            let size = end
                .checked_sub(start)
                .filter(|n| *n > 0)
                .ok_or("empty or inverted range")?;
            let contains = |s: &&ThumbSymbol<'_>| {
                s.address <= start
                    && s.address
                        .checked_add(s.size)
                        .is_some_and(|limit| end <= limit)
            };
            let mut matches = linked.iter().filter(contains).flat_map(|linked| {
                objects.iter().flat_map(move |(member, obj, funcs)| {
                    funcs
                        .iter()
                        .filter(move |symbol| {
                            symbol.name == linked.name && symbol.size == linked.size
                        })
                        .map(move |symbol| (linked, member, obj, symbol))
                })
            });
            let (func, member, obj, symbol) = matches
                .next()
                .ok_or_else(|| format!("no matching archive symbol for {start:#x}..{end:#x}"))?;
            if matches.next().is_some() {
                return Err(format!("ambiguous archive symbol for {start:#x}..{end:#x}"));
            }
            let candidate_func = linked_new
                .iter()
                .find(|s| s.name == func.name && s.address == func.address && s.size == func.size)
                .ok_or("patched firmware symbol differs")?;
            let linked_old = old.code_range(func.section, start, size)?;
            let linked_patch = new.code_range(candidate_func.section, start, size)?;
            let object_address = symbol
                .address
                .checked_add(start - func.address)
                .ok_or("object address overflow")?;
            let local = obj.thumb_code_range(symbol.section, object_address, size)?;
            let mut function = obj.function(func.name)?.ok_or("archive function missing")?;
            let linked_function = old.code_range(func.section, func.address, func.size)?;
            obj.check_linked_context(&function, &firmware[linked_function])?;
            let offset = (start - func.address) as usize;
            obj.check_patch(&function, offset, size as usize)
                .map_err(|e| format!("{}: {}: {e}", member.name, func.name))?;
            let window = offset..offset + size as usize;
            if local != (function.file.start + window.start..function.file.start + window.end) {
                return Err("archive function and patch offsets disagree".into());
            }
            let mut candidate = function.bytes.to_vec();
            candidate[window.clone()].copy_from_slice(&patched[linked_patch.clone()]);
            function.bytes = &candidate;
            obj.instruction_starts(&function, window)?;
            if member.data()[local.clone()] != firmware[linked_old] {
                return Err(format!(
                    "original object bytes differ from firmware for {} at {start:#x}",
                    func.name
                ));
            }
            let member_offset = usize::try_from(member.offset).map_err(|e| e.to_string())?;
            let absolute = member_offset + local.start..member_offset + local.end;
            if written.iter().any(|previous| overlap(previous, &absolute)) {
                return Err("archive patch ranges overlap".into());
            }
            expected[absolute.clone()].copy_from_slice(&patched[linked_patch]);
            written.push(absolute);
            bindings.push(Binding {
                member: member.name.clone(),
                function: func.name.into(),
                scope: if size == func.size {
                    "whole-function"
                } else {
                    "region"
                },
                member_file_offset: local.start,
                section_index: symbol.section,
                section_offset: object_address,
                size: size as usize,
                firmware_start: start,
            });
        }
        if bindings.is_empty()
            || self
                .exclude_start
                .iter()
                .any(|address| !excluded.contains(address))
        {
            return Err("no bound regions or an unknown excluded address".into());
        }
        let replay = self
            .replay_proof
            .then(|| self.replay(&verdict))
            .transpose()?;
        if self.write {
            let mut output = fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&self.candidate)
                .map_err(|e| format!("{}: {e}", self.candidate.display()))?;
            std::io::Write::write_all(&mut output, &expected).map_err(|e| e.to_string())?;
        }
        let candidate = read(&self.candidate)?;
        if candidate != expected {
            return Err("candidate archive differs from the expected byte-exact patch".into());
        }
        if let Some(path) = &self.emit_binding {
            emit_binding(path, &bindings, &ar, &candidate)?;
        }
        println!(
            "{}",
            serde_json::json!({
                "status": "tool-checked",
                "firmware_proof_replayed": replay.is_some(),
                "firmware_proof": replay,
                "redistribution_verified": false,
                "baseline_sha256": sha(&baseline),
                "candidate_sha256": sha(&candidate),
                "firmware_sha256": verdict.images.right.sha256,
                "regions": bindings,
                "excluded_starts": excluded,
            })
        );
        Ok(())
    }

    pub fn run(self) -> ExitCode {
        match self.check() {
            Ok(()) => ExitCode::SUCCESS,
            Err(err) => {
                eprintln!("archive-check: {err}");
                ExitCode::from(1)
            }
        }
    }
}
