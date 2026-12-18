//! `nocompiler equiv prove ORIG PATCHED --function F,G,… --in-place`: several functions replaced in
//! place in one ELF file (AArch64 or RV64; `ET_DYN` or `ET_EXEC`).
//!
//! Per function, the level-2 proof of that function alone ([`image::verify`] without a region, with
//! the function's own `--cert`, `--lemmas` and `--strategy`): `RelCheck.deployed_equiv` in the
//! function's module, binding the function's bytes of the two files. Once for the file pair, a
//! module `InPlace.lean` with `RelCheck.in_place`: outside the union `Z` of the replaced regions
//! the two files give the same bytes and permissions, entry and program headers
//! (`Image.sameOutsideZ` on the file images for `ET_DYN`, `Elf.sameOutsideZ` under the Linux loader
//! model for `ET_EXEC`; `Replacement/InPlace/Zone.lean`). Each region is `[entry, max end)` of the
//! function in the two files, both functions at the same entry; the regions may not overlap.
//!
//! An item of `--function` is a symbol or `0xSTART:0xEND`, optionally `F=G` with the patched
//! file's name for it. `--cert`, `--lemmas` and `--strategy` take `F=VALUE[,G=VALUE…]` (by the
//! original's item as written) or one value for every function.

use crate::deployment::image::{
    self, EM_AARCH64, EM_ARM, EM_RISCV, Level1, axioms, image_file, kernel_axioms, read_spec,
};
use crate::equivalence::{self, Strategy};
use nocompiler_proof::lean_runtime::{self, Limits, Mode};
use serde_json::{Map, Value, json};

/// One replaced function: the original's item (`F` or `0xSTART:0xEND`), the patched file's, and
/// the function's level-1 options.
pub struct Item {
    pub name: String,
    pub right: String,
    pub outs: Option<String>,
    pub cert: Option<String>,
    pub lemmas: Option<String>,
    pub strategy: Strategy,
}

/// The items of a folded `FILE:F,G…` spec (an item may be `0xSTART:0xEND`).
pub fn spec_items(spec: &str) -> Option<(&str, Vec<&str>)> {
    let path = image::elf_path(spec)?;
    let rest = spec.get(path.len() + 1..)?;
    Some((path, rest.split(',').collect()))
}

/// `--cert`, `--lemmas`, `--strategy` per function: `F=VALUE[,G=VALUE…]` by the original's item,
/// or one `VALUE` for every function. Functions not named get `None`.
pub fn per_function(
    flag: &str,
    value: Option<&str>,
    names: &[&str],
) -> Result<Vec<Option<String>>, String> {
    let mut out = vec![None; names.len()];
    let Some(v) = value else {
        return Ok(out);
    };
    let pieces: Vec<&str> = v.split(',').collect();
    let named = |p: &str| {
        let (n, val) = p.split_once('=')?;
        let k = names.iter().position(|x| *x == n)?;
        Some((k, val.to_string()))
    };
    if let [one] = pieces.as_slice()
        && named(one).is_none()
    {
        return Ok(vec![Some(one.to_string()); names.len()]);
    }
    for p in pieces {
        let Some((k, val)) = named(p) else {
            return Err(format!(
                "{flag} {p}: expected F=VALUE with F one of the functions ({})",
                names.join(", ")
            ));
        };
        if out[k].replace(val).is_some() {
            return Err(format!("{flag}: {} given twice", names[k]));
        }
    }
    Ok(out)
}

/// `--strategy` as given: `STRATEGY` or `F=STRATEGY[,G=STRATEGY…]` (the names are checked where
/// the functions are known).
pub fn strategy_arg(v: &str) -> Result<String, String> {
    for p in v.split(',') {
        let s = p.rsplit_once('=').map_or(p, |x| x.1);
        parse_strategy(s)?;
    }
    Ok(v.to_string())
}

pub fn parse_strategy(s: &str) -> Result<Strategy, String> {
    <Strategy as clap::ValueEnum>::from_str(s, true)
        .map_err(|_| format!("--strategy {s}: expected auto, dag, path or bitvector"))
}

/// One `--strategy` for every function (`None`: not given).
pub fn plain_strategy(v: Option<&str>) -> Result<Option<Strategy>, String> {
    match v {
        None => Ok(None),
        Some(s) if s.contains('=') || s.contains(',') => Err(format!(
            "--strategy {s}: a strategy per function applies to ORIG PATCHED --function F,G --in-place"
        )),
        Some(s) => parse_strategy(s).map(Some),
    }
}

/// The `pre` and `sep` lines of a certificate before its first cut: what the proof assumes of
/// the function's inputs.
fn precondition(cert: &str) -> Vec<String> {
    std::fs::read_to_string(cert)
        .unwrap_or_default()
        .lines()
        .map(str::trim)
        .take_while(|l| !l.starts_with("cut"))
        .filter(|l| l.starts_with("pre ") || l.starts_with("sep "))
        .map(String::from)
        .collect()
}

fn fail(
    mut res: Map<String, Value>,
    status: &str,
    error: String,
    code: u8,
) -> (Map<String, Value>, u8) {
    res.insert("status".into(), json!(status));
    res.insert("error".into(), json!(error));
    (res, code)
}

/// A directory name for an item (`0xSTART:0xEND` and symbols alike).
fn dir_name(k: usize, name: &str) -> String {
    let s: String = name
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .take(64)
        .collect();
    format!("{k}-{s}")
}

/// The module stating `RelCheck.in_place` over the zone `z`.
fn zone_module(l: &image::Image, r: &image::Image, z: &[(u64, u64)]) -> String {
    let d = "NoCompiler.Deployment";
    let dk = nocompiler_proof::axioms::decide_tactic();
    let zone = z
        .iter()
        .map(|(a, b)| format!("({a:#x}, {b:#x})"))
        .collect::<Vec<_>>()
        .join(", ");
    let mut s = format!(
        "import NoCompiler.Deployment.Replacement.InPlace.L2\n\
         import NoCompiler.Deployment.Replacement.InPlace.Zone\n\n\
         namespace RelCheck\nopen NoCompiler\n\n\
         /-- The replaced regions. -/\n\
         def zone : List (Nat × Nat) := [{zone}]\n"
    );
    for (x, img) in [("L", l), ("R", r)] {
        s += &format!(
            "-- {x}: {} (sha256 {})\n\
             def bytes{x} : ByteArray := elf_file \"{}\"\n",
            img.path, img.sha256, img.path
        );
    }
    if l.exec && l.machine != EM_ARM {
        let (parse, note) = if l.machine == EM_AARCH64 {
            (
                format!("{d}.ELF.parseElfWith {d}.Linux.AArch64.pageRules 183"),
                "AArch64",
            )
        } else {
            (format!("{d}.ELF.parseElf 243"), "RV64")
        };
        for x in ["L", "R"] {
            s += &format!(
                "def elf{x} : {d}.ELF.Elf := ({parse} bytes{x}).getD ⟨ByteArray.empty, {d}.ELF.linux4K, 0, 0, 0, 0, []⟩\n\
                 theorem linuxParsed{x} : {parse} bytes{x} = some elf{x} :=\n  {d}.Replacement.InPlace.eq_some_getD (by {dk})\n"
            );
        }
        s += &format!(
            "\n/-- In place ({note} `ET_EXEC`, the Linux loader model): outside the replaced regions the\n    \
             two files deliver the same bytes and page permissions, and they have the same entry and\n    \
             program header table. -/\n\
             theorem in_place : elfL.entry = elfR.entry ∧ elfL.phdr = elfR.phdr ∧ elfL.phnum = elfR.phnum ∧\n    \
             ∀ x : BitVec 64, {d}.ELF.Image.inZ zone x.toNat = false →\n      \
             elfL.byte x = elfR.byte x ∧ elfL.readable x = elfR.readable x ∧\n        \
             elfL.writable x = elfR.writable x ∧ elfL.executable x = elfR.executable x :=\n  \
             {d}.ELF.Elf.sameOutsideZ_sound (by {dk})\n"
        );
    } else {
        for x in ["L", "R"] {
            s += &format!(
                "def img{x} : {d}.ELF.Image.Image := ({d}.ELF.Image.parse bytes{x}).getD ({d}.ELF.Image.decode ByteArray.empty)\n\
                 theorem parsed{x} : {d}.ELF.Image.parse bytes{x} = some img{x} := {d}.Replacement.InPlace.parse_getD (by {dk})\n"
            );
        }
        s += &format!(
            "\n/-- In place (file images): outside the replaced regions the two images give\n    \
             the same byte and permissions at every link-time address, and they have the same ELF\n    \
             header and program headers. -/\n\
             theorem in_place : imgL.entry = imgR.entry ∧ imgL.phdrs = imgR.phdrs ∧\n    \
             ∀ a : Nat, {d}.ELF.Image.inZ zone a = false →\n      \
             imgL.byte a = imgR.byte a ∧ imgL.readable a = imgR.readable a ∧\n        \
             imgL.writable a = imgR.writable a ∧ imgL.executable a = imgR.executable a :=\n  \
             {d}.ELF.Image.Image.sameOutsideZ_inPlace (by {dk})\n"
        );
    }
    s += "\n#print axioms in_place\n\nend RelCheck\n";
    s
}

/// The JSON verdict and the exit code of several functions replaced in place.
pub fn verify(
    orig: &str,
    patched: &str,
    items: &[Item],
    infer: &str,
    keep: Option<&str>,
) -> (Map<String, Value>, u8) {
    verify_images(orig, patched, items, Some(infer), keep)
}

/// Audit only the layout. This route never runs a semantic checker or
/// returns a semantic success, even if the union covers a whole function.
pub fn layout(
    orig: &str,
    patched: &str,
    names: Vec<String>,
    keep: &str,
) -> (Map<String, Value>, u8) {
    let items = names
        .into_iter()
        .map(|name| Item {
            right: name.clone(),
            name,
            outs: None,
            cert: None,
            lemmas: None,
            strategy: Strategy::Auto,
        })
        .collect::<Vec<_>>();
    verify_images(orig, patched, &items, None, Some(keep))
}

fn verify_images(
    orig: &str,
    patched: &str,
    items: &[Item],
    inference: Option<&str>,
    keep: Option<&str>,
) -> (Map<String, Value>, u8) {
    let res = Map::new();
    if items.is_empty() || (inference.is_some() && items.len() < 2) {
        return fail(
            res,
            "invalid-input",
            "expected two or more functions".into(),
            3,
        );
    }
    let (l, r) = match (image_file(orig, 0), image_file(patched, 0)) {
        (Ok(l), Ok(r)) => (l, r),
        (Err(e), _) | (_, Err(e)) => return fail(res, "invalid-input", e, 3),
    };
    if l.machine != r.machine || !matches!(l.machine, EM_AARCH64 | EM_ARM | EM_RISCV) {
        return fail(
            res,
            "invalid-input",
            "--in-place with several functions requires a pair of AArch64, RV64, or Thumb-2 ELF files"
                .into(),
            3,
        );
    }
    if l.exec != r.exec {
        return fail(
            res,
            "invalid-input",
            "--in-place needs two ET_EXEC files or two ET_DYN files".into(),
            3,
        );
    }
    // the regions, before any proof runs
    let mut zone = Vec::new();
    for it in items {
        let (sl, sr) = match (
            read_spec(&format!("{orig}:{}", it.name)),
            read_spec(&format!("{patched}:{}", it.right)),
        ) {
            (Ok(a), Ok(b)) => (a, b),
            (Err(e), _) | (_, Err(e)) => return fail(res, "invalid-input", e, 3),
        };
        if sl.entry != sr.entry {
            return fail(
                res,
                "invalid-input",
                format!(
                    "--in-place: {} starts at different addresses ({:#x}, {:#x})",
                    it.name, sl.entry, sr.entry
                ),
                3,
            );
        }
        zone.push((sl.entry, (sl.entry + sl.size).max(sr.entry + sr.size)));
    }
    let mut sorted = zone.clone();
    sorted.sort();
    if let Some(w) = sorted.windows(2).find(|w| w[1].0 < w[0].1) {
        return fail(
            res,
            "invalid-input",
            format!(
                "--in-place: the regions [{:#x}, {:#x}) and [{:#x}, {:#x}) overlap",
                w[0].0, w[0].1, w[1].0, w[1].1
            ),
            3,
        );
    }
    let dir = match keep {
        Some(k) => std::path::PathBuf::from(k),
        None => match lean_runtime::workspace("verify-inplace-", None) {
            Ok(w) => w.keep(),
            Err(e) => return fail(res, "tool-error", format!("proof workspace: {e}"), 6),
        },
    };
    if let Err(e) = std::fs::create_dir_all(&dir) {
        return fail(res, "tool-error", format!("{}: {e}", dir.display()), 6);
    }
    let mut res = res;
    // once for the file pair: in place over the union of the regions
    let out = dir.join("InPlace.lean");
    if let Err(e) = std::fs::write(&out, zone_module(&l, &r, &zone)) {
        return fail(res, "tool-error", format!("{}: {e}", out.display()), 6);
    }
    let run = lean_runtime::run(
        &equivalence::lean_dir(),
        &out,
        Mode::Env,
        Limits {
            wall_secs: Some(3600),
            memory: Some("8G"),
            ..Limits::default()
        },
    );
    let zone_json: Vec<_> = zone
        .iter()
        .map(|(a, b)| [format!("{a:#x}"), format!("{b:#x}")])
        .collect();
    let mut in_place = json!({
        "theorem": "RelCheck.in_place",
        "module": out,
        "zone": zone_json,
        "what": if l.machine == EM_ARM {
            "outside the zone the two firmware images have the same bytes and permissions at their link-time addresses, and the same entry and program headers"
        } else if l.exec {
            "outside the zone the two files deliver the same bytes and page permissions, entry and program headers (Linux loader model)"
        } else {
            "outside the zone the two files' images (ET_DYN: link-time addresses) have the same bytes and permissions, ELF header and program headers"
        },
    });
    let zone_ok = run.success() && equivalence::errors(&run.out).is_empty();
    let zone_axs = axioms(&run.out, "in_place");
    if !zone_ok {
        let detail = if run.out.contains("sameOutsideZ") && run.out.contains("is false") {
            "not in place: the files differ outside the replaced regions (bytes, page permissions, \
             entry, program headers or segments; sameOutsideZ is false)"
                .to_string()
        } else {
            equivalence::errors(&run.out)
                .first()
                .cloned()
                .unwrap_or_else(|| equivalence::lean_diagnostic(&run.out).to_string())
        };
        in_place["error"] = json!(detail.clone());
        res.insert("in_place".into(), in_place);
        return fail(res, "not-established", detail, 1);
    }
    if !kernel_axioms(zone_axs.as_ref()) {
        in_place["axioms"] = json!(zone_axs);
        res.insert("in_place".into(), in_place);
        return fail(
            res,
            "not-established",
            "in_place: axioms not accepted by the proof mode, or no axiom report".into(),
            1,
        );
    }
    in_place["axioms"] = json!(zone_axs.unwrap_or_default());
    res.insert("in_place".into(), in_place);
    if let Some(infer) = inference {
        // per function: its level-2 proof on the two files
        let mut functions = Vec::new();
        let mut failed = None;
        for (k, (it, region)) in items.iter().zip(&zone).enumerate() {
            let sub = dir.join(dir_name(k, &it.name));
            let (fr, code) = image::verify(
                &format!("{orig}:{}", it.name),
                &format!("{patched}:{}", it.right),
                Some(&sub.to_string_lossy()),
                false,
                &Level1 {
                    outs: it.outs.clone(),
                    infer: infer.into(),
                    cert: it.cert.clone(),
                    lemmas: it.lemmas.clone(),
                    strategy: it.strategy,
                    ..Default::default()
                },
                None,
            );
            let ok = code == 0 && fr.get("status").and_then(Value::as_str) == Some("verified-l2");
            let mut f = json!({
                "function": it.name,
                "patched": it.right,
                "region": [format!("{:#x}", region.0), format!("{:#x}", region.1)],
                "status": fr.get("status").cloned().unwrap_or(Value::Null),
                "theorem": "RelCheck.deployed_equiv",
                "module": fr.get("module").cloned().unwrap_or(Value::Null),
                "certificate": it.cert,
                "requested_outputs": it.outs,
                "entry_and_live_out_verified": false,
                "precondition": it.cert.as_deref().map(precondition).unwrap_or_default(),
                "lemmas": it.lemmas,
                "axioms": fr.get("axioms").cloned().unwrap_or(Value::Null),
            });
            if !ok {
                f["error"] = fr.get("error").cloned().unwrap_or(Value::Null);
                f["level1"] = fr.get("level1").cloned().unwrap_or(Value::Null);
                failed.get_or_insert_with(|| it.name.clone());
            }
            functions.push(f);
        }
        res.insert("functions".into(), Value::Array(functions));
        if let Some(name) = failed {
            return fail(
                res,
                "not-established",
                format!("{name}: no level-2 equivalence theorem"),
                1,
            );
        }
    }
    // the files must still be the ones whose bytes the theorems embed
    for img in [&l, &r] {
        match image_file(&img.path, 0) {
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
    let kind = |i: &image::Image| if i.exec { "ET_EXEC" } else { "ET_DYN" };
    res.insert("status".into(), json!("verified-l2"));
    res.insert("redistribution_verified".into(), json!(false));
    res.insert("theorem".into(), json!("RelCheck.deployed_equiv"));
    res.insert(
        "target".into(),
        json!(match l.machine {
            EM_AARCH64 => "aarch64",
            EM_ARM => "thumb",
            _ => "riscv64",
        }),
    );
    res.insert(
        "images".into(),
        json!({
            "left": {"path": l.path, "sha256": l.sha256, "type": kind(&l)},
            "right": {"path": r.path, "sha256": r.sha256, "type": kind(&r)},
        }),
    );
    if inference.is_none() {
        res.insert("status".into(), json!("layout-checked"));
        res.insert("theorem".into(), json!("RelCheck.in_place"));
        res.insert("optimization_verified".into(), json!(false));
        res.insert("semantic_composition_verified".into(), json!(false));
        return (res, 0);
    }
    let mut hyps = vec![
        json!({"name": "hL", "category": "l2-relocation",
            "what": "the left file's executable bytes are in memory at their link-time addresses"}),
        json!({"name": "hR", "category": "l2-relocation",
            "what": "the right file's executable bytes are in memory at their link-time addresses"}),
    ];
    if l.machine == EM_AARCH64 {
        hyps.push(json!({"name": "xL", "category": "l2-relocation", "what": "… and executable"}));
        hyps.push(json!({"name": "xR", "category": "l2-relocation", "what": "… and executable"}));
    }
    res.insert("hypotheses".into(), Value::Array(hyps));
    (res, 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn thumb_exec_uses_file_images_for_the_union() {
        let firmware = image::Image {
            path: "firmware.elf".into(),
            sha256: String::new(),
            machine: EM_ARM,
            exec: true,
            base: 0x0800_0000,
        };
        let module = zone_module(&firmware, &firmware, &[(0x0800_0000, 0x0800_0004)]);
        assert!(module.contains("ELF.Image.Image.sameOutsideZ_inPlace"));
        assert!(!module.contains("linuxParsed"));
    }

    #[test]
    fn options_per_function() {
        let names = ["f", "0x10:0x20"];
        assert_eq!(
            per_function("--cert", Some("a.rel"), &names).unwrap(),
            vec![Some("a.rel".into()), Some("a.rel".into())]
        );
        assert_eq!(
            per_function("--cert", Some("0x10:0x20=b.rel"), &names).unwrap(),
            vec![None, Some("b.rel".into())]
        );
        assert_eq!(
            per_function("--cert", Some("f=a.rel,0x10:0x20=b.rel"), &names).unwrap(),
            vec![Some("a.rel".into()), Some("b.rel".into())]
        );
        assert!(per_function("--cert", Some("f=a.rel,g=b.rel"), &names).is_err());
        assert!(per_function("--cert", Some("f=a.rel,f=b.rel"), &names).is_err());
        assert!(per_function("--cert", Some("a.rel,b.rel"), &names).is_err());
        assert_eq!(
            per_function("--cert", None, &names).unwrap(),
            vec![None, None]
        );
    }

    #[test]
    fn strategies() {
        assert!(strategy_arg("path").is_ok());
        assert!(strategy_arg("f=path,g=dag").is_ok());
        assert!(strategy_arg("f=fast").is_err());
        assert_eq!(plain_strategy(Some("dag")).unwrap(), Some(Strategy::Dag));
        assert!(plain_strategy(Some("f=dag")).is_err());
    }

    #[test]
    fn items_of_a_folded_spec() {
        let dir = std::env::temp_dir().join(format!("inplace-multi-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let f = dir.join("a.so");
        std::fs::write(&f, b"\x7fELF....").unwrap();
        let spec = format!("{}:f,0x10:0x20", f.display());
        let (path, items) = spec_items(&spec).unwrap();
        assert_eq!(path, f.to_string_lossy());
        assert_eq!(items, vec!["f", "0x10:0x20"]);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
