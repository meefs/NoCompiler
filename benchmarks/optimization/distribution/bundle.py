#!/usr/bin/env python3
"""Package pinned real objects and independently replay their whole-function proofs."""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BENCH = HERE.parent
CATALOG = json.loads((HERE / "catalog.json").read_text())


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require_digest(path, expected):
    if sha(path) != expected:
        raise ValueError(f"unexpected SHA-256 for {path}")


def run(*args, env=None):
    subprocess.run(args, check=True, env=env)


def report(command, path, env):
    with path.open("w") as output:
        subprocess.run(command, stdout=output, check=True, env=env)
    return json.loads(path.read_text())


def extract(archives, name, member, output):
    with output.open("wb") as file:
        subprocess.run(["llvm-ar", "p", archives / name, member],
                       check=True, stdout=file)


def prepare(archives, fn, out):
    spec = CATALOG[fn]
    if "archive" not in spec:
        raise ValueError("this function requires --from-sources")
    contract = out / "contract"
    contract.mkdir()
    member = spec.get("member", f"{fn}.o")
    extract(archives, spec["archive"] + ".a", member, out / "original.o")
    extract(archives, spec["archive"] + "-patched.a", member, out / "optimized.o")
    shutil.copyfile(BENCH / spec["original_annotations"], contract / "original.s")
    candidate = (BENCH / spec["candidate_annotations"]).read_text()
    if symbol := spec.get("candidate_symbol"):
        candidate = candidate.replace(symbol, fn)
    if padding := spec.get("candidate_padding"):
        lines = []
        for line in candidate.splitlines():
            if line.startswith(".size"):
                lines.extend(["    udf #0"] * padding)
            lines.append(line)
        candidate = "\n".join(lines) + "\n"
    (contract / "candidate.s").write_text(candidate)
    shutil.copyfile(BENCH / spec["certificate"], contract / "certificate.rel")


def prepare_source(fn, out):
    spec = CATALOG[fn]
    if "baseline_elf" not in spec:
        raise ValueError("this function requires --archives")
    contract = out / "contract"
    contract.mkdir()
    for role, annotation in (("original", "original"), ("optimized", "candidate")):
        source = (BENCH / spec[annotation + "_annotations"]).read_text()
        path = contract / f"{annotation}.s"
        path.write_text(source + f"\n.type {fn},@function\n.size {fn}, .-{fn}\n")
        run("clang", "--target=riscv64-none-elf", "-march=rv64g_zba_zbb",
            "-mno-relax", "-c", path, "-o", out / f"{role}.o")
    baseline = BENCH / spec["baseline_elf"]
    require_digest(baseline, spec["baseline_elf_sha256"])
    with tempfile.TemporaryDirectory() as scratch:
        raw = Path(scratch) / "text.bin"
        run("llvm-objcopy", "--dump-section", f".text={raw}", out / "original.o")
        code = raw.read_bytes()
        offset = spec["baseline_file_offset"]
        if baseline.read_bytes()[offset:offset + len(code)] != code:
            raise ValueError("original function does not match the recorded linked image")
    # Reuse the already checked table from Person.Requant.Defs. The checker
    # validates its entries again, against the new object code and signature.
    defs = (BENCH / spec["certificate_definitions"]).read_text()
    refs = dict(re.findall(r"^\s*def (ref_\d+) : List \(Tm × Bool\) × List Logic.Cert := (.*)$",
                           defs, re.M))
    cert = re.search(r"^\s*def cert : Cert := (.*)$", defs, re.M).group(1)
    (contract / "certificate.rel").write_text(
        re.sub(r"\bref_\d+\b", lambda match: refs[match.group()], cert) + "\n"
    )
    lemmas = (BENCH / spec["lemmas"]).read_text().replace(
        "proof lean requant_fast.lean ", "proof lean requant_bundle.lean.in "
    )
    (contract / "lemmas.lem").write_text(lemmas)
    shutil.copyfile(BENCH / spec["helper"], contract / "requant_bundle.lean.in")


def inputs(fn):
    files = ("original.o", "optimized.o", "contract/original.s",
             "contract/candidate.s", "contract/certificate.rel")
    if "lemmas" in CATALOG[fn]:
        files += ("contract/lemmas.lem", "contract/requant_bundle.lean.in")
    return files


def copy_inputs(fn, source, destination):
    (destination / "contract").mkdir()
    for name in inputs(fn):
        shutil.copyfile(source / name, destination / name)


def verify_inputs(fn, out):
    spec = CATALOG[fn]
    require_digest(out / "original.o", spec["original_sha256"])
    require_digest(out / "optimized.o", spec["optimized_sha256"])
    require_digest(out / "contract/original.s", spec["original_contract_sha256"])
    require_digest(out / "contract/candidate.s", spec["candidate_annotation_sha256"])
    require_digest(out / "contract/certificate.rel", spec["certificate_sha256"])
    if "lemmas" in spec:
        require_digest(out / "contract/lemmas.lem", spec["lemmas_sha256"])
        require_digest(out / "contract/requant_bundle.lean.in", spec["helper_sha256"])


def prove(tool, fn, out):
    verify_inputs(fn, out)
    spec = CATALOG[fn]
    env = os.environ.copy()
    # Only a locally trusted CLI and Lean installation may be used. Do not
    # load proof modules or use identity pins supplied by the submission.
    for variable in ("LEAN_PATH", "NOCOMPILER_PROOF_SHA256", "NOCOMPILER_CONTRACT_SHA256"):
        env.pop(variable, None)
    env.update(NOCOMPILER_AUDIT_HAND="1",
               NOCOMPILER_ORIGINAL_SHA256=spec["original_sha256"],
               NOCOMPILER_ANNOTATIONS_SHA256=spec["original_contract_sha256"])
    proof = out / "proof"
    proof.mkdir()
    contract = out / "contract"
    options = []
    if "lemmas" in spec:
        options += ["--strategy", "path", "--sext", "a0,a1,a2",
                    "--lemmas", contract / "lemmas.lem"]
    result = report(
        [tool, "equiv", "prove", f"{out / 'original.o'}:{fn}",
         f"{out / 'optimized.o'}:{fn}", "--annotations",
         f"{contract / 'original.s'},{contract / 'candidate.s'}",
         "--cert", contract / "certificate.rel", "--property", "refinement",
         "--keep", proof, *options],
        proof / "report.json", env,
    )
    placement = result.get("typed_image_binding", {}).get("placement_conditions", {})
    if (result.get("status") != "typed-code-proved"
            or result.get("scope") != "function"
            or result.get("proof") not in ("total", "total-left")
            or not placement.get("signature_permissions")
            or result.get("theorem") != "RelCheck.placed_refinement"
            or (spec.get("require_frame", True) and not result.get("frame_condition_verified"))
            or not result["typed_image_binding"]["placement_verified"]
            or not result["typed_image_binding"]["artifact_bytes_verified"]):
        raise ValueError("whole-function typed placement proof was not established")
    receipt = result["audited_module"]
    pin = receipt["bundle_sha256"]
    env["NOCOMPILER_PROOF_SHA256"] = pin

    # Exercise distinct formats and placements with the very same proof.
    links = out / "links"
    links.mkdir()
    for side, base in (("original", "0x40000"), ("optimized", "0x60000")):
        obj = out / f"{side}.o"
        run("llvm-ar", "rcsD", links / f"{side}.a", obj)
        run("ld.lld", f"-Ttext={base}", "-e", fn, obj, "-o", links / f"{side}.elf")
        run("ld.lld", "-shared", f"-Ttext={base}", obj, "-o", links / f"{side}.so")
    for fmt in ("a", "elf", "so"):
        result = report([tool, "proof", "bind", proof,
                         f"{links / ('original.' + fmt)}:{fn}",
                         f"{links / ('optimized.' + fmt)}:{fn}"],
                        links / f"{fmt}.json", env)
        if (result.get("status") != "typed-code-bound"
                or result.get("bundle_sha256") != pin
                or not result.get("conditional_loading_verified")):
            raise ValueError(f"link binding not established for {fmt}")

    performance = spec["performance"]
    if performance is not None and "original_cycles" in performance:
        performance = dict(performance)
        performance["estimated_cycle_reduction_percent"] = round(
            100 * (1 - performance["optimized_cycles"] / performance["original_cycles"]), 2
        )
    entry_contract = []
    for line in (contract / "original.s").read_text().splitlines():
        if line.startswith("#:"):
            entry_contract.append(line[2:].strip())
        elif line.strip() and not line.startswith(("#", "@", "//")):
            break
    if performance is not None and "original_ms" in performance:
        performance = dict(performance)
        performance["whole_program_time_reduction_percent"] = round(
            100 * (1 - performance["optimized_ms"] / performance["original_ms"]), 2
        )
    metadata = {
        "schema": 1, "function": fn, "library": spec["library"],
        "library_version": spec["version"],
        "isa": spec.get("isa", "Thumb-2"),
        "abi": spec.get("abi", "AAPCS32 VFP (hard-float build)"),
        "target": spec.get("target", "thumbv7em-none-eabihf"),
        "cpu": spec.get("cpu", "cortex-m7"),
        "cpu_features": spec.get("cpu_features", ["ARMv7E-M DSP", "FPv5-D16 build ABI"]),
        "endianness": "little",
        "original_sha256": sha(out / "original.o"),
        "optimized_sha256": sha(out / "optimized.o"),
        "original_contract_sha256": sha(contract / "original.s"),
        "candidate_annotation_sha256": sha(contract / "candidate.s"),
        "certificate_sha256": sha(contract / "certificate.rel"),
        "contract": "contract/original.s",
        "entry_contract": entry_contract,
        "proof": "proof/report.json", "bundle_sha256": pin,
        "scope": "function",
        "property": "conditional-placed-total-refinement",
        "placement_conditions": placement,
        "verified_link_formats": ["a", "elf", "so"],
        "redistribution_verified": False, "dynamic_relocations_verified": False,
        "performance": performance,
    }
    if "baseline_elf_sha256" in spec:
        metadata["baseline_elf_sha256"] = spec["baseline_elf_sha256"]
        metadata["baseline_file_offset"] = spec["baseline_file_offset"]
    (out / "metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tool", required=True, type=Path, help="trusted nocompiler executable")
    parser.add_argument("--function", required=True, choices=CATALOG)
    parser.add_argument("--out", required=True, type=Path, help="a new bundle directory")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archives", type=Path, help="original and patched archive directory")
    mode.add_argument("--from-sources", action="store_true", help="assemble a catalogued linked function")
    mode.add_argument("--verify", type=Path, help="submitted function directory to replay")
    args = parser.parse_args()
    tool = args.tool.resolve(strict=True)
    out = args.out.resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    if out.exists():
        raise FileExistsError(out)
    # A metadata file is written only after proof and link validation.
    # Keep generated source paths stable throughout the local proof build.
    out.mkdir()
    if args.archives:
        prepare(args.archives.resolve(), args.function, out)
    elif args.from_sources:
        prepare_source(args.function, out)
    else:
        copy_inputs(args.function, args.verify.resolve(), out)
    prove(tool, args.function, out)
    print(out)


if __name__ == "__main__":
    main()
