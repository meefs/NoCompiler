//! Adapt normalized relocatable code to the relational checker and transport
//! its theorem. Object parsing, patching and file equality stay in the caller.
use nocompiler_format::relocatable::{self, Isa, Located};
use std::{fs, path::Path};

pub(crate) struct Selector<'a> {
    pub(crate) file: &'a str,
    pub(crate) member: Option<&'a str>,
    pub(crate) function: &'a str,
}

pub(crate) fn selector(input: &str) -> Option<Selector<'_>> {
    let (file, rest) = input.split_once(':')?;
    let path = Path::new(file);
    if !matches!(path.extension().and_then(|e| e.to_str()), Some("o" | "a")) {
        return None;
    }
    let (member, function) = match rest.split_once(':') {
        Some((m, f)) if path.extension().is_some_and(|ext| ext == "a") => (Some(m), f),
        Some(_) => return None,
        None => (None, rest),
    };
    (!function.is_empty() && member.is_none_or(|m| !m.is_empty())).then_some(Selector {
        file,
        member,
        function,
    })
}

pub(crate) fn read(file: &str) -> Result<Vec<u8>, String> {
    fs::read(file).map_err(|e| format!("{file}: {e}"))
}

pub(crate) fn locate<'a>(data: &'a [u8], selector: &Selector<'_>) -> Result<Located<'a>, String> {
    relocatable::locate(data, selector.member, selector.function)
        .map_err(|e| format!("{}: {e}", selector.file))
}

pub(crate) struct ImagePair<'a> {
    pub isa: Isa,
    pub left: &'a [u8],
    pub right: &'a [u8],
    pub offset: u64,
    pub compressed: bool,
    pub terminal: Option<&'a [u8]>,
    pub data: Option<&'a [u8]>,
    pub local: bool,
}

pub(crate) struct Proof {
    pub semantic: String,
    pub canonical: bool,
    pub mixed_block: bool,
    pub imports: &'static str,
}

impl ImagePair<'_> {
    pub fn prove(
        self,
        cert: Option<&Path>,
        hand: bool,
        function: bool,
        refinement: bool,
    ) -> Result<Proof, String> {
        let Self {
            isa,
            left,
            right,
            offset,
            compressed,
            terminal,
            data,
            local,
        } = self;
        let aligned = isa == Isa::Thumb || (!compressed && offset % 4 == 0 && left.len() % 4 == 0);
        let canonical = |semantic| Proof {
            semantic,
            canonical: true,
            mixed_block: false,
            imports: match isa {
                Isa::AArch64 => AARCH64_CERT_IMPORTS,
                Isa::Rv64 => RV64_CERT_IMPORTS,
                Isa::Thumb => THUMB_CERT_IMPORTS,
            },
        };
        if refinement
            && (!function || isa != Isa::AArch64 || local || terminal.is_some() || data.is_some())
        {
            return Err(
                "object refinement requires a relocation-free AArch64 leaf function".into(),
            );
        }
        if let Some(raw) = terminal.or(data) {
            let kind = if terminal.is_some() {
                "call relocation field"
            } else {
                "data relocation fields"
            };
            let l = left
                .strip_suffix(raw)
                .ok_or("missing original relocation field")?;
            let r = right
                .strip_suffix(raw)
                .ok_or_else(|| format!("patch changes the terminal {kind}"))?;
            let generate = if terminal.is_some() {
                terminal_call_proof
            } else {
                terminal_data_proof
            };
            return generate(isa, l, r, cert, hand).map(canonical);
        }
        if cert.is_some() && !aligned {
            return Err(
                "--cert on objects requires Thumb or word-aligned AArch64/ordinary RV64 code"
                    .into(),
            );
        }
        if !local && cert.is_none() && left == right && !function {
            return Ok(Proof {
                semantic: unchanged_proof(isa, left),
                canonical: false,
                mixed_block: false,
                imports: "",
            });
        }
        if aligned {
            return canonical_certificate_proof(isa, left, right, cert, hand, function, refinement)
                .map(canonical);
        }
        if compressed {
            return Ok(Proof {
                semantic: rvc_block_proof(left, right),
                canonical: false,
                mixed_block: true,
                imports: RVC_BLOCK_IMPORTS,
            });
        }
        Err("no placement-independent semantic derivation for this replacement".into())
    }
}

fn words(code: &[u8], length: usize) -> String {
    code.chunks_exact(length)
        .map(|word| {
            let value = word
                .iter()
                .enumerate()
                .fold(0_u32, |acc, (i, b)| acc | (u32::from(*b) << (8 * i)));
            format!("{value}#{}", length * 8)
        })
        .collect::<Vec<_>>()
        .join(",")
}

const RV64_CERT_IMPORTS: &str = "import NoCompiler.Deployment.Binding.RV64Canonical\n\
                                 import NoCompiler.ISA.RV64.Rel.Checker.Soundness\n";

const AARCH64_CERT_IMPORTS: &str = "import NoCompiler.Deployment.Binding.AArch64Canonical\n\
                                    import NoCompiler.ISA.AArch64.Rel.Main\n";

const THUMB_CERT_IMPORTS: &str = "import NoCompiler.Deployment.Binding.ThumbCanonical\n\
                                 import NoCompiler.ISA.Armv7EM.Rel.Main\n";

fn canonical_certificate_proof(
    isa: Isa,
    code_l: &[u8],
    code_r: &[u8],
    cert: Option<&Path>,
    has_hand: bool,
    function_scope: bool,
    refinement: bool,
) -> Result<String, String> {
    use crate::certificate::Target;
    let (target, arch, state, shift, pre, obs, placement) = match isa {
        Isa::Rv64 => (
            Target::Riscv64,
            "RV64",
            "State",
            "Mixed.shiftPc",
            "certificate.Pre",
            "certificate.obs",
            "placed (placeBase p) align wordsL wordsR canonical",
        ),
        Isa::AArch64 => (
            Target::Aarch64,
            "AArch64",
            "Arm64.State",
            "shiftPc",
            "(Pre certificate)",
            "(obsOf certificate)",
            "placed (placeBase p) wordsL wordsR canonical",
        ),
        Isa::Thumb => (
            Target::Thumb,
            "Armv7EM",
            "NoCompiler.ISA.Armv7EM.State",
            "shiftPc",
            "(Pre .withDsp certificate)",
            "(obsOf certificate)",
            "placed .withDsp (placeBase p) align wordsL wordsR canonical",
        ),
    };
    let (
        bridge,
        code,
        domain,
        address,
        address_width,
        word_size,
        register_count,
        bytes,
        profile,
        zone,
    ) = if isa == Isa::Thumb {
        (
            "ThumbCanonical",
            "NoCompiler.ISA.Armv7EM.Code",
            "Dom32",
            "Addr32",
            32,
            2,
            15,
            "thumbBytes",
            ".withDsp ",
            "(obsOf certificate).zone ",
        )
    } else {
        (
            if isa == Isa::AArch64 {
                "AArch64Canonical"
            } else {
                "RV64Canonical"
            },
            "Code",
            "Dom",
            "Word",
            64,
            4,
            32,
            "rvBytes",
            "",
            "",
        )
    };
    let units = if isa == Isa::Thumb {
        "halfwords"
    } else {
        "words"
    };
    let alignment = if isa == Isa::Thumb {
        "(-(placeBase p)).getLsbD 0 = false"
    } else {
        "aligned (-(placeBase p)) 4"
    };
    let mut certificate = cert
        .map(|cert| fs::read_to_string(cert).map_err(|e| format!("{}: {e}", cert.display())))
        .transpose()?
        .unwrap_or_default();
    certificate.push_str(&format!("\nexit {:#x}\n", code_l.len()));
    let parsed = crate::equivalence::path::certificate(&certificate, target, function_scope, None)?;
    let return_style = match isa {
        Isa::Rv64 => (
            &[0x67, 0x80, 0, 0][..],
            "s.reg NoCompiler.Reg.ra",
            "placedReturns (placeBase p) align (placeBase q) alignR wordsL wordsR (by native_decide) (by native_decide) canonical",
        ),
        Isa::AArch64 => (
            &[0xc0, 0x03, 0x5f, 0xd6][..],
            "NoCompiler.ISA.AArch64.reg s NoCompiler.ISA.AArch64.Reg.x30",
            "placedReturns (placeBase p) wordsL wordsR (by native_decide) (by native_decide) canonical",
        ),
        Isa::Thumb => (
            &[0x70, 0x47][..],
            "returnPc (s.reg NoCompiler.ISA.Armv7EM.Reg4.lr)",
            "placedReturns .withDsp (placeBase p) align (placeBase q) alignR wordsL wordsR (by native_decide) (by native_decide) canonical",
        ),
    };
    let (encoding, link, goal) = return_style;
    let has_return = |code: &[u8]| code.chunks_exact(word_size).any(|insn| insn == encoding);
    let returning = has_return(code_l) && has_return(code_r);
    if function_scope && !returning {
        return Err("function replay requires a supported leaf return on both sides".into());
    }
    // Return transfers preserve the caller's absolute link register.
    // Non-returning windows still need a common continuation address.
    let independent = returning && isa != Isa::AArch64;
    let (params, right_base, right_state) = if independent {
        ("p q", "q", "(s.setPc (placeBase q))")
    } else {
        ("p", "p", "s")
    };
    let right_align = if independent {
        format!(
            " (alignR : {})",
            alignment.replace("placeBase p", "placeBase q")
        )
    } else {
        String::new()
    };
    let (shape_check, ret_premises, placement) = if returning {
        (
            "checkedReturns",
            format!(
                "¬ (dom (placeBase p) canonicalL.{units}).mem ({link}) →\n      \
                 ¬ (dom (placeBase {right_base}) canonicalR.{units}).mem ({link}) →\n      "
            ),
            goal,
        )
    } else {
        ("checkedWords", String::new(), placement)
    };
    // Keep the contract check in the audited theorem. A supplied certificate
    // may guide alignment, but may neither restrict inputs nor hide outputs.
    let (fixed, fixed_fact) = if function_scope {
        (
            format!(
                "(certificate.pre.isEmpty = true ∧ certificate.zone = 0 ∧ certificate.entryZone = 0 ∧ certificate.entryMemR = 0 ∧ (List.range {register_count}).all (fun n => certificate.outs.any (fun r => r.val == n)) = true) ∧\n    "
            ),
            "(by native_decide), ",
        )
    } else {
        (String::new(), "")
    };
    let left = words(code_l, word_size);
    let right = words(code_r, word_size);
    let (proof, deployed) = if function_scope && isa == Isa::AArch64 {
        let relation = if refinement {
            "Refinement"
        } else {
            "Equivalence"
        };
        let crate::equivalence::fixed::FixedProof {
            declarations,
            claim,
            term,
        } = crate::equivalence::fixed::prove(
            "canonicalL domainL 0 canonicalR domainR 0",
            "certificate",
            has_hand,
            refinement,
            "native_decide",
        );
        (
            format!("{declarations}\ntheorem canonical : {claim} := {term}\n"),
            format!(
                r#"theorem deployed_equiv (pL pR : Nat) (mL mR : Word → NoCompiler.Machine.Byte)
    (loadedL : Relocatable.Holds originalSection pL mL)
    (loadedR : Relocatable.Holds patchedSection pR mR)
    (_left : aligned (placeBase pL) 4) (_right : aligned (placeBase pR) 4) :
    FileMatches ∧ {fixed}InMem bytesL pL mL ∧ InMem bytesR pR mR ∧
    Placed{relation} canonicalL.words canonicalR.words (placeBase pL) (placeBase pR) :=
  ⟨in_place, {fixed_fact}Relocatable.inMem boundL loadedL, Relocatable.inMem boundR loadedR,
    place{relation} wordsL wordsR (by native_decide) (by native_decide) canonical _ _⟩
"#
            ),
        )
    } else {
        (
            crate::equivalence::path::Path {
                target,
                sides: "canonicalL domainL 0 canonicalR domainR 0",
                certificate: "certificate",
                profile: ".withDsp",
                hand: has_hand,
                tactic: "native_decide",
                theorem: "canonical",
            }
            .emit(),
            format!(
                r#"theorem deployed_equiv ({params} : Nat) (mL mR : {address} → NoCompiler.Machine.Byte)
    (loadedL : Relocatable.Holds originalSection p mL)
    (loadedR : Relocatable.Holds patchedSection {right_base} mR)
    (align : {alignment}){right_align} :
    FileMatches ∧ {fixed}InMem bytesL p mL ∧ InMem bytesR {right_base} mR ∧
    (∀ (s l r : {state}), s.pc = placeBase p →
      RelEntry domainL domainR {zone}({shift} (-(placeBase p)) s) →
      {ret_premises}{pre} ({shift} (-(placeBase p)) s) →
      Run {profile}⟨placeBase p, canonicalL.{units}⟩ (dom (placeBase p) canonicalL.{units}) s l →
      Run {profile}⟨placeBase {right_base}, canonicalR.{units}⟩ (dom (placeBase {right_base}) canonicalR.{units}) {right_state} r →
      {obs}.Eq s l r) :=
  ⟨in_place, {fixed_fact}Relocatable.inMem boundL loadedL, Relocatable.inMem boundR loadedR,
    {placement}⟩

"#
            ),
        )
    };
    Ok(format!(
        r#"
open NoCompiler.ISA.{arch} NoCompiler.ISA.{arch}.Rel NoCompiler.Rel
open NoCompiler.Deployment.Binding.{bridge}

def canonicalL : {code} := ⟨0, #[{left}]⟩
def canonicalR : {code} := ⟨0, #[{right}]⟩
def certificate : Cert := {parsed}
def domainL : {domain} := dom 0 canonicalL.{units}
def domainR : {domain} := dom 0 canonicalR.{units}

{proof}
theorem wordsL : {shape_check} canonicalL.{units} = true := by native_decide
theorem wordsR : {shape_check} canonicalR.{units} = true := by native_decide
def bytesL : CodeBytes := {bytes} sectionOffset canonicalL
def bytesR : CodeBytes := {bytes} sectionOffset canonicalR
theorem boundL : Relocatable.check originalSection sectionOffset bytesL.bytes = true := by native_decide
theorem boundR : Relocatable.check patchedSection sectionOffset bytesR.bytes = true := by native_decide
def placeBase (p : Nat) : {address} := BitVec.ofNat {address_width} (p + sectionOffset)

{deployed}
end ObjectProof
"#
    ))
}

fn terminal_call_proof(
    isa: Isa,
    code_l: &[u8],
    code_r: &[u8],
    cert: Option<&Path>,
    has_hand: bool,
) -> Result<String, String> {
    let generated = canonical_certificate_proof(isa, code_l, code_r, cert, has_hand, false, false)?;
    let (prefix, _) = generated
        .split_once("\ntheorem deployed_equiv")
        .ok_or("missing terminal call prefix proof")?;
    let (addr, addr_width, unit, unit_bytes, bias, profile, zone, bytes) = match isa {
        Isa::Thumb => (
            "Addr32",
            32,
            "halfwords",
            2,
            " + 4",
            ".withDsp ",
            "(obsOf certificate).zone ",
            "thumbBytes",
        ),
        _ => ("Word", 64, "words", 4, "", "", "", "rvBytes"),
    };
    let (binding, displacement, state, pre, obs, shift, premise, opcode, field, args) = match isa {
        Isa::AArch64 => (
            "AArch64Call",
            28,
            "Arm64.State",
            "Pre certificate",
            "(obsOf certificate)",
            "shiftPc",
            "    (alignedCall : delta &&& 3 = 0)\n",
            "theorem callOpcode : callL.instruction &&& 0xfc000000 = 0x94000000 := by native_decide",
            "#[NoCompiler.Deployment.Link.Relocatable.patchWord .a64Call26 0x94000000 (delta.signExtend 64)]",
            (
                "callOpcode",
                "outside alignedCall reaches",
                "wordsL wordsR canonical",
            ),
        ),
        Isa::Rv64 => (
            "RV64CallPair",
            32,
            "State",
            "certificate.Pre",
            "certificate.obs",
            "Mixed.shiftPc",
            "    (range : delta.slt 0x7ffff800#32)\n    (alignedCall : aligned (callL.target symbols) 4)\n    (align : aligned (-(placeBase p)) 4)\n",
            "theorem auipcOpcode : callL.auipc &&& 0xfff = 0x97 := by native_decide\n\
             theorem jalrOpcode : callL.jalr &&& 0xfffff = 0x000080e7 := by native_decide",
            "RV64CallPair.callWords delta",
            (
                "auipcOpcode jalrOpcode",
                "outside range alignedCall reaches atEntry (by native_decide) (by native_decide)",
                "align wordsL wordsR canonical",
            ),
        ),
        Isa::Thumb => (
            "ThumbCall",
            25,
            "NoCompiler.ISA.Armv7EM.State",
            "Pre .withDsp certificate",
            "(obsOf certificate)",
            "shiftPc",
            "    (alignedCall : delta &&& 1 = 0)\n    (evenTarget : (callL.target symbols).getLsbD 0 = false)\n    (align : (-(placeBase p)).getLsbD 0 = false)\n",
            "theorem callOpcode : callL.instruction &&& 0xd000f800 = 0xd000f000 := by native_decide",
            "ThumbCall.callHalfwords delta",
            (
                "callOpcode",
                "outside align evenTarget alignedCall reaches atEntry entry.itClear (by native_decide) (by native_decide) (by native_decide) (by native_decide)",
                "align wordsL wordsR canonical",
            ),
        ),
    };
    let register_count = if isa == Isa::Thumb { 15 } else { 32 };
    let (vector_observation, finish) = if isa == Isa::AArch64 {
        (
            " ∧ l.vregs = r.vregs ∧ l.fpsr = r.fpsr",
            r#"  have observedL := AArch64Call.terminalPreservesVector wordsL
    (by native_decide) outside alignedCall reaches runL
  have sameSize : canonicalL.words.size = canonicalR.words.size := by native_decide
  rw [sameSize] at outside reaches runR
  have observedR := AArch64Call.terminalPreservesVector wordsR
    (by native_decide) outside alignedCall reaches runR
  exact ⟨result, observedL.1.trans observedR.1.symm, observedL.2.trans observedR.2.symm⟩"#,
        )
    } else {
        ("", "  exact result")
    };
    let (word_proof, terminal_args, prefix_args) = args;
    Ok(format!(
        r#"{prefix}
theorem callSites : callL = callR := by native_decide
theorem callOffset : callL.offset = sectionOffset + canonicalL.{unit}.size * {unit_bytes} := by native_decide
{opcode}

def CallObservations : Prop :=
    (List.range {register_count}).all (fun n => certificate.outs.any (fun r => r.val == n)) = true ∧
      certificate.zone = 0 ∧ certificate.entryZone = 0 ∧ certificate.entryMemR = 0
theorem call_observations : CallObservations := by
  unfold CallObservations
  first | native_decide | fail "external call observations require all general registers and zero memory zones"

theorem deployed_equiv (p : Nat) (mL mR : {addr} → NoCompiler.Machine.Byte)
    (symbols : Nat → Nat → {addr}) (delta : BitVec {displacement})
    (loadedL : {binding}.Holds originalSection callL p symbols mL)
    (loadedR : {binding}.Holds patchedSection callR p symbols mR)
{premise}    (reaches : {binding}.callAddress (placeBase p) canonicalL.{unit}.size{bias} + delta.signExtend {addr_width} =
      callL.target symbols)
    (outside : ¬ ({binding}.callDomain (placeBase p) canonicalL.{unit}.size).mem (callL.target symbols)) :
    FileMatches ∧ CallObservations ∧ InMem bytesL p mL ∧ InMem bytesR p mR ∧
    InMem ({bytes} callL.offset ⟨0, {field}⟩) p mL ∧
    InMem ({bytes} callL.offset ⟨0, {field}⟩) p mR ∧
    (∀ (s l r : {state}), s.pc = placeBase p →
      RelEntry domainL domainR {zone}({shift} (-(placeBase p)) s) →
      {pre} ({shift} (-(placeBase p)) s) →
      Run {profile}({binding}.callImage (placeBase p) canonicalL.{unit} delta)
        ({binding}.callDomain (placeBase p) canonicalL.{unit}.size) s l →
      Run {profile}({binding}.callImage (placeBase p) canonicalR.{unit} delta)
        ({binding}.callDomain (placeBase p) canonicalL.{unit}.size) s r →
      {obs}.Eq s l r{vector_observation}) := by
  have pc : BitVec.ofNat {addr_width} (p + callL.offset) =
      {binding}.callAddress (placeBase p) canonicalL.{unit}.size := by
    rw [callOffset, ← Nat.add_assoc, BitVec.ofNat_add]
    rfl
  rw [← callSites] at loadedR
  obtain ⟨inL, callInL⟩ := {binding}.inMemThroughCall boundL loadedL {word_proof} (pc ▸ reaches)
  obtain ⟨inR, callInR⟩ := {binding}.inMemThroughCall boundR loadedR {word_proof} (pc ▸ reaches)
  refine ⟨in_place, call_observations, inL, inR, callInL, callInR, ?_⟩
  intro s l r atEntry entry pre runL runR
  have result := {binding}.placedTerminal (by native_decide) (by native_decide) {terminal_args}
    (fun u v => placed {profile}(placeBase p) {prefix_args} s u v atEntry entry pre) runL runR
{finish}

end ObjectProof
"#
    ))
}

fn terminal_data_proof(
    isa: Isa,
    code_l: &[u8],
    code_r: &[u8],
    cert: Option<&Path>,
    has_hand: bool,
) -> Result<String, String> {
    let generated = canonical_certificate_proof(isa, code_l, code_r, cert, has_hand, false, false)?;
    let (prefix, _) = generated
        .split_once("\ntheorem deployed_equiv")
        .ok_or("missing terminal data prefix proof")?;
    if isa == Isa::Thumb {
        return Ok(format!(
            r#"{prefix}
theorem dataSites : dataL = dataR := by native_decide
theorem dataOffset : dataL.offset = sectionOffset + canonicalL.halfwords.size * 2 := by native_decide

def dataBytes (symbols : Nat → Nat → Addr32) : CodeBytes :=
  thumbBytes dataL.offset ⟨0, NoCompiler.Deployment.Link.ThumbData.halfwords dataL.dest (dataL.target symbols)⟩

theorem deployed_equiv (p : Nat) (mL mR : Addr32 → NoCompiler.Machine.Byte)
    (symbols : Nat → Nat → Addr32)
    (loadedL : ThumbData.Holds originalSection dataL p symbols mL)
    (loadedR : ThumbData.Holds patchedSection dataR p symbols mR)
    (align : (-(placeBase p)).getLsbD 0 = false) :
    FileMatches ∧ InMem bytesL p mL ∧ InMem bytesR p mR ∧
    InMem (dataBytes symbols) p mL ∧ InMem (dataBytes symbols) p mR ∧
    (∀ (s l r : NoCompiler.ISA.Armv7EM.State), s.pc = placeBase p →
      RelEntry domainL domainR (obsOf certificate).zone (shiftPc (-(placeBase p)) s) →
      Pre .withDsp certificate (shiftPc (-(placeBase p)) s) →
      Run .withDsp (ThumbData.dataImage (placeBase p) canonicalL.halfwords dataL.dest (dataL.target symbols))
        (ThumbData.dataDomain (placeBase p) canonicalL.halfwords.size) s l →
      Run .withDsp (ThumbData.dataImage (placeBase p) canonicalR.halfwords dataL.dest (dataL.target symbols))
        (ThumbData.dataDomain (placeBase p) canonicalL.halfwords.size) s r →
      (obsOf certificate).Eq s l r) := by
  rw [← dataSites] at loadedR
  obtain ⟨inL, dataInL⟩ := ThumbData.inMemThroughData boundL loadedL
  obtain ⟨inR, dataInR⟩ := ThumbData.inMemThroughData boundR loadedR
  refine ⟨in_place, inL, inR, dataInL, dataInR, ?_⟩
  intro s l r atEntry entry pre runL runR
  exact ThumbData.placedTerminal (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    align atEntry entry.itClear (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (fun u v => placed .withDsp (placeBase p) align wordsL wordsR canonical s u v atEntry entry pre) runL runR

end ObjectProof
"#
        ));
    }
    let (
        binding,
        state,
        pre,
        obs,
        shift,
        width,
        opcodes,
        words,
        assumptions,
        reaches,
        image_args,
        placed_args,
        prefix_args,
    ) = match isa {
        Isa::AArch64 => (
            "AArch64DataPair",
            "Arm64.State",
            "Pre certificate",
            "(obsOf certificate)",
            "shiftPc",
            21,
            "theorem highOpcode : dataL.high &&& 0x9f00001f#32 = 0x90000000#32 ||| dataL.dest.setWidth 32 := by native_decide\n\
                 theorem lowOpcode : dataL.low &&& 0xffc003ff#32 = 0x91000000#32 ||| dataL.dest.setWidth 32 ||| (dataL.dest.setWidth 32 <<< 5) := by native_decide",
            "AArch64DataPair.dataWords dataL.dest disp ((dataL.target symbols).extractLsb' 0 12)",
            "",
            "(dataL.target symbols >>> 12) - (AArch64DataPair.dataAddress (placeBase p) canonicalL.words.size >>> 12) = disp.signExtend 64",
            "dataL.dest disp (dataL.target symbols)",
            "reaches",
            "wordsL wordsR canonical",
        ),
        Isa::Rv64 => (
            "RV64DataPair",
            "State",
            "certificate.Pre",
            "certificate.obs",
            "Mixed.shiftPc",
            32,
            "theorem highOpcode : dataL.high &&& 0xfff#32 = 0x17#32 ||| (dataL.dest.setWidth 32 <<< 7) := by native_decide\n\
                 theorem lowOpcode : dataL.low &&& 0xfffff#32 = 0x13#32 ||| (dataL.dest.setWidth 32 <<< 7) ||| (dataL.dest.setWidth 32 <<< 15) := by native_decide",
            "RV64DataPair.dataWords dataL.dest disp",
            "    (range : disp.slt 0x7ffff800#32) (align : aligned (-(placeBase p)) 4)\n",
            "RV64DataPair.dataAddress (placeBase p) canonicalL.words.size + disp.signExtend 64 = dataL.target symbols",
            "dataL.dest disp",
            "range reaches",
            "align wordsL wordsR canonical",
        ),
        Isa::Thumb => unreachable!("Thumb terminal data is unsupported"),
    };
    Ok(format!(
        r#"{prefix}
theorem dataSites : dataL = dataR := by native_decide
theorem dataOffset : dataL.offset = sectionOffset + canonicalL.words.size * 4 := by native_decide
{opcodes}

def dataBytes (symbols : Nat → Nat → Word) (disp : BitVec {width}) : CodeBytes :=
  rvBytes dataL.offset ⟨0, {words}⟩

theorem deployed_equiv (p : Nat) (mL mR : Word → NoCompiler.Machine.Byte)
    (symbols : Nat → Nat → Word) (disp : BitVec {width})
    (loadedL : {binding}.Holds originalSection dataL p symbols mL)
    (loadedR : {binding}.Holds patchedSection dataR p symbols mR)
{assumptions}    (reaches : {reaches}) :
    FileMatches ∧ InMem bytesL p mL ∧ InMem bytesR p mR ∧
    InMem (dataBytes symbols disp) p mL ∧ InMem (dataBytes symbols disp) p mR ∧
    (∀ (s l r : {state}), s.pc = placeBase p →
      RelEntry domainL domainR ({shift} (-(placeBase p)) s) →
      {pre} ({shift} (-(placeBase p)) s) →
      Run ({binding}.dataImage (placeBase p) canonicalL.words {image_args})
        ({binding}.dataDomain (placeBase p) canonicalL.words.size) s l →
      Run ({binding}.dataImage (placeBase p) canonicalR.words {image_args})
        ({binding}.dataDomain (placeBase p) canonicalL.words.size) s r →
      {obs}.Eq s l r) := by
  have pc : BitVec.ofNat 64 (p + dataL.offset) =
      {binding}.dataAddress (placeBase p) canonicalL.words.size := by
    rw [dataOffset, ← Nat.add_assoc, BitVec.ofNat_add]
    rfl
  rw [← dataSites] at loadedR
  obtain ⟨inL, dataInL⟩ := {binding}.inMemThroughData boundL loadedL highOpcode lowOpcode (pc ▸ reaches)
  obtain ⟨inR, dataInR⟩ := {binding}.inMemThroughData boundR loadedR highOpcode lowOpcode (pc ▸ reaches)
  refine ⟨in_place, inL, inR, dataInL, dataInR, ?_⟩
  intro s l r atEntry entry pre runL runR
  exact {binding}.placedTerminal (by native_decide) (by native_decide) (by native_decide)
    {placed_args} atEntry (by native_decide) (by native_decide)
    (fun u v => placed (placeBase p) {prefix_args} s u v atEntry entry pre) runL runR

end ObjectProof
"#
    ))
}

const RVC_BLOCK_IMPORTS: &str = "import NoCompiler.Deployment.Binding.RV64MixedLeaf\n";

fn rvc_block_proof(code_l: &[u8], code_r: &[u8]) -> String {
    let left = words(code_l, 1);
    let right = words(code_r, 1);
    let body = |code: &[u8]| {
        if code.ends_with(&[0x82, 0x80]) {
            Some(code.len() - 2)
        } else if code.ends_with(&[0x67, 0x80, 0, 0]) {
            Some(code.len() - 4)
        } else {
            None
        }
    };
    let (block_l, block_r, tail, pre, proof) =
        if let (Some(length_l), Some(length_r)) = (body(code_l), body(code_r)) {
            (
                format!("leftBytes.extract 0 {length_l}"),
                format!("rightBytes.extract 0 {length_r}"),
                r#"
theorem keepL : preservesLink blockL = true := by native_decide
theorem keepR : preservesLink blockR = true := by native_decide
theorem tailL : RV64MixedLeaf.checkedTail blockL leftBytes = true := by native_decide
theorem tailR : RV64MixedLeaf.checkedTail blockR rightBytes = true := by native_decide
"#,
                r#"
      ¬ RV64Placement.inside (placeBase p) leftBytes (RV64MixedLeaf.returnPc s) →
      ¬ RV64Placement.inside (placeBase p) rightBytes (RV64MixedLeaf.returnPc s) →"#,
                r#"RV64MixedLeaf.placed (placeBase p) align alignNeg fitsL fitsR
      safeL safeR planL planR effects keepL keepR tailL tailR"#,
            )
        } else {
            (
                "leftBytes".into(),
                "rightBytes".into(),
                "",
                "",
                "placed (placeBase p) align alignNeg fitsL fitsR safeL safeR planL planR effects",
            )
        };
    format!(
        r#"
open NoCompiler.ISA.RV64.Mixed
open NoCompiler.Deployment.Binding.RV64MixedBlock

def leftBytes : Array Byte := #[{left}]
def rightBytes : Array Byte := #[{right}]
def blockL : Array Byte := {block_l}
def blockR : Array Byte := {block_r}
def bytesL : CodeBytes := rvcBytes sectionOffset ⟨0, leftBytes⟩
def bytesR : CodeBytes := rvcBytes sectionOffset ⟨0, rightBytes⟩
theorem boundL : Relocatable.check originalSection sectionOffset bytesL.bytes = true := by native_decide
theorem boundR : Relocatable.check patchedSection sectionOffset bytesR.bytes = true := by native_decide
theorem planL : checked blockL = true := by native_decide
theorem planR : checked blockR = true := by native_decide
theorem safeL : RV64Placement.positionIndependent blockL = true := by native_decide
theorem safeR : RV64Placement.positionIndependent blockR = true := by native_decide
theorem effects : equalEffects blockL blockR = true := by native_decide
{tail}
def placeBase (p : Nat) : Word := BitVec.ofNat 64 (p + sectionOffset)

theorem deployed_equiv (p : Nat) (mL mR : Word → Byte)
    (loadedL : Relocatable.Holds originalSection p mL)
    (loadedR : Relocatable.Holds patchedSection p mR)
    (align : aligned (placeBase p) 2) (alignNeg : aligned (-(placeBase p)) 2)
    (fitsL : (placeBase p).toNat + leftBytes.size ≤ 2^64)
    (fitsR : (placeBase p).toNat + rightBytes.size ≤ 2^64) :
    FileMatches ∧ InMem bytesL p mL ∧ InMem bytesR p mR ∧
    (∀ s l r : State, s.integer.pc = placeBase p → s.integer.exit = none →{pre}
      RunAt (placeBase p) leftBytes s l → RunAt (placeBase p) rightBytes s r →
      Equivalent l r) :=
  ⟨in_place, Relocatable.inMem boundL loadedL, Relocatable.inMem boundR loadedR,
    {proof}⟩

end ObjectProof
"#
    )
}

fn unchanged_proof(isa: Isa, code: &[u8]) -> String {
    let (image, left_check, holds_type, running) = match isa {
        Isa::Thumb => (
            format!(
                "def at (p : Nat) : NoCompiler.ISA.Armv7EM.Code := ⟨BitVec.ofNat 32 (p + sectionOffset), #[{}]⟩",
                words(code, 2)
            ),
            "thumbBytes sectionOffset (at 0)",
            "BitVec 32 → Byte",
            "NoCompiler.Core.Run (NoCompiler.ISA.Armv7EM.Step .withDsp (at p) .top) (NoCompiler.ISA.Armv7EM.InD [( (at p).base, WINDOW_SIZE)]) s t",
        ),
        Isa::AArch64 => (
            format!(
                "def at (p : Nat) : Code := ⟨BitVec.ofNat 64 (p + sectionOffset), #[{}]⟩",
                words(code, 4)
            ),
            "rvBytes sectionOffset (at 0)",
            "BitVec 64 → Byte",
            "NoCompiler.Core.Run (NoCompiler.ISA.AArch64.Step (at p) .top) (NoCompiler.ISA.AArch64.InD [( (at p).base, WINDOW_SIZE)]) s t",
        ),
        Isa::Rv64 => (
            format!(
                "def at (p : Nat) : NoCompiler.ISA.RV64.Mixed.Image := ⟨BitVec.ofNat 64 (p + sectionOffset), #[{}]⟩",
                words(code, 1)
            ),
            "rvcBytes sectionOffset (at 0)",
            "BitVec 64 → Byte",
            "NoCompiler.Core.Run (NoCompiler.ISA.RV64.Mixed.Step (at p) .top) (fun s => NoCompiler.Machine.Dom.mem [((at p).base, WINDOW_SIZE)] s.integer.pc) s t",
        ),
    };
    // Use an identifier other than Lean's 'at' tactic keyword.
    let image = image.replacen("def at ", "def placedCode ", 1);
    let check = left_check.replace("at 0", "placedCode 0");
    let run = running.replace("at p", "placedCode p");
    format!(
        r#"
{image}
def codeBytes : CodeBytes := {check}

theorem boundL : check originalSection sectionOffset codeBytes.bytes = true := by native_decide
theorem boundR : check patchedSection sectionOffset codeBytes.bytes = true := by native_decide

theorem deployed_equiv (p : Nat) (mL mR : {holds_type})
    (loadedL : Holds originalSection p mL) (loadedR : Holds patchedSection p mR) :
    FileMatches ∧
    InMem codeBytes p mL ∧ InMem codeBytes p mR ∧
    (∀ s t, ({run}) ↔ ({run})) :=
  ⟨in_place, Relocatable.inMem boundL loadedL, Relocatable.inMem boundR loadedR, fun _ _ => Iff.rfl⟩

end ObjectProof
"#
    )
}
