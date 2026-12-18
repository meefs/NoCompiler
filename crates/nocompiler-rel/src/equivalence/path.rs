//! The ordinary relational certificate check, before placement or ELF binding.
//! The input names refer to Lean declarations made by the image reader.
use crate::certificate::Target;

pub(crate) struct Path<'a> {
    pub target: Target,
    pub sides: &'a str,
    pub certificate: &'a str,
    pub profile: &'a str,
    pub hand: bool,
    pub tactic: &'a str,
    pub theorem: &'a str,
}

impl Path<'_> {
    pub fn linked(target: Target, hand: bool) -> String {
        Path {
            target,
            sides: "codeL DL eL codeR DR eR",
            certificate: "cert",
            profile: "prof",
            hand,
            tactic: "nocompiler_kernel",
            theorem: "partial_equiv",
        }
        .emit()
    }

    pub fn emit(&self) -> String {
        let Self {
            target,
            sides,
            certificate: x,
            profile,
            hand,
            tactic,
            theorem,
        } = self;
        let (isa, profile) = match target {
            Target::Riscv64 => ("RV64", String::new()),
            Target::Aarch64 => ("AArch64", String::new()),
            Target::Thumb => ("Armv7EM", format!("{profile} ")),
        };
        let ns = format!("NoCompiler.ISA.{isa}.Rel");
        let (check, arg, ok) = if *hand {
            ("checkH", " hand", " hand_ok")
        } else {
            ("check", "", "")
        };
        let (pre, obs, proof) = match target {
            Target::Riscv64 => (
                format!("{x}.Pre"),
                format!("{x}.obs"),
                format!("{ns}.PartialEquiv.noUni ({ns}.{check}_soundU rel_ok{ok}) (by {tactic})"),
            ),
            _ => (
                format!("({ns}.Pre {profile}{x})"),
                format!("({ns}.obsOf {x})"),
                format!("{ns}.{check}_sound rel_ok{ok}"),
            ),
        };
        format!(
            "theorem rel_ok : {ns}.{check} {profile}{sides} {x}{arg} = true := by {tactic}\n\
             theorem {theorem} : {ns}.PartialEquiv {profile}{sides} {pre} {obs} :=\n  {proof}\n"
        )
    }
}

/// Parse an unframed certificate against the reader's symbol environment.
/// The fixed observation contract can never inherit a private stack frame.
pub(crate) fn certificate(
    text: &str,
    target: Target,
    fixed: bool,
    labels: Option<(&crate::certificate::Labels, &crate::certificate::Labels)>,
) -> Result<String, String> {
    let count = if target == Target::Thumb { 15 } else { 32 };
    let parsed = crate::certificate::parse_certificate(
        text,
        target,
        Some((0..count).collect()),
        fixed.then_some(0),
        labels.map(|p| p.0),
        labels.map(|p| p.1),
    )?;
    if parsed.frame.is_some()
        || !parsed.reorders.is_empty()
        || !parsed.sums.is_empty()
        || !parsed.raw.calls.is_empty()
        || !parsed.raw.contracts.is_empty()
        || !parsed.raw.contract_pre.is_empty()
        || (target == Target::Aarch64
            && ["same := [", "self := ["]
                .iter()
                .any(|key| !crate::isa::aarch64::cert_addrs(&parsed.cert, key).is_empty()))
    {
        return Err("the unframed path checker requires an ordinary path certificate".into());
    }
    Ok(parsed.cert)
}
