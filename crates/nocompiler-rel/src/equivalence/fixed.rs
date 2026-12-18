//! Shared AArch64 semantics for fixed observations. The caller supplies
//! Lean names for decoded code, domain and entry and binds the resulting
//! statement to the input format. No file or placement policy lives here.
pub(crate) struct FixedProof {
    pub declarations: String,
    pub claim: String,
    pub term: String,
}

pub(crate) fn prove(
    sides: &str,
    certificate: &str,
    hand: bool,
    refinement: bool,
    tactic: &str,
) -> FixedProof {
    let (check, arg, sound) = if hand {
        (
            "checkFixedH",
            " hand",
            "checkFixedH_sound full_observations_ok hand_ok",
        )
    } else {
        ("checkFixed", "", "checkFixed_sound full_observations_ok")
    };
    let ns = "NoCompiler.ISA.AArch64.Rel.ExactVec";
    let declarations = format!(
        "theorem full_observations_ok :\n    {ns}.{check} {sides} {certificate}{arg} = true := by {tactic}\n"
    );
    let (relation, term) = if refinement {
        (
            "FixedRefinement",
            format!("{ns}.refineFixed ({ns}.{sound}) (by verify_leaf) (by verify_leaf)"),
        )
    } else {
        ("FixedEquivalence", format!("{ns}.{sound}"))
    };
    FixedProof {
        declarations,
        claim: format!("{ns}.{relation} {sides}"),
        term,
    }
}
