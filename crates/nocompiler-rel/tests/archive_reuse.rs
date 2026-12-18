//! Run by benchmarks/optimization/test_thumb_relinked.sh on a fresh audited proof.
use nocompiler_rel::api::reuse::{Link, thumb_refinement};
use std::{env, path::PathBuf};

#[test]
#[ignore = "requires the archives and audited module from test_thumb_relinked.sh"]
fn reuse_framed_proof() {
    let var = |name: &str| env::var(format!("REUSE_{name}")).unwrap();
    let path = |name: &str| PathBuf::from(var(name));
    let function = var("FUNCTION");
    let member = var("MEMBER");
    let objects = [path("L"), path("R")];
    let images = [path("ELF_L"), path("ELF_R")];
    let link = |i: usize| Link {
        object: &objects[i],
        member: (objects[i].extension().unwrap() == "a").then_some(member.as_str()),
        function: &function,
        image: &images[i],
        entry: var(["ENTRY_L", "ENTRY_R"][i]).parse().unwrap(),
    };
    let proof = path("MODULE");
    let digest = var("DIGEST");
    let report = thumb_refinement(&proof, &digest, link(0), link(1)).unwrap();
    assert_eq!(report.module_sha256, digest);
    for (i, bound) in [&report.left, &report.right].iter().enumerate() {
        use sha2::{Digest, Sha256};
        let hash = |p: &PathBuf| format!("{:x}", Sha256::digest(std::fs::read(p).unwrap()));
        assert_eq!(bound.object_sha256, hash(&objects[i]));
        assert_eq!(bound.image_sha256, hash(&images[i]));
        assert_eq!(bound.link_entry, link(i).entry);
    }
    std::fs::write(path("REPORT"), serde_json::to_vec_pretty(&report).unwrap()).unwrap();
    if link(0).entry == link(1).entry {
        let wrong = Link {
            image: &images[0],
            ..link(1)
        };
        let reason = thumb_refinement(&proof, &digest, link(0), wrong).unwrap_err();
        assert!(
            reason.contains("Tactic `native_decide` evaluated that the proposition"),
            "{reason}"
        );
    }
    if function == "arm_dot_prod_q15" && env::var_os("REUSE_COMBINED").is_some() {
        nocompiler_proof::axioms::run_lean_with_imports(
            &nocompiler_proof::lean_dir::default_lean_dir(),
            &include_str!("DotWitness.lean")
                .replace("@LEFT@", &format!("{:?}", images[0]))
                .replace("@RIGHT@", &format!("{:?}", images[1])),
            "DotWitness.checked",
            Default::default(),
            proof.parent(),
        )
        .unwrap();
    }
    assert_eq!(
        thumb_refinement(&proof, "invalid", link(0), link(1)).unwrap_err(),
        "unexpected Stage2 module digest"
    );
}
