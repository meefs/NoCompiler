//! Assumptions for linked callees that the compiler marks as never returning.
//!
//! LLVM's `noreturn` function attribute comes from the source type: Rust's `!`
//! (as for `core::panicking::panic_bounds_check`) or C's `_Noreturn`. The
//! extern contract `where false` on exit lets a call end its path. It is
//! an assumption, reported with the proof: under the total meaning, the callee
//! ends the run (by `exit`) and uses at most the given stack.
use crate::{arch::Program, build::Symbols, target::Target};
use std::collections::{BTreeMap, BTreeSet};

pub fn contracts(
    program: &Program,
    noreturn: &BTreeSet<String>,
    linked: &Symbols,
    selected: &BTreeSet<String>,
    declared: &BTreeMap<String, String>,
    stack: u64,
    target: Target,
) -> BTreeMap<String, String> {
    let ret0 = target.ret_reg_name(0);
    program
        .all_calls()
        .into_iter()
        .map(|(callee, _)| callee)
        .filter(|callee| {
            noreturn.contains(*callee)
                && linked.contains_key(*callee)
                && !selected.contains(*callee)
                && !declared.contains_key(*callee)
                && callee
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        })
        .map(|callee| {
            // On Thumb a run cannot end the process: a callee that never returns runs forever,
            // which only a `partial` contract (Lean `MeetsFP`) can state.
            let partial = if target == Target::Thumb {
                "partial "
            } else {
                ""
            };
            (
                callee.to_owned(),
                format!(
                    "#: {partial}extern fn {callee} [] out {ret0}: int where false stack {stack}\n"
                ),
            )
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_linked_unselected_noreturn_callees_are_assumed() {
        let source = "
.type f, @function
f:
    call panic
    call helper
.size f, .-f
";
        let funcs = Program::Riscv64(nocompiler_typed::rv64::asm::parse(source).unwrap().funcs);
        let noreturn = BTreeSet::from(["panic".to_owned(), "helper".to_owned()]);
        let linked = Symbols::from([("panic".to_owned(), (0, 4)), ("helper".to_owned(), (4, 4))]);
        let selected = BTreeSet::from(["helper".to_owned()]);
        let assumed = contracts(
            &funcs,
            &noreturn,
            &linked,
            &selected,
            &BTreeMap::new(),
            64,
            Target::Riscv64,
        );
        assert_eq!(
            assumed,
            BTreeMap::from([(
                "panic".to_owned(),
                "#: extern fn panic [] out a0: int where false stack 64\n".to_owned()
            )])
        );
    }
}
