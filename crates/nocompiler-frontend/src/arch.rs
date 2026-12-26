//! Target-dispatched assembly representation and analysis facade.
//!
//! For RV64, every operation delegates directly to the existing RV64 modules so
//! RV64 output remains byte-identical. For AArch64 (and Thumb-2 in a follow-up),
//! operations dispatch to the target's parser and analysis module.
use crate::{
    a64_arch, abi::Layout, chc, contract_ir::Summary, contracts, flow, heap, llvm, loops,
    machine::MachineFunc, memory, target::Target, thumb_arch,
};
use nocompiler_logic::integer::checked::lin::{Names, Var};
use nocompiler_typed::rv64::isa::Rv64Reg;
use nocompiler_typed::{
    a64,
    rv64::asm,
    rv64::isa::{Instr, RA, Reg, ZERO},
    thumb,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

pub enum Program {
    Riscv64(Vec<asm::Func>),
    Aarch64(Vec<a64::parse::Func>),
    Thumb(Vec<thumb::parse::Func>),
}

impl Program {
    pub fn parse_selected(body: &str, selected: &BTreeSet<String>, target: Target) -> Self {
        if selected.is_empty() {
            return match target {
                Target::Riscv64 => Self::Riscv64(vec![]),
                Target::Aarch64 => Self::Aarch64(vec![]),
                Target::Thumb => Self::Thumb(vec![]),
            };
        }
        // The checker owns parse diagnostics and includes them in the report.
        // A malformed or unsupported body simply receives no analysis hints.
        match target {
            Target::Riscv64 => Self::Riscv64(
                asm::parse(body)
                    .map(|p| p.funcs)
                    .unwrap_or_default()
                    .into_iter()
                    .filter(|f| selected.contains(&f.name))
                    .collect(),
            ),
            Target::Aarch64 => Self::Aarch64(
                a64::parse::parse(body)
                    .map(|p| p.funcs)
                    .unwrap_or_default()
                    .into_iter()
                    .filter(|f| selected.contains(&f.name))
                    .collect(),
            ),
            Target::Thumb => Self::Thumb(
                thumb::parse::parse(body)
                    .map(|p| p.funcs)
                    .unwrap_or_default()
                    .into_iter()
                    .filter(|f| selected.contains(&f.name))
                    .collect(),
            ),
        }
    }

    pub fn parse_all(body: &str, target: Target) -> Option<Self> {
        match target {
            Target::Riscv64 => asm::parse(body).ok().map(|p| Self::Riscv64(p.funcs)),
            Target::Aarch64 => a64::parse::parse(body).ok().map(|p| Self::Aarch64(p.funcs)),
            Target::Thumb => thumb::parse::parse(body).ok().map(|p| Self::Thumb(p.funcs)),
        }
    }

    pub fn parse_shims(assembly: &str, names: &BTreeSet<String>, target: Target) -> Self {
        let slice_body = |shim: &str| -> Option<String> {
            let marker = assembly.lines().position(|line| {
                crate::symbol_kind(line).is_some_and(|(name, kind)| {
                    name == shim && target.is_function_symbol_kind(kind)
                })
            })?;
            Some(
                assembly
                    .lines()
                    .skip(marker)
                    .take_while(|line| crate::directive(line, ".size").is_none())
                    .collect::<Vec<_>>()
                    .join("\n"),
            )
        };
        match target {
            Target::Riscv64 => Self::Riscv64(
                names
                    .iter()
                    .filter_map(|shim| {
                        let body = slice_body(shim)?;
                        asm::parse(&body)
                            .ok()?
                            .funcs
                            .into_iter()
                            .find(|f| f.name == *shim)
                    })
                    .collect(),
            ),
            Target::Aarch64 => Self::Aarch64(
                names
                    .iter()
                    .filter_map(|shim| {
                        let body = slice_body(shim)?;
                        a64::parse::parse(&body)
                            .ok()?
                            .funcs
                            .into_iter()
                            .find(|f| f.name == *shim)
                    })
                    .collect(),
            ),
            Target::Thumb => Self::Thumb(
                names
                    .iter()
                    .filter_map(|shim| {
                        let body = slice_body(shim)?;
                        thumb::parse::parse(&body)
                            .ok()?
                            .funcs
                            .into_iter()
                            .find(|f| f.name == *shim)
                    })
                    .collect(),
            ),
        }
    }

    pub fn all_calls(&self) -> Vec<(&str, bool)> {
        match self {
            Self::Riscv64(funcs) => funcs.iter().flat_map(flow::calls).collect(),
            Self::Aarch64(funcs) => funcs.iter().flat_map(a64_arch::calls).collect(),
            Self::Thumb(funcs) => funcs.iter().flat_map(thumb_arch::calls).collect(),
        }
    }

    pub fn has_function(&self, name: &str) -> bool {
        match self {
            Self::Riscv64(funcs) => funcs.iter().any(|f| f.name == name),
            Self::Aarch64(funcs) => funcs.iter().any(|f| f.name == name),
            Self::Thumb(funcs) => funcs.iter().any(|f| f.name == name),
        }
    }

    pub fn calls_of(&self, name: &str) -> Vec<(&str, bool)> {
        match self {
            Self::Riscv64(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(|f| flow::calls(f).collect())
                .unwrap_or_default(),
            Self::Aarch64(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(a64_arch::calls)
                .unwrap_or_default(),
            Self::Thumb(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(thumb_arch::calls)
                .unwrap_or_default(),
        }
    }

    pub fn indirect_calls_of(&self, name: &str) -> Vec<(usize, &'static str, i64)> {
        match self {
            Self::Riscv64(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(|f| {
                    f.instrs
                        .iter()
                        .filter_map(|p| {
                            if let Instr::Jalr { rd, rs1, off } = p.instr
                                && (rd, rs1, off) != (ZERO, RA, 0)
                            {
                                Some((p.line, rs1.name(), off))
                            } else {
                                None
                            }
                        })
                        .collect()
                })
                .unwrap_or_default(),
            Self::Aarch64(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(a64_arch::indirect_calls)
                .unwrap_or_default(),
            Self::Thumb(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(thumb_arch::indirect_calls)
                .unwrap_or_default(),
        }
    }

    pub fn function_names(&self) -> Vec<&str> {
        match self {
            Self::Riscv64(funcs) => funcs.iter().map(|f| f.name.as_str()).collect(),
            Self::Aarch64(funcs) => funcs.iter().map(|f| f.name.as_str()).collect(),
            Self::Thumb(funcs) => funcs.iter().map(|f| f.name.as_str()).collect(),
        }
    }

    pub fn target(&self) -> Target {
        match self {
            Self::Riscv64(_) => Target::Riscv64,
            Self::Aarch64(_) => Target::Aarch64,
            Self::Thumb(_) => Target::Thumb,
        }
    }

    pub fn machine_funcs(&self) -> Vec<MachineFunc> {
        match self {
            Self::Riscv64(funcs) => funcs.iter().map(MachineFunc::from_rv64).collect(),
            Self::Aarch64(funcs) => funcs.iter().map(MachineFunc::from_a64).collect(),
            Self::Thumb(funcs) => funcs.iter().map(MachineFunc::from_thumb).collect(),
        }
    }

    pub fn machine_func(&self, name: &str) -> Option<MachineFunc> {
        match self {
            Self::Riscv64(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(MachineFunc::from_rv64),
            Self::Aarch64(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(MachineFunc::from_a64),
            Self::Thumb(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(MachineFunc::from_thumb),
        }
    }

    /// Thumb: the regions each function reaches through a pointer stored in a field of a pointer
    /// parameter (`thumb_arch::nested_requirements`); empty for the other targets.
    pub fn nested_requirements(
        &self,
        raw: &BTreeMap<String, BTreeMap<Reg, Var>>,
        plain: &memory::Requirements,
        callee_borrows: &BTreeMap<String, Vec<thumb_arch::CalleeBorrow>>,
    ) -> BTreeMap<String, thumb_arch::Nested> {
        match self {
            Self::Thumb(funcs) => {
                thumb_arch::nested_requirements(funcs, raw, &BTreeMap::new(), plain, callee_borrows)
            }
            _ => BTreeMap::new(),
        }
    }

    /// `callee_borrows`: the byte borrows of assumed (Thumb) callee contracts, by callee.
    pub fn requirements(
        &self,
        raw: &BTreeMap<String, BTreeMap<Reg, Var>>,
        chc_solver: Option<&Path>,
        callee_borrows: &BTreeMap<String, Vec<thumb_arch::CalleeBorrow>>,
    ) -> (memory::Requirements, BTreeMap<String, usize>) {
        match self {
            Self::Riscv64(funcs) => memory::requirements(funcs, raw, chc_solver),
            Self::Aarch64(funcs) => {
                let mut refined = BTreeMap::new();
                let mut pruned = BTreeMap::new();
                if let Some(solver) = chc_solver {
                    for f in funcs {
                        let edges = chc::unreachable(&MachineFunc::from_a64(f), solver);
                        if !edges.is_empty() {
                            refined.insert(f.name.clone(), edges.len());
                            pruned.insert(f.name.clone(), edges);
                        }
                    }
                }
                (a64_arch::requirements(funcs, raw, &pruned), refined)
            }
            Self::Thumb(funcs) => {
                let mut refined = BTreeMap::new();
                let mut pruned = BTreeMap::new();
                if let Some(solver) = chc_solver {
                    for f in funcs {
                        let edges = chc::unreachable(&MachineFunc::from_thumb(f), solver);
                        if !edges.is_empty() {
                            refined.insert(f.name.clone(), edges.len());
                            pruned.insert(f.name.clone(), edges);
                        }
                    }
                }
                (
                    thumb_arch::requirements(funcs, raw, &pruned, callee_borrows),
                    refined,
                )
            }
        }
    }

    pub fn symbolic_requirements(
        &self,
        layouts: &BTreeMap<String, Layout>,
    ) -> BTreeMap<String, Summary> {
        match self {
            Self::Riscv64(funcs) => memory::symbolic_requirements(funcs, layouts),
            Self::Aarch64(funcs) => a64_arch::symbolic_requirements(funcs, layouts),
            Self::Thumb(funcs) => thumb_arch::symbolic_requirements(funcs, layouts),
        }
    }

    pub fn stack(
        &self,
        requirements: &memory::Requirements,
        budgets: BTreeMap<String, i128>,
        target: Target,
    ) -> BTreeMap<String, String> {
        match self {
            Self::Riscv64(funcs) => memory::stack(funcs, requirements, budgets, target),
            Self::Aarch64(funcs) => a64_arch::stack(funcs, budgets),
            Self::Thumb(funcs) => thumb_arch::stack(funcs, budgets),
        }
    }

    pub fn discover_allocators<'a>(
        &self,
        shims: &Self,
        linked: impl Iterator<Item = &'a String>,
        stack: u64,
    ) -> heap::Specs {
        match (self, shims) {
            (Self::Riscv64(funcs), Self::Riscv64(shims)) => {
                heap::discover(funcs, shims, linked, stack)
            }
            (Self::Aarch64(funcs), Self::Aarch64(shims)) => {
                a64_arch::discover_allocators(funcs, shims, linked, stack)
            }
            (Self::Thumb(funcs), Self::Thumb(shims)) => {
                thumb_arch::discover_allocators(funcs, shims, linked, stack)
            }
            _ => heap::Specs::new(),
        }
    }

    pub fn discover_invariants(&self, layouts: &BTreeMap<String, Layout>) -> serde_json::Value {
        contracts::discover(&self.machine_funcs(), layouts, self.target())
    }

    pub fn affine_locations(
        &self,
        name: &str,
        entry: &flow::State,
        values: &BTreeMap<String, crate::contract_ir::Expr>,
        target: Target,
    ) -> Option<Vec<serde_json::Value>> {
        match self {
            Self::Riscv64(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(|func| llvm::affine_locations(func, entry, values, target)),
            Self::Aarch64(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(|func| a64_arch::affine_locations(func, entry, values)),
            Self::Thumb(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(|func| thumb_arch::affine_locations(func, entry, values)),
        }
    }

    pub fn annotate_loops(
        &self,
        name: &str,
        state: &flow::State,
        names: &mut Names,
        slices: &[loops::Slice],
        ensures: Option<&str>,
    ) -> Option<BTreeMap<usize, String>> {
        let annotations = self
            .machine_func(name)
            .map(|func| loops::annotate_with(&func, state, names, slices, ensures))?;
        Some(match self {
            Self::Thumb(funcs) => match funcs.iter().find(|f| f.name == name) {
                Some(func) => thumb_arch::bind_saved_frame(func, annotations),
                None => annotations,
            },
            _ => annotations,
        })
    }
}
