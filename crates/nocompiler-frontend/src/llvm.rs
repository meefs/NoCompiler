//! Optional candidates from the pinned LLVM toolchain.
use crate::{
    Result,
    build::output,
    contract_ir::{Expr, Input},
    llvm_ir::{self, Function, Instruction, Operand, Type},
    target::Target,
};
use nocompiler_logic::integer::checked::lin::Lin;
use nocompiler_typed::{language::Reg, rv64::asm::Func};
use serde::Deserialize;
use serde_json::{Value as Json, json};
use serde_yaml_ng::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    process::Command,
};

#[derive(Clone, Copy)]
pub struct WordRange {
    pub lower: u64,
    pub upper: u64,
}

#[derive(Clone)]
pub struct LoopTrip {
    /// The LLVM loop header block.
    pub header: String,
    pub iterations: Option<i128>,
    pub count_arg: Option<Reg>,
}

pub struct Frame {
    pub size: i128,
    pub slots: BTreeSet<(i128, i128)>,
}

#[derive(Default)]
pub struct Hints {
    pub loop_regions: BTreeMap<String, BTreeMap<usize, crate::llvm_regions::Region>>,
    pub pointer_regions: BTreeMap<String, BTreeMap<usize, llvm_ir::PointerRegion>>,
    pub entry_layouts: BTreeMap<String, crate::contracts::Layout>,
    /// Why a defined function has no entry layout.
    pub layout_unsupported: BTreeMap<String, String>,
    /// Every function with a body in the module.
    pub defined: BTreeSet<String>,
    /// Source parameter names of each function.
    pub parameter_names: BTreeMap<String, Vec<String>>,
    /// Functions whose first parameter is the hidden `sret` result pointer (Thumb): their
    /// source parameters start at the second.
    pub hidden_result: BTreeSet<String>,
    /// Pointer parameters LLVM proved are not written through, by function.
    pub read_only: BTreeMap<String, BTreeSet<usize>>,
    pub ranges: BTreeMap<String, WordRange>,
    pub affine_results: BTreeMap<String, Expr>,
    pub affine_values: BTreeMap<String, BTreeMap<String, Expr>>,
    pub trips: BTreeMap<String, Vec<LoopTrip>>,
    pub frames: BTreeMap<String, Frame>,
}

pub fn capture(sysroot: &Path, bin: &Path, ir: &Path, dir: &Path, target: Target) -> Result<Hints> {
    let machine = dir.join("llvm-machine.mir");
    output(
        Command::new(bin.join("llc"))
            .args(["-O3", "-stop-after=prolog-epilog", "-o"])
            .arg(&machine)
            .arg(ir),
    )?;
    let machine = machine_functions(&fs::read_to_string(machine)?)?;
    let ir = fs::read_to_string(ir)?;
    let functions = llvm_ir::capture(sysroot, &ir, target)?;
    let analyses: BTreeMap<_, _> = functions
        .iter()
        .filter_map(|(name, function)| Some((name.clone(), crate::llvm_loops::analyze(function)?)))
        .collect();
    let mut affine_results = BTreeMap::new();
    let mut affine_values = BTreeMap::new();
    for (name, function) in &functions {
        if let Some((result, values)) = affine_analysis(function, target.word_bits()) {
            if let Some(result) = result {
                affine_results.insert(name.clone(), result);
            }
            let matched: BTreeMap<_, _> = values
                .into_iter()
                .filter_map(|(id, expr)| Some((function.value_names.get(&id)?.clone(), expr)))
                .collect();
            if !matched.is_empty() {
                affine_values.insert(name.clone(), matched);
            }
        }
    }
    Ok(Hints {
        loop_regions: crate::llvm_regions::infer(&functions, &analyses),
        pointer_regions: functions
            .iter()
            .filter_map(|(name, function)| {
                let regions: BTreeMap<_, _> = function
                    .parameters
                    .iter()
                    .enumerate()
                    .filter_map(|(index, parameter)| Some((index, parameter.region?)))
                    .collect();
                (!regions.is_empty()).then(|| (name.clone(), regions))
            })
            .collect(),
        defined: functions.keys().cloned().collect(),
        hidden_result: functions
            .iter()
            .filter(|(_, f)| f.hidden_result)
            .map(|(name, _)| name.clone())
            .collect(),
        read_only: functions
            .iter()
            .map(|(name, f)| {
                let indices = f.parameters.iter().enumerate().filter(|(_, p)| p.read_only);
                (name.clone(), indices.map(|(i, _)| i).collect())
            })
            .collect(),
        parameter_names: functions
            .iter()
            .map(|(name, f)| {
                (
                    name.clone(),
                    f.parameters.iter().map(|p| p.name.clone()).collect(),
                )
            })
            .collect(),
        entry_layouts: functions
            .iter()
            .filter_map(|(name, function)| {
                if !function.direct_register_abi {
                    return None;
                }
                use crate::abi::{Arg, Int, Ret};
                let signed_word = Int::signed_word(target);
                let output = match function.result {
                    Type::Void => Ret::Void,
                    // A returned pointer is a word; callers learn nothing about it.
                    Type::Word | Type::NarrowInteger | Type::Pointer => Ret::Int(signed_word),
                    Type::Other | Type::Words(_) => return None,
                };
                let args = function
                    .parameters
                    .iter()
                    .map(|parameter| match parameter.ty {
                        Type::Pointer => Some(Arg::Ptr),
                        // Without an extension attribute the upper bits are unspecified.
                        Type::NarrowInteger => {
                            Some(Arg::Int(parameter.extended.unwrap_or(signed_word)))
                        }
                        Type::Word => Some(Arg::Int(signed_word)),
                        Type::Words(n) => Some(Arg::Words(n)),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()?;
                let layout = crate::abi::Layout {
                    output,
                    args,
                    is_unsafe: true,
                };
                // Every argument in a register, or (Thumb) a word on the stack after r3:
                // AAPCS32 splits a composite between r3 and the stack and aligns a 64-bit
                // stack argument, which the entry contract does not describe.
                let limit = target.first_arg_reg() + target.max_arg_regs();
                let fits = layout.registers_for(target).all(|(_, arg, reg)| {
                    reg + arg.registers_for(target) <= limit
                        || (target == Target::Thumb
                            && reg >= limit
                            && (*arg == Arg::Ptr
                                || arg.int().is_some_and(|int| !int.is_pair_for(target))))
                });
                fits.then(|| (name.clone(), layout))
            })
            .collect(),
        layout_unsupported: functions
            .iter()
            .filter_map(|(name, function)| {
                let reason = if !function.direct_register_abi {
                    "an ABI attribute (byval, sret, inreg, ...) changes its register convention"
                } else if matches!(function.result, Type::Other | Type::Words(_)) {
                    "its result is not an integer, a pointer or void"
                } else if function.parameters.iter().any(|p| p.ty == Type::Other) {
                    "a parameter is not an integer or a pointer"
                } else {
                    return None;
                };
                Some((name.clone(), reason.to_owned()))
            })
            .collect(),
        ranges: functions
            .iter()
            .filter_map(|(name, function)| {
                let (lower, upper) =
                    crate::llvm_loops::return_range_for(function, target.word_bits())?;
                Some((name.clone(), WordRange { lower, upper }))
            })
            .collect(),
        affine_results,
        affine_values,
        trips: loop_trips(&functions, &analyses, target),
        frames: frames(&machine, target),
    })
}

struct MachineFunction {
    name: String,
    stack_size: Option<i128>,
    stack_objects: Vec<(i128, i128)>,
}

fn machine_functions(document: &str) -> Result<Vec<MachineFunction>> {
    let mut functions = Vec::new();
    for item in serde_yaml_ng::Deserializer::from_str(document) {
        let document = Value::deserialize(item)?;
        let Some(name) = document.get("name").and_then(Value::as_str) else {
            // The initial YAML document contains the embedded LLVM module.
            continue;
        };
        let stack_size = document
            .get("frameInfo")
            .and_then(|frame| frame.get("stackSize"))
            .and_then(Value::as_i64)
            .map(i128::from);
        let stack_objects = document
            .get("stack")
            .and_then(Value::as_sequence)
            .into_iter()
            .flatten()
            .filter_map(|object| {
                Some((
                    i128::from(object.get("offset")?.as_i64()?),
                    i128::from(object.get("size")?.as_i64()?),
                ))
            })
            .collect();
        functions.push(MachineFunction {
            name: name.to_owned(),
            stack_size,
            stack_objects,
        });
    }
    Ok(functions)
}

fn frames(machine: &[MachineFunction], target: Target) -> BTreeMap<String, Frame> {
    let align = target.stack_align();
    machine
        .iter()
        .filter_map(|function| {
            let size = function.stack_size?;
            if size <= 0 || size % align != 0 {
                return None;
            }
            let slots: BTreeSet<_> = function
                .stack_objects
                .iter()
                .filter_map(|&(offset, length)| {
                    let start = size.checked_add(offset)?;
                    let end = start.checked_add(length)?;
                    (start >= 0 && start < end && end <= size).then_some((start, end))
                })
                .collect();
            (!slots.is_empty()).then_some((function.name.clone(), Frame { size, slots }))
        })
        .collect()
}

fn loop_trips(
    functions: &BTreeMap<String, Function>,
    analyses: &BTreeMap<String, crate::llvm_loops::Analysis>,
    target: Target,
) -> BTreeMap<String, Vec<LoopTrip>> {
    let first_arg = target.first_arg_reg();
    analyses
        .iter()
        .filter_map(|(name, analysis)| {
            let function = &functions[name];
            // Parameter i is in arg reg i only if every parameter takes one register.
            let one_register = function
                .parameters
                .iter()
                .all(|p| matches!(p.ty, Type::Word | Type::Pointer));
            let trips: Vec<_> = analysis
                .loops
                .iter()
                .filter_map(|l| {
                    let backedges = l.backedges.as_ref()?;
                    let iterations = if backedges.terms.is_empty() {
                        Some(backedges.constant.checked_add(1)?).filter(|&n| n > 0)
                    } else {
                        None
                    };
                    let count_arg = crate::llvm_regions::count_parameter(function, backedges)
                        .filter(|_| one_register)
                        .and_then(|index| Some(Reg(first_arg + u8::try_from(index).ok()?)));
                    Some(LoopTrip {
                        header: l.header_name.clone(),
                        iterations,
                        count_arg,
                    })
                })
                .collect();
            (!trips.is_empty()).then(|| (name.clone(), trips))
        })
        .collect()
}

fn affine_analysis(
    function: &Function,
    word_bits: u8,
) -> Option<(Option<Expr>, BTreeMap<usize, Expr>)> {
    let size = function.blocks.len();
    let mut dependencies = vec![BTreeSet::new(); size];
    let block_index: BTreeMap<_, _> = function
        .blocks
        .iter()
        .enumerate()
        .map(|(ix, block)| (block.id, ix))
        .collect();
    for (index, block) in function.blocks.iter().enumerate() {
        for to in &block.successors {
            dependencies[*block_index.get(to)?].insert(index);
        }
    }
    let mut remaining: Vec<_> = dependencies.iter().map(BTreeSet::len).collect();
    let mut pending: BTreeSet<_> = (0..size).filter(|&index| remaining[index] == 0).collect();
    let mut returned = None;
    let mut common_return = true;
    let mut values: BTreeMap<_, _> = function
        .parameters
        .iter()
        .enumerate()
        .filter(|(_, parameter)| matches!(parameter.ty, Type::Word | Type::Pointer))
        .map(|(index, parameter)| (parameter.id, Expr::input(Input::Value(index))))
        .collect();
    let mut slots = BTreeSet::new();
    let mut exits = vec![BTreeMap::new(); size];
    while let Some(index) = pending.pop_first() {
        let mut incoming = dependencies[index].iter().map(|&index| &exits[index]);
        let mut stored = incoming.next().cloned().unwrap_or_default();
        for other in incoming {
            stored.retain(|slot, value| other.get(slot) == Some(value));
        }
        let block = &function.blocks[index];
        for instruction in &block.instructions {
            let resolve = |operand| match operand {
                Operand::Constant(value) => Some(Expr::constant(value)),
                Operand::Value(id) => values.get(&id).cloned(),
            };
            let binary = |a, b| resolve(a).zip(resolve(b));
            let output = match *instruction {
                Instruction::Return(value) => {
                    if let Some(value) = resolve(value) {
                        common_return &= returned.as_ref().is_none_or(|prior| prior == &value);
                        returned = Some(value);
                    } else {
                        common_return = false;
                    }
                    None
                }
                Instruction::Alloca(slot) => {
                    slots.insert(slot);
                    None
                }
                Instruction::Store(value, slot) => {
                    if slots.contains(&slot) {
                        if let Some(value) = resolve(value) {
                            stored.insert(slot, value);
                        } else {
                            stored.remove(&slot);
                        }
                    } else {
                        stored.clear();
                    }
                    None
                }
                Instruction::Clobber => {
                    stored.clear();
                    None
                }
                Instruction::Load(id, slot) => Some((id, stored.get(&slot).cloned())),
                Instruction::Phi(id, Type::Word, ref args) => {
                    let mut incoming = args.iter().map(|&(operand, _)| resolve(operand));
                    Some((
                        id,
                        incoming
                            .next()
                            .flatten()
                            .filter(|first| incoming.all(|value| value.as_ref() == Some(first))),
                    ))
                }
                Instruction::Add(id, a, b) => {
                    Some((id, binary(a, b).and_then(|(a, b)| a.add(&b, 1))))
                }
                Instruction::Sub(id, a, b) => {
                    Some((id, binary(a, b).and_then(|(a, b)| a.add(&b, -1))))
                }
                Instruction::Mul(id, a, b) => Some((
                    id,
                    binary(a, b).and_then(|(a, b)| {
                        if a.terms.is_empty() {
                            b.scale(a.constant)
                        } else if b.terms.is_empty() {
                            a.scale(b.constant)
                        } else {
                            None
                        }
                    }),
                )),
                Instruction::Shift(id, a, b) => Some((
                    id,
                    binary(a, b).and_then(|(a, b)| {
                        if b.terms.is_empty() && (0..i128::from(word_bits)).contains(&b.constant) {
                            a.scale(1i128 << b.constant)
                        } else {
                            None
                        }
                    }),
                )),
                // Other values have no affine reading here; they define no slot.
                _ => None,
            };
            if let Some((id, Some(value))) = output {
                values.insert(id, value);
            }
        }
        exits[index] = stored;
        for to in block.successors.iter().collect::<BTreeSet<_>>() {
            let next = *block_index.get(to)?;
            remaining[next] -= 1;
            if remaining[next] == 0 {
                pending.insert(next);
            }
        }
    }
    let complete = remaining.iter().all(|&count| count == 0);
    let scalar_return =
        function.result == Type::Word && function.parameters.iter().all(|p| p.ty == Type::Word);
    Some((
        returned.filter(|_| complete && common_return && scalar_return),
        values,
    ))
}

/// Match definitions by the affine expression computed in both IRs. Results
/// are candidates and identify every matching live location before each point.
pub fn affine_locations(
    func: &Func,
    entry: &crate::flow::State,
    values: &BTreeMap<String, Expr>,
    target: Target,
) -> Vec<Json> {
    let first_arg = target.first_arg_reg();
    let mut by_expression = BTreeMap::<Lin, Vec<&str>>::new();
    for (name, expr) in values {
        let lowered =
            expr.terms
                .iter()
                .try_fold(Lin::konst(expr.constant), |sum, (&input, &coef)| {
                    let Input::Value(index) = input else {
                        return None;
                    };
                    sum.add(
                        &entry
                            .reg(Reg(first_arg + u8::try_from(index).ok()?))?
                            .scale(coef)?,
                    )
                });
        if let Some(lowered) = lowered {
            by_expression.entry(lowered).or_default().push(name);
        }
    }
    let mut result = Vec::new();
    for (index, state) in crate::flow::analyze_rv64(func, entry.clone())
        .into_iter()
        .enumerate()
    {
        let Some(state) = state else { continue };
        for (reg, expr) in &state.regs {
            if let Some(values) = by_expression.get(expr) {
                result.push(
                    json!({"instruction": index, "register": target.reg_name(*reg), "values": values}),
                );
            }
        }
        for (&(base, offset), expr) in &state.words {
            if base == crate::flow::ENTRY_SP
                && let Some(values) = by_expression.get(expr)
                && let Ok(offset) = i64::try_from(offset)
            {
                result.push(
                    json!({"instruction": index, "entry_sp_offset": offset, "values": values}),
                );
            }
        }
    }
    result
}
