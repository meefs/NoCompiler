pub use crate::abi::Layout;
use crate::{
    abi::{Arg, FieldKind, Permission, Ret},
    contract_ir::{Expr, Input, Pointer, Summary, ViewEnd},
    flow::{ENTRY_SP, State, address_for, analyze_detailed, entry},
    loops::Slice,
    machine::{MachineFunc, MachineOp},
    memory::Regions,
    target::Target,
};
use nocompiler_logic::integer::checked::lin::{Lin, Names, Var};
use nocompiler_typed::language::Reg;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

pub type Rules = BTreeMap<String, BTreeMap<String, String>>;

pub fn pointers(layout: &Layout, target: Target) -> BTreeMap<Reg, Var> {
    layout
        .registers_for(target)
        .filter(|(_, arg, _)| **arg == Arg::Ptr)
        .map(|(_, _, register)| (Reg(register), Var(register.into())))
        .collect()
}

pub fn discover(
    funcs: &[MachineFunc],
    layouts: &BTreeMap<String, Layout>,
    target: Target,
) -> Value {
    let mut candidates = Rules::new();
    let mut witnesses = BTreeMap::<String, Vec<String>>::new();
    let mut conflicting = BTreeSet::new();
    let word_bytes = target.word_bytes();
    for f in funcs {
        let Some(layout) = layouts.get(&f.name) else {
            continue;
        };
        for (_, arg, register) in layout.registers_for(target) {
            if let Arg::Ref {
                align,
                permission: Permission::ReadWrite,
                aggregate: Some(aggregate),
                ..
            } = arg
                && *align >= word_bytes
            {
                let name = aggregate.type_path.as_str();
                let (words, arrays): (Vec<_>, Vec<_>) = aggregate
                    .fields
                    .iter()
                    .partition(|field| field.kind == FieldKind::Word);
                let mut pairs = words.iter().flat_map(|word| {
                    let bound = field_growth_bound(f, Reg(register), i128::from(word.offset));
                    arrays.iter().filter_map(move |array| {
                        let FieldKind::Array(capacity) = array.kind else {
                            return None;
                        };
                        (capacity > 0 && bound.is_some_and(|max| max <= capacity))
                            .then_some((word.path.as_str(), array.path.as_str()))
                    })
                });
                if let (Some((field, array)), None) = (pairs.next(), pairs.next()) {
                    let pair = BTreeMap::from([(field.to_owned(), array.to_owned())]);
                    if candidates
                        .get(name)
                        .is_some_and(|previous| *previous != pair)
                    {
                        conflicting.insert(name.to_owned());
                    }
                    candidates.insert(name.to_owned(), pair);
                    witnesses
                        .entry(name.to_owned())
                        .or_default()
                        .push(f.name.clone());
                }
            }
        }
    }
    candidates.retain(|name, _| !conflicting.contains(name));
    Value::Object(
        candidates
            .iter()
            .map(|(n, p)| (n.clone(), json!({"fields":p,"witnesses":witnesses[n]})))
            .collect(),
    )
}

/// Candidate length invariants `0 <= field <= capacity` for the struct referents of the
/// selected functions: every word field against the type's only fixed-capacity array.
/// The checker refutes candidates a mutable borrow does not preserve (Houdini); the
/// survivors are entry requirements that callers outside the selection must meet.
pub fn invariant_candidates<'a>(
    layouts: impl Iterator<Item = &'a Layout>,
    target: Target,
) -> Rules {
    let word_bytes = target.word_bytes();
    let mut candidates = Rules::new();
    for arg in layouts.flat_map(|layout| &layout.args) {
        let Arg::Ref {
            align,
            aggregate: Some(aggregate),
            ..
        } = arg
        else {
            continue;
        };
        let arrays: Vec<_> = aggregate
            .fields
            .iter()
            .filter(|field| matches!(field.kind, FieldKind::Array(capacity) if capacity > 0))
            .collect();
        let [array] = arrays.as_slice() else {
            continue;
        };
        if *align < word_bytes {
            continue;
        }
        let rules: BTreeMap<_, _> = aggregate
            .fields
            .iter()
            .filter(|field| field.kind == FieldKind::Word)
            .map(|field| (field.path.clone(), array.path.clone()))
            .collect();
        if !rules.is_empty() {
            candidates.insert(aggregate.type_path.clone(), rules);
        }
    }
    candidates
}

/// Types with a candidate invariant on a mutable borrow of `layout`.
pub fn mutable_types(layout: &Layout) -> BTreeSet<String> {
    layout
        .args
        .iter()
        .filter_map(|arg| match arg {
            Arg::Ref {
                permission: Permission::ReadWrite,
                aggregate: Some(aggregate),
                ..
            } => Some(aggregate.type_path.clone()),
            _ => None,
        })
        .collect()
}

fn field_growth_bound(func: &MachineFunc, base: Reg, offset: i128) -> Option<u64> {
    let isa = func.isa;
    let object = Var(0);
    let field = Var(1);
    let mut start = State {
        regs: BTreeMap::from([(isa.sp_reg, Lin::var(ENTRY_SP))]),
        words: BTreeMap::new(),
    };
    start.regs.insert(base, Lin::var(object));
    start.words.insert((object, offset), Lin::var(field));
    let target = Lin::var(object).add_const(offset);
    let updated = Lin::var(field).add_const(1);
    func.points
        .iter()
        .zip(analyze_detailed(func, start))
        .filter_map(|(point, state)| {
            let (
                MachineOp::Store {
                    rs,
                    base: store_base,
                    offset: off,
                    width,
                    ..
                },
                Some(state),
            ) = (&point.op, state)
            else {
                return None;
            };
            (*width == isa.word_bytes
                && address_for(&state.exact, *store_base, *off, isa) == target
                && state.exact.reg_for(*rs, isa) == updated)
                .then(|| state.unsigned_max(*rs))
        })
        .max()
}

/// A source contract independent of the register assignment.
#[derive(Default)]
pub struct SourceContract {
    raw: BTreeMap<usize, (Expr, u64, bool)>,
    /// Where each raw-pointer requirement comes from (D3).
    origins: BTreeMap<usize, &'static str>,
    view: Option<Pointer>,
    view_end: Option<ViewEnd>,
    result: Option<Expr>,
    fields: BTreeMap<(usize, u64), Expr>,
    initialized: BTreeSet<(usize, u64)>,
    /// Header-length borrows from source annotations.
    inband: BTreeMap<usize, crate::source_annotations::Inband>,
    /// A source exit condition and the source parameter names it uses.
    ensures: Option<(String, Vec<String>)>,
    /// Source entry conditions and the source parameter names they use.
    requires: Option<(Vec<String>, Vec<String>)>,
    /// Pairs of parameter borrows that do not overlap.
    disjoint: Vec<(usize, usize)>,
}

impl SourceContract {
    pub fn add_llvm_loop_regions(
        &mut self,
        regions: &BTreeMap<usize, crate::llvm_regions::Region>,
    ) {
        for (&argument, region) in regions {
            let extent = Expr {
                constant: i128::from(region.extra),
                terms: BTreeMap::from([(
                    Input::Value(region.count_argument),
                    i128::from(region.stride),
                )]),
            };
            self.raw.insert(
                argument,
                (extent, u64::from(region.alignment), region.write),
            );
            self.origins.insert(argument, "llvm-loop-recurrence");
        }
    }

    /// Requirements written in the source (`nocompiler.borrow`), which take precedence.
    pub fn add_source_requirements(
        &mut self,
        requirements: &crate::source_annotations::Requirements,
        alignments: &BTreeMap<usize, crate::llvm_ir::PointerRegion>,
    ) {
        for (&argument, borrow) in &requirements.borrows {
            let alignment = requirements
                .alignment
                .get(&argument)
                .copied()
                .or_else(|| alignments.get(&argument).map(|r| r.alignment))
                .unwrap_or(1);
            self.raw
                .insert(argument, (borrow.bytes.clone(), alignment, borrow.write));
            self.origins.insert(argument, "source-annotation");
        }
        for (&argument, inband) in &requirements.inband {
            self.raw.remove(&argument);
            self.inband.insert(argument, inband.clone());
            self.origins.insert(argument, "source-annotation");
        }
        if let Some(formula) = &requirements.ensures {
            self.ensures = Some((formula.clone(), requirements.params.clone()));
        }
        for (a, other) in &requirements.disjoint {
            if let crate::source_annotations::Other::Param(b) = other {
                self.disjoint.push((*a, *b));
            }
        }
        if !requirements.requires.is_empty() {
            self.requires = Some((requirements.requires.clone(), requirements.params.clone()));
        }
    }

    /// Mark every requirement as coming from `origin`.
    pub fn labeled(mut self, origin: &'static str) -> Self {
        self.origins = self
            .raw
            .keys()
            .map(|&argument| (argument, origin))
            .collect();
        self
    }

    /// The basis of each argument's entry condition: its source type, a source
    /// annotation, compiler metadata, or the accesses of the compiled code.
    pub fn provenance(
        &self,
        layout: &Layout,
        machine: Option<&Regions>,
        types: &'static str,
        target: Target,
    ) -> Value {
        let word_bits = target.word_bits();
        layout
            .registers_for(target)
            .map(|(index, arg, register)| {
                let origin = match arg {
                    Arg::Int(int) if int.bits < word_bits => "abi-extension",
                    Arg::Int(_) | Arg::Words(_) => "none",
                    Arg::Slice { .. } | Arg::Ref { .. } | Arg::Box { .. } => types,
                    Arg::Ptr => self.origins.get(&index).copied().unwrap_or_else(|| {
                        if machine.is_some_and(|m| m.contains_key(&Reg(register))) {
                            "machine-accesses"
                        } else {
                            "none"
                        }
                    }),
                };
                (index.to_string(), json!(origin))
            })
            .collect::<serde_json::Map<_, _>>()
            .into()
    }

    /// The object size a pointer's type gives (`dereferenceable`): it replaces a region
    /// inferred from the code's accesses, which describes what the code reads rather than
    /// what the caller is promised.
    pub fn add_llvm_regions(&mut self, regions: &BTreeMap<usize, crate::llvm_ir::PointerRegion>) {
        for (&argument, region) in regions {
            let inferred = self.origins.get(&argument) == Some(&"machine-accesses");
            if inferred || !self.raw.contains_key(&argument) {
                self.raw.insert(
                    argument,
                    (
                        Expr::constant(i128::from(region.bytes)),
                        region.alignment,
                        !region.read_only,
                    ),
                );
                self.origins.insert(argument, "llvm-dereferenceable");
            }
        }
    }

    pub fn with_machine_raw(mut self, machine: Self, use_source: bool) -> Self {
        if !use_source {
            self = Self::default();
        }
        for (argument, (extent, align, mode)) in machine.raw {
            if !extent.terms.is_empty() && !self.raw.contains_key(&argument) {
                self.raw.insert(argument, (extent, align, mode));
                self.origins.insert(
                    argument,
                    machine
                        .origins
                        .get(&argument)
                        .copied()
                        .unwrap_or("machine-accesses"),
                );
            }
        }
        self
    }
}

pub(crate) fn input_name(input: Input) -> String {
    match input {
        Input::Value(i) => format!("x{i}"),
        Input::Length(i) => format!("n{i}"),
    }
}

fn supported_expression(layout: &Layout, expression: &Expr, target: Target) -> bool {
    expression.terms.keys().all(|input| match *input {
        Input::Value(i) => layout
            .args
            .get(i)
            .is_some_and(|a| a.is_exact_int_for(target)),
        Input::Length(i) => layout
            .args
            .get(i)
            .is_some_and(|a| matches!(a, Arg::Slice { .. })),
    })
}

fn tracked_borrow(layout: &Layout, argument: usize) -> bool {
    layout
        .args
        .get(argument)
        .is_some_and(Arg::is_tracked_borrow)
}

fn extent_covers(layout: &Layout, extent: &Expr, end: &Expr, target: Target) -> bool {
    extent.add(end, -1).is_some_and(|difference| {
        difference.constant >= 0
            && difference.terms.iter().all(|(&input, &coefficient)| {
                coefficient >= 0
                    && match input {
                        Input::Length(_) => true,
                        Input::Value(index) => layout.args[index].is_nonnegative_int_for(target),
                    }
            })
    })
}

pub fn infer_source(layout: &Layout, summary: &Summary, target: Target) -> SourceContract {
    let mut contract = SourceContract::default();
    let word_bits = target.word_bits();
    let word_bytes = target.word_bytes();
    for (i, arg) in layout.args.iter().enumerate() {
        if *arg != Arg::Ptr {
            continue;
        }
        let mut ends = Vec::new();
        let mut align = 1;
        let mut write = false;
        let mut compatible = true;
        for access in summary.accesses.iter().filter(|a| a.argument == i) {
            let Some(end) = access.offset.add(&access.bytes, 1) else {
                compatible = false;
                break;
            };
            if !supported_expression(layout, &end, target)
                || access.alignment == 0
                || access.offset.constant % i128::from(access.alignment) != 0
                || access
                    .offset
                    .terms
                    .values()
                    .any(|c| *c % i128::from(access.alignment) != 0)
            {
                compatible = false;
                break;
            }
            align = align.max(access.alignment);
            write |= access.write;
            ends.push(end);
        }
        if compatible
            && let Some(end) = ends.iter().find(|extent| {
                (extent.constant > 0 || (extent.constant == 0 && !extent.terms.is_empty()))
                    && extent.terms.values().all(|&c| c > 0)
                    && ends
                        .iter()
                        .all(|end| extent_covers(layout, extent, end, target))
            })
        {
            contract.raw.insert(i, (end.clone(), align, write));
        }
    }
    if layout.output == Ret::Pair
        && let Some(view) = &summary.returned_view
        && layout
            .args
            .get(view.argument)
            .is_some_and(Arg::is_borrowed_region)
        && supported_expression(layout, &view.offset, target)
        && view
            .length
            .as_ref()
            .is_some_and(|n| supported_expression(layout, n, target))
    {
        contract.view = Some(view.clone());
    }
    if layout.output == Ret::Pair
        && contract.view.is_none()
        && let Some(view) = &summary.view_end
        && layout
            .args
            .get(view.argument)
            .is_some_and(Arg::is_borrowed_region)
        && supported_expression(layout, &view.end, target)
    {
        contract.view_end = Some(view.clone());
    }
    if matches!(layout.output, Ret::Int(int) if int.bits == word_bits)
        && let Some(value) = &summary.returned_scalar
        && supported_expression(layout, value, target)
    {
        contract.result = Some(value.clone());
    }
    for &(i, offset) in &summary.initialized_words {
        if tracked_borrow(layout, i) && offset % word_bytes == 0 {
            contract.initialized.insert((i, offset));
        }
    }
    for (&(i, offset), value) in &summary.field_writes {
        if tracked_borrow(layout, i)
            && offset % word_bytes == 0
            && supported_expression(layout, value, target)
        {
            contract.fields.insert((i, offset), value.clone());
        }
    }
    contract
}

pub fn source_report(
    layout: &Layout,
    summary: Option<&Summary>,
    contract: &SourceContract,
    target: Target,
) -> Value {
    let arguments: Vec<_> = layout
        .args
        .iter()
        .enumerate()
        .map(|(index, arg)| match arg {
            Arg::Slice {
                element,
                align,
                permission,
            } => json!({"argument": index, "kind": arg.kind_for(target),
                        "capacity_bytes": format!("{element}*n{index}"),
                        "alignment": align.to_string(), "permission": permission.keyword()}),
            Arg::Ref {
                size,
                align,
                permission,
                ..
            } => json!({"argument": index, "kind": arg.kind_for(target), "capacity_bytes": size.to_string(),
                        "alignment": align.to_string(), "permission": permission.keyword()}),
            Arg::Box { size, align } => json!({"argument": index, "kind": "box",
                                               "bytes": size.to_string(),
                                               "alignment": align.to_string(), "ownership": "take"}),
            Arg::Int(int) => json!({"argument": index, "kind": arg.kind_for(target), "int": int.to_string()}),
            Arg::Ptr => json!({"argument": index, "kind": arg.kind_for(target)}),
            Arg::Words(n) => json!({"argument": index, "kind": arg.kind_for(target), "words": n}),
        })
        .collect();
    let requirements: Vec<_> = contract
        .raw
        .iter()
        .map(|(argument, (bytes, alignment, write))| {
            json!({"argument": argument, "bytes": bytes.render(input_name),
                   "alignment": alignment, "access": if *write { "rw" } else { "ro" }})
        })
        .collect();
    let accessed: Vec<_> = summary
        .into_iter()
        .flat_map(|s| &s.accesses)
        .map(|access| {
            json!({"argument": access.argument, "offset": access.offset.render(input_name),
                   "bytes": access.bytes.render(input_name), "alignment": access.alignment,
                   "write": access.write})
        })
        .collect();
    let updated: Vec<_> = contract
        .fields
        .iter()
        .map(|((argument, offset), value)| {
            json!({"argument": argument, "offset": offset, "value": value.render(input_name)})
        })
        .collect();
    let view = contract.view.as_ref().map(|view| {
        json!({"argument": view.argument, "offset": view.offset.render(input_name),
               "length": view.length.as_ref().map(|n| n.render(input_name))})
    });
    json!({
        "arguments": arguments,
        "result_abi_shape": layout.output.kind(),
        "mir_analyzed": summary.is_some(),
        "mir_widened_view_joins": summary.map_or(0, |s| s.widened_view_joins),
        "mir_accesses": accessed,
        "raw_requirements": requirements,
        "returned_view": view,
        "returned_view_end": contract.view_end.as_ref().map(|view|
            json!({"argument": view.argument, "stride": view.stride, "offset": view.end.render(input_name)})),

        "scalar_result": contract.result.as_ref().map(|e| e.render(input_name)),
        "field_writes": updated,
        "initialized_words": contract.initialized,
        "drop_arguments": summary.map(|s| &s.drops),
        "unresolved_mir_access": summary.is_some_and(|s| s.unresolved_access),
    })
}

pub struct Contract {
    pub text: String,
    pub names: Names,
    pub state: State,
    pub slices: Vec<Slice>,
    /// The exit condition from a source annotation, over `result`.
    pub ensures: Option<String>,
}

#[allow(clippy::too_many_arguments)]
pub fn build(
    symbol: &str,
    layout: &Layout,
    requirements: Option<&Regions>,
    source: Option<&SourceContract>,
    (llvm_range, llvm_result): (Option<crate::llvm::WordRange>, Option<&Expr>),
    declared: &Rules,
    heap: bool,
    target: Target,
) -> Result<Contract, String> {
    let mut names = Names::default();
    let mut state = if target == Target::Riscv64 {
        entry()
    } else {
        State::default()
    };
    let mut slices = vec![];
    let mut params = vec![];
    let mut inputs = vec![];
    let mut borrow = vec![];
    let mut take = vec![];
    let mut pre = vec![];
    let mut post = vec![];
    let assigned: Vec<u8> = layout.registers_for(target).map(|(_, _, r)| r).collect();
    let uword = target.unsigned_word_type();
    let word_bytes = target.word_bytes();
    let addr_limit = target.addr_limit_expr();
    let ret0 = target.ret_reg_name(0);
    let ret1 = target.ret_reg_name(1);
    let mut dynamic_slices = vec![];
    let mut words = BTreeMap::new();
    let mut inband_lengths = BTreeMap::<String, String>::new();
    let mut ensures = None;
    let mut param = |name: String| {
        let var = names.fresh(&name);
        params.push(name);
        var
    };
    if heap {
        borrow.push("Heap".to_owned());
    }
    // Thumb word arguments after r3, at `entry sp + offset`: `(offset, name)`.
    let mut stack_args: Vec<(u64, String)> = vec![];
    let first_stack = target.first_arg_reg() + target.max_arg_regs();
    for (index, arg) in layout.args.iter().enumerate() {
        let register = assigned[index];
        let reg = Reg(register);
        let reg_name = target.reg_name(reg);
        if target == Target::Thumb && register >= first_stack {
            // AAPCS32: the stacked argument is the word at `sp + 4*(register - 4)`; the
            // contract binds it as a read-only `i32` field of the caller's argument area.
            let offset = 4 * u64::from(register - first_stack);
            let name = if arg.int().is_some() {
                format!("x{index}")
            } else {
                format!("p{index}")
            };
            let var = param(name.clone());
            stack_args.push((offset, name.clone()));
            if let Arg::Int(int) = arg {
                if int.is_register_value_for(target) {
                    words.insert(Input::Value(index), var);
                }
                if let (_, Some((lower, upper))) = int.register_for(target) {
                    pre.push(format!("{lower} <= {name} < {upper}"));
                }
            } else if let Arg::Ref {
                size,
                align,
                permission,
                ..
            } = arg
            {
                borrow.push(format!("{name} |-> bytes[{size}] {}", permission.keyword()));
                if *align > 1 {
                    pre.push(format!("{align} | {name}"));
                }
            } else if layout.is_unsafe
                && let Some((bytes, alignment, write)) = source.and_then(|s| s.raw.get(&index))
            {
                let size = if bytes.terms.is_empty() {
                    bytes.constant.to_string()
                } else {
                    bytes.render(input_name)
                };
                let permission = if *write { "rw" } else { "ro" };
                borrow.push(format!("{name} |-> bytes[{size}] {permission}"));
                if *alignment > 1 {
                    pre.push(format!("{alignment} | {name}"));
                }
                pre.push(format!("{name} + ({size}) < {addr_limit}"));
            }
            continue;
        }
        if let Arg::Int(int) = arg
            && int.is_pair_for(target)
        {
            // AAPCS register pair: the checker relates the value to the two words.
            let name = format!("x{index}");
            param(name.clone());
            let hi_name = target.reg_name(Reg(register + 1));
            let ty = if int.signed { "i64" } else { "u64" };
            inputs.push(format!("{reg_name}:{hi_name}: {ty}({name})"));
            continue;
        }
        if let Arg::Words(n) = arg {
            // A struct by value: one integer per word register, unrelated to each other.
            for word in 0..*n {
                let name = format!("x{index}_{word}");
                let var = param(name.clone());
                let reg = Reg(register + word);
                state.regs.insert(reg, Lin::var(var));
                inputs.push(format!("{}: int({name})", target.reg_name(reg)));
            }
            continue;
        }
        if let Arg::Int(int) = arg {
            let name = format!("x{index}");
            let var = param(name.clone());
            if int.is_register_value_for(target) {
                words.insert(Input::Value(index), var);
            }
            state.regs.insert(reg, Lin::var(var));
            let (kind, range) = int.register_for(target);
            inputs.push(format!("{reg_name}: {kind}({name})"));
            if let Some((lower, upper)) = range {
                pre.push(format!("{lower} <= {name} < {upper}"));
            }
            continue;
        }
        let base = format!("p{index}");
        if *arg == Arg::Ptr {
            if !layout.is_unsafe {
                inputs.push(format!("{reg_name}: int"));
                continue;
            }
            let machine_region = requirements.and_then(|r| r.get(&reg));
            if let Some(inband) = source.and_then(|s| s.inband.get(&index)) {
                // A read-only header whose big-endian field at `offset` is the length of a
                // read-only body: the field's bytes are byte fields, so the length is
                // fixed at entry; the header and the body are separate capabilities.
                let var = param(base.clone());
                inputs.push(format!("{reg_name}: int({base})"));
                state.regs.insert(reg, Lin::var(var));
                let bytes: Vec<String> = (0..4).map(|j| format!("{base}_b{j}")).collect();
                for b in &bytes {
                    param(b.clone());
                    pre.push(format!("0 <= {b} < 256"));
                }
                let fields: Vec<String> = bytes
                    .iter()
                    .enumerate()
                    .map(|(j, b)| format!("{}: u8({b})", inband.offset + j as u64))
                    .collect();
                let length = format!(
                    "16777216*{} + 65536*{} + 256*{} + {}",
                    bytes[0], bytes[1], bytes[2], bytes[3]
                );
                borrow.push(format!(
                    "{base} |-> bytes[{}] ro {{{}}}",
                    inband.header,
                    fields.join(", ")
                ));
                borrow.push(format!("{base} |-> bytes[{length}] ro"));
                inband_lengths.insert(inband.name.clone(), format!("({length})"));
                continue;
            }
            if let Some((bytes, alignment, write)) = source.and_then(|s| s.raw.get(&index)) {
                let var = param(base.clone());
                inputs.push(format!("{reg_name}: int({base})"));
                state.regs.insert(reg, Lin::var(var));
                let mut alignment = i128::from(*alignment);
                let mut write = *write;
                // A source annotation is the declared contract: the code must fit it.
                let declared = source
                    .and_then(|s| s.origins.get(&index))
                    .is_some_and(|origin| *origin == "source-annotation");
                let size = if bytes.terms.is_empty() {
                    let mut length = bytes.constant;
                    if let Some(region) = machine_region.filter(|_| !declared) {
                        length = length.max(region.bytes);
                        alignment = alignment.max(region.alignment);
                        write |= region.mode() == "rw";
                    }
                    // A declared borrow that states no alignment takes the one the code needs
                    // (an entry condition each caller proves, as without the annotation).
                    if let Some(region) = machine_region.filter(|_| declared && alignment == 1) {
                        alignment = region.alignment;
                    }
                    length.to_string()
                } else {
                    bytes.render(input_name)
                };
                let permission = if write { "rw" } else { "ro" };
                borrow.push(format!("{base} |-> bytes[{size}] {permission}"));
                if alignment > 1 {
                    pre.push(format!("{alignment} | {base}"));
                }
                // A declared buffer is an object and does not wrap around the address space.
                if !bytes.terms.is_empty() || declared {
                    pre.push(format!("{base} + ({size}) < {addr_limit}"));
                }
                if bytes.constant == 0
                    && bytes.terms.len() == 1
                    && let Some((&input, &stride)) = bytes.terms.first_key_value()
                {
                    dynamic_slices.push((var, input, stride));
                }
            } else if let Some(region) = machine_region {
                let var = param(base.clone());
                if target == Target::Thumb {
                    // The entry binding, for loop invariants (Thumb keeps only listed registers).
                    state.regs.insert(reg, Lin::var(var));
                }
                inputs.push(format!("{reg_name}: int({base})"));
                borrow.push(format!(
                    "{base} |-> bytes[{}] {}",
                    region.bytes,
                    region.mode()
                ));
                if region.alignment > 1 {
                    pre.push(format!("{} | {base}", region.alignment));
                }
            } else {
                inputs.push(format!("{reg_name}: int"));
            }
            continue;
        }
        let var = param(base.clone());
        state.regs.insert(reg, Lin::var(var));
        let (size, align, permission, aggregate) = match arg {
            Arg::Box { size, align } => {
                inputs.push(format!("{reg_name}: {uword}({base})"));
                if let Some(bound) = target.unsigned_word_bound(&base) {
                    pre.push(bound);
                }
                take.push(format!("{base} |-> bytes[{size}] rw heap"));
                pre.extend([format!("{base} != 0"), format!("{align} | {base}")]);
                continue;
            }
            Arg::Slice {
                element,
                align,
                permission,
            } => (*element, *align, *permission, None),
            Arg::Ref {
                size,
                align,
                permission,
                aggregate,
            } => (*size, *align, *permission, Some(aggregate)),
            Arg::Int(_) | Arg::Ptr | Arg::Words(_) => {
                unreachable!("scalar arguments are handled above")
            }
        };
        let permission = permission.keyword();
        inputs.push(format!("{reg_name}: int({base})"));
        let mut region = size.to_string();
        if let Arg::Slice { .. } = arg {
            let length = format!("n{index}");
            let length_var = param(length.clone());
            words.insert(Input::Length(index), length_var);
            let len_reg = Reg(register + 1);
            let len_reg_name = target.reg_name(len_reg);
            inputs.push(format!("{len_reg_name}: {uword}({length})"));
            if let Some(bound) = target.unsigned_word_bound(&length) {
                pre.push(bound);
            }
            state.regs.insert(len_reg, Lin::var(length_var));
            if size > 0 {
                slices.push(Slice {
                    base: var,
                    length: length_var,
                    stride: i128::from(size),
                });
            }
            region = format!("{size}*{length}");
        }
        let mut cap = format!("{base} |-> bytes[{region}] {permission}");
        if let Some(aggregate) = aggregate.filter(|_| target.supports_borrow_entry_fields()) {
            let mut entry_fields = vec![];
            let mut exit_fields = vec![];
            if let Some(aggregate) = aggregate
                && let Some(rules) = declared.get(&aggregate.type_path)
            {
                let ty = &aggregate.type_path;
                for (field, array) in rules {
                    let info = aggregate.field(field).zip(aggregate.field(array)).and_then(
                        |(word, array)| match (word.kind, array.kind) {
                            (FieldKind::Word, FieldKind::Array(capacity))
                                if align >= word_bytes =>
                            {
                                Some((word.offset, capacity))
                            }
                            _ => None,
                        },
                    );
                    let Some((offset, capacity)) = info else {
                        return Err(format!(
                            "invalid length/array invariant for {ty}: {field}, {array}"
                        ));
                    };
                    let name = format!("field{index}_{}", entry_fields.len());
                    state
                        .words
                        .insert((var, i128::from(offset)), Lin::var(param(name.clone())));
                    entry_fields.push(format!("{offset}: int({name})"));
                    pre.push(format!("0 <= {name} <= {capacity}"));
                    if permission == "rw" && target.supports_borrow_exit_fields() {
                        exit_fields.push(format!("{offset}: int({name}_after)"));
                        post.push(format!("0 <= {name}_after <= {capacity}"));
                    }
                }
            }
            // A field assertion is only emitted for a complete word in the declared region.
            let whole_word = |offset: u64| {
                align >= word_bytes
                    && offset
                        .checked_add(word_bytes)
                        .is_some_and(|end| end <= size)
            };
            if target.supports_borrow_exit_fields()
                && let Some(source) = source
            {
                for (&(argument, offset), value) in &source.fields {
                    if argument != index
                        || exit_fields
                            .iter()
                            .any(|f| f.starts_with(&format!("{offset}:")))
                    {
                        continue;
                    }
                    if whole_word(offset) {
                        exit_fields.push(format!("{offset}: int({})", value.render(input_name)));
                    }
                }
                for &(argument, offset) in &source.initialized {
                    if argument == index
                        && !exit_fields
                            .iter()
                            .any(|f| f.starts_with(&format!("{offset}:")))
                        && whole_word(offset)
                    {
                        exit_fields.push(format!("{offset}: int(init{index}_{offset})"));
                    }
                }
            }
            if !entry_fields.is_empty() || !exit_fields.is_empty() {
                cap.push_str(&format!(" {{{}}}", entry_fields.join(", ")));
            }
            if !exit_fields.is_empty() {
                cap.push_str(&format!(" -> {{{}}}", exit_fields.join(", ")));
            }
        }
        borrow.push(cap);
        if align != 1 {
            pre.push(format!("{align} | {base}"));
        }
        if let Arg::Slice { .. } = arg {
            pre.push(format!("{base} + {region} < {addr_limit}"));
        }
    }
    if !stack_args.is_empty() {
        // The caller's outgoing argument area: entry `sp` is 8-aligned (AAPCS32 public
        // interface) and the callee only reads it.
        let area = "sp_args";
        param(area.to_owned());
        inputs.push(format!("{}: int({area})", target.reg_name(Reg(13))));
        let fields: Vec<String> = stack_args
            .iter()
            .map(|(offset, name)| format!("{offset}: i32({name})"))
            .collect();
        borrow.push(format!(
            "{area} |-> bytes[{}] ro {{{}}}",
            4 * stack_args.len(),
            fields.join(", ")
        ));
        pre.push(format!("8 | {area}"));
    }
    for (base, input, stride) in dynamic_slices {
        if let Some(&length) = words.get(&input) {
            slices.push(Slice {
                base,
                length,
                stride,
            });
        }
    }
    // Two parameter borrows that do not overlap (`nocompiler.disjoint p q`).
    for (a, b) in source.map(|s| s.disjoint.as_slice()).unwrap_or_default() {
        let extent = |index: usize| {
            source
                .and_then(|s| s.raw.get(&index))
                .map(|(bytes, _, _)| bytes.render(input_name))
                .ok_or_else(|| format!("disjoint: parameter {index} has no borrow"))
        };
        let (la, lb) = (extent(*a)?, extent(*b)?);
        pre.push(format!("(p{a} + ({la}) <= p{b} || p{b} + ({lb}) <= p{a})"));
    }
    // Source entry conditions (`nocompiler.requires`), over the contract's names.
    if let Some((formulas, names)) = source.and_then(|s| s.requires.as_ref()) {
        let map = source_names(layout, names);
        for formula in formulas {
            pre.push(format!("({})", rename_words(formula, &map)?));
        }
    }
    let mut text = format!("#: fn {symbol} [{}]", params.join(", "));
    for (kind, entries) in [
        ("in", inputs),
        ("borrow", borrow),
        ("take", take),
        ("where", pre),
    ] {
        if !entries.is_empty() {
            text.push_str(&format!(" {kind} {}", entries.join(", ")));
        }
    }
    match &layout.output {
        Ret::Box { size, align } => {
            text.push_str(&format!(
                " out {ret0}: {uword}(boxout) give boxout |-> bytes[{size}] rw heap"
            ));
            if let Some(bound) = target.unsigned_word_bound("boxout") {
                post.push(bound);
            }
            post.extend(["boxout != 0".to_string(), format!("{align} | boxout")]);
        }
        Ret::Pair => {
            if let Some(view) = source.and_then(|s| s.view.as_ref()) {
                let offset = view.offset.render(input_name);
                let length = view.length.as_ref().unwrap().render(input_name);
                text.push_str(&format!(
                    " out {ret0}: int(p{} + ({offset})), {ret1}: int({length})",
                    view.argument
                ));
            } else if let Some(view) = source.and_then(|s| s.view_end.as_ref()) {
                text.push_str(&format!(
                    " out {ret0}: {uword}(view_ptr), {ret1}: {uword}(view_len)"
                ));
                if let Some(bound) = target.unsigned_word_bound("view_ptr") {
                    post.push(bound);
                }
                if let Some(bound) = target.unsigned_word_bound("view_len") {
                    post.push(bound);
                }
                post.push(format!(
                    "view_ptr + {}*view_len = p{} + ({})",
                    view.stride,
                    view.argument,
                    view.end.render(input_name)
                ));
            } else {
                text.push_str(&format!(" out {ret0}: int, {ret1}: int"));
            }
        }
        Ret::Int(int) if int.is_pair_for(target) => {
            // AAPCS: a 64-bit result in r0:r1, two words the contract does not describe (the
            // checkers know exit words only modulo 2^32).
            text.push_str(&format!(" out {ret0}:{ret1}: int"));
        }
        Ret::Int(_) if source.is_some_and(|s| s.ensures.is_some()) => {
            // The source exit condition, over the contract's names.
            let (formula, names) = source.unwrap().ensures.as_ref().unwrap();
            let mut map: BTreeMap<String, String> = inband_lengths.clone();
            map.extend(source_names(layout, names));
            map.insert("result".into(), "result".into());
            text.push_str(&format!(" out {ret0}: int(result)"));
            let exit = rename_words(formula, &map)?;
            ensures = Some(exit.clone());
            post.push(exit);
        }
        Ret::Int(_) => {
            if let Some(value) = source.and_then(|s| s.result.as_ref()) {
                text.push_str(&format!(" out {ret0}: int({})", value.render(input_name)));
            } else if let Some(value) =
                llvm_result.filter(|value| supported_expression(layout, value, target))
            {
                text.push_str(&format!(" out {ret0}: int({})", value.render(input_name)));
            } else if let Some(range) = llvm_range {
                text.push_str(&format!(" out {ret0}: {uword}(llvm_result)"));
                post.push(format!("{} <= llvm_result < {}", range.lower, range.upper));
            } else {
                text.push_str(&format!(" out {ret0}: int"));
            }
        }
        Ret::Void if !post.is_empty() => text.push_str(&format!(" out {ret0}: int")),
        Ret::Void => {}
    }
    if !post.is_empty() {
        text.push_str(&format!(" where {}", post.join(", ")));
    }
    Ok(Contract {
        text,
        names,
        state,
        slices,
        ensures,
    })
}

/// The contract name of each source parameter: `x<i>` for an integer, `p<i>` for a pointer.
pub(crate) fn source_names(layout: &Layout, names: &[String]) -> BTreeMap<String, String> {
    layout
        .args
        .iter()
        .enumerate()
        .filter_map(|(index, arg)| {
            let prefix = if matches!(arg, Arg::Int(_)) { "x" } else { "p" };
            Some((names.get(index)?.clone(), format!("{prefix}{index}")))
        })
        .collect()
}

/// Replace the identifiers of a formula by `map`; any other identifier is an error.
pub(crate) fn rename_words(text: &str, map: &BTreeMap<String, String>) -> Result<String, String> {
    let mut out = String::new();
    let mut word = String::new();
    let flush = |word: &mut String, out: &mut String| -> Result<(), String> {
        if word.is_empty() {
            return Ok(());
        }
        if word.chars().next().is_some_and(|c| c.is_ascii_digit()) {
            out.push_str(word);
        } else {
            out.push_str(
                map.get(word.as_str())
                    .ok_or_else(|| format!("unknown name {word}"))?,
            );
        }
        word.clear();
        Ok(())
    };
    for ch in text.chars() {
        if ch.is_alphanumeric() || ch == '_' {
            word.push(ch);
        } else {
            flush(&mut word, &mut out)?;
            out.push(ch);
        }
    }
    flush(&mut word, &mut out)?;
    Ok(out)
}

pub fn owned(layout: &Layout) -> bool {
    layout.owns_heap()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dynamic_extent_covers_fixed_prefix_with_an_unsigned_index() {
        let mut layout = Layout {
            output: Ret::Int(crate::abi::Int::I64),
            args: vec![Arg::Ptr, Arg::Int(crate::abi::Int::U64)],
            is_unsafe: true,
        };
        let last = Expr::input(Input::Value(1))
            .scale(8)
            .unwrap()
            .add(&Expr::constant(8), 1)
            .unwrap();
        assert!(extent_covers(
            &layout,
            &last,
            &Expr::constant(8),
            Target::Riscv64
        ));
        assert!(!extent_covers(
            &layout,
            &Expr::constant(8),
            &last,
            Target::Riscv64
        ));
        layout.args[1] = Arg::Int(crate::abi::Int::I64);
        assert!(!extent_covers(
            &layout,
            &last,
            &Expr::constant(8),
            Target::Riscv64
        ));
    }

    #[test]
    fn field_growth_uses_layout_and_reachable_register_facts() {
        let source = r#"
.type update, @function
update:
    ld a1, 0(a0)
    li a2, 4
    bgeu a1, a2, .Ldone
.Lupdate:
    addi a1, a1, 1
    sd a1, 0(a0)
.Ldone:
    ret
.size update, .-update
"#;
        let layout = Layout {
            output: Ret::Void,
            is_unsafe: false,
            args: vec![Arg::Ref {
                size: 40,
                align: 8,
                permission: Permission::ReadWrite,
                aggregate: Some(crate::abi::Aggregate {
                    type_path: "Vector".into(),
                    fields: vec![
                        crate::abi::Field {
                            path: "count".into(),
                            offset: 0,
                            kind: FieldKind::Word,
                        },
                        crate::abi::Field {
                            path: "elements".into(),
                            offset: 8,
                            kind: FieldKind::Array(4),
                        },
                    ],
                }),
            }],
        };
        let layouts = BTreeMap::from([("update".into(), layout)]);
        let program = nocompiler_typed::rv64::asm::parse(source).unwrap();
        let mfs: Vec<_> = program.funcs.iter().map(MachineFunc::from_rv64).collect();
        assert_eq!(
            discover(&mfs, &layouts, Target::Riscv64)["Vector"]["fields"],
            json!({"count": "elements"})
        );

        let unguarded = source.replace(
            "    ld a1, 0(a0)",
            "    bnez a3, .Lupdate\n    ld a1, 0(a0)",
        );
        let program = nocompiler_typed::rv64::asm::parse(&unguarded).unwrap();
        let mfs: Vec<_> = program.funcs.iter().map(MachineFunc::from_rv64).collect();
        assert_eq!(discover(&mfs, &layouts, Target::Riscv64), json!({}));
    }
}
