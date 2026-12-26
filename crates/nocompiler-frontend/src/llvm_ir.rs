//! Structured LLVM IR capture using the C ABI of the pinned rustc toolchain.
use crate::Result;
#[cfg(not(target_env = "musl"))]
use libloading::Library;

/// A static (musl) build has no dynamic loader, so the toolchain's LLVM cannot be loaded:
/// `compile` needs a nocompiler built from source for the host.
#[cfg(target_env = "musl")]
struct Library;

#[cfg(target_env = "musl")]
impl Library {
    unsafe fn new(path: &Path) -> std::result::Result<Self, String> {
        Err(format!(
            "cannot load {}: this nocompiler is a static build without a dynamic loader; \
             build nocompiler from source (cargo build --release -p nocompiler-cli) to use `compile`",
            path.display()
        ))
    }

    unsafe fn get<T>(&self, _symbol: &[u8]) -> std::result::Result<Box<T>, String> {
        unreachable!("no library is ever loaded in a static build")
    }
}
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::{c_char, c_int, c_uint, c_void},
    path::Path,
    ptr,
};

type Ref = *mut c_void;
type Id = usize;

macro_rules! llvm_api {
    ($($field:ident : $name:ident($($arg:ty),*) -> $ret:ty),* $(,)?) => {
        struct Api {
            $($field: unsafe extern "C" fn($($arg),*) -> $ret,)*
            _library: Library,
        }

        impl Api {
            fn load(path: &Path) -> Result<Self> {
                // The caller supplies the shared library of the same pinned
                // toolchain that emitted the IR. Keep it loaded for all calls.
                unsafe {
                    let library = Library::new(path)?;
                    Ok(Self {
                        $($field: *library.get(concat!(stringify!($name), "\0").as_bytes())?,)*
                        _library: library,
                    })
                }
            }
        }
    };
}

llvm_api! {
    context: LLVMContextCreate() -> Ref,
    dispose_context: LLVMContextDispose(Ref) -> (),
    buffer: LLVMCreateMemoryBufferWithMemoryRangeCopy(*const c_char, usize, *const c_char) -> Ref,
    parse: LLVMParseIRInContext(Ref, Ref, *mut Ref, *mut *mut c_char) -> c_int,
    dispose_module: LLVMDisposeModule(Ref) -> (),
    name: LLVMGetValueName2(Ref, *mut usize) -> *const c_char,
    first_function: LLVMGetFirstFunction(Ref) -> Ref,
    next_function: LLVMGetNextFunction(Ref) -> Ref,
    call_conv: LLVMGetFunctionCallConv(Ref) -> c_uint,
    function_type: LLVMGlobalGetValueType(Ref) -> Ref,
    return_type: LLVMGetReturnType(Ref) -> Ref,
    is_var_arg: LLVMIsFunctionVarArg(Ref) -> c_int,
    count_params: LLVMCountParams(Ref) -> c_uint,
    param: LLVMGetParam(Ref, c_uint) -> Ref,
    value_type: LLVMTypeOf(Ref) -> Ref,
    type_kind: LLVMGetTypeKind(Ref) -> c_uint,
    address_space: LLVMGetPointerAddressSpace(Ref) -> c_uint,
    attribute_kind: LLVMGetEnumAttributeKindForName(*const c_char, usize) -> c_uint,
    attribute: LLVMGetEnumAttributeAtIndex(Ref, c_uint, c_uint) -> Ref,
    attribute_value: LLVMGetEnumAttributeValue(Ref) -> u64,
    int_width: LLVMGetIntTypeWidth(Ref) -> c_uint,
    first_block: LLVMGetFirstBasicBlock(Ref) -> Ref,
    next_block: LLVMGetNextBasicBlock(Ref) -> Ref,
    terminator: LLVMGetBasicBlockTerminator(Ref) -> Ref,
    first_instr: LLVMGetFirstInstruction(Ref) -> Ref,
    next_instr: LLVMGetNextInstruction(Ref) -> Ref,
    opcode: LLVMGetInstructionOpcode(Ref) -> c_uint,
    count_successors: LLVMGetNumSuccessors(Ref) -> c_uint,
    successor: LLVMGetSuccessor(Ref, c_uint) -> Ref,
    count_operands: LLVMGetNumOperands(Ref) -> c_int,
    operand: LLVMGetOperand(Ref, c_uint) -> Ref,
    count_incoming: LLVMCountIncoming(Ref) -> c_uint,
    incoming: LLVMGetIncomingValue(Ref, c_uint) -> Ref,
    alignment: LLVMGetAlignment(Ref) -> c_uint,
    allocated: LLVMGetAllocatedType(Ref) -> Ref,
    is_const_int: LLVMIsAConstantInt(Ref) -> Ref,
    signed_const: LLVMConstIntGetSExtValue(Ref) -> i64,
    block_name: LLVMGetBasicBlockName(Ref) -> *const c_char,
    is_branch: LLVMIsABranchInst(Ref) -> Ref,
    is_conditional: LLVMIsConditional(Ref) -> c_int,
    condition: LLVMGetCondition(Ref) -> Ref,
    incoming_block: LLVMGetIncomingBlock(Ref, c_uint) -> Ref,
    icmp_predicate: LLVMGetICmpPredicate(Ref) -> c_uint,
    data_layout: LLVMGetModuleDataLayout(Ref) -> Ref,
    abi_size: LLVMABISizeOfType(Ref, Ref) -> u64,
    type_attribute_value: LLVMGetTypeAttributeValue(Ref) -> Ref,
    array_length: LLVMGetArrayLength(Ref) -> c_uint,
    gep_source: LLVMGetGEPSourceElementType(Ref) -> Ref,
    element_type: LLVMGetElementType(Ref) -> Ref,
    struct_element: LLVMStructGetTypeAtIndex(Ref, c_uint) -> Ref,
    element_offset: LLVMOffsetOfElement(Ref, Ref, c_uint) -> u64,
    named_global: LLVMGetNamedGlobal(Ref, *const c_char) -> Ref,
    initializer: LLVMGetInitializer(Ref) -> Ref,
    aggregate_element: LLVMGetAggregateElement(Ref, c_uint) -> Ref,
    is_function: LLVMIsAFunction(Ref) -> Ref,
    is_global: LLVMIsAGlobalVariable(Ref) -> Ref,
    is_string: LLVMIsConstantString(Ref) -> c_int,
    as_string: LLVMGetAsString(Ref, *mut usize) -> *const c_char,
}

struct Module<'a> {
    api: &'a Api,
    context: Ref,
    module: Ref,
}

impl Drop for Module<'_> {
    fn drop(&mut self) {
        // The module belongs to the context, which must outlive it.
        unsafe {
            if !self.module.is_null() {
                (self.api.dispose_module)(self.module);
            }
            (self.api.dispose_context)(self.context);
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Type {
    Word,
    NarrowInteger,
    Void,
    Pointer,
    /// An array of 1 to 4 machine words: a small struct clang passes by value in
    /// consecutive registers (AAPCS32 coerces such a struct to `[N x i32]`).
    Words(u8),
    Other,
}

pub struct Parameter {
    pub id: Id,
    /// The source name, kept by `-fno-discard-value-names`.
    pub name: String,
    pub ty: Type,
    /// A narrow integer with the `zeroext` or `signext` extension the ABI applies.
    pub extended: Option<crate::abi::Int>,
    /// LLVM proved that the function does not write through this pointer.
    pub read_only: bool,
    pub region: Option<PointerRegion>,
}

#[derive(Clone, Copy, serde::Serialize)]
pub struct PointerRegion {
    pub bytes: u64,
    pub alignment: u64,
    pub read_only: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operand {
    Constant(i128),
    Value(Id),
}

/// Integer comparison predicates, in `LLVMIntPredicate` order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Predicate {
    Eq,
    Ne,
    Ugt,
    Uge,
    Ult,
    Ule,
    Sgt,
    Sge,
    Slt,
    Sle,
}

impl Predicate {
    fn from_c(value: c_uint) -> Option<Self> {
        use Predicate::*;
        [Eq, Ne, Ugt, Uge, Ult, Ule, Sgt, Sge, Slt, Sle]
            .get(usize::try_from(value.checked_sub(32)?).ok()?)
            .copied()
    }
    /// The predicate that holds exactly when this one fails.
    pub fn negate(self) -> Self {
        use Predicate::*;
        match self {
            Eq => Ne,
            Ne => Eq,
            Ugt => Ule,
            Uge => Ult,
            Ult => Uge,
            Ule => Ugt,
            Sgt => Sle,
            Sge => Slt,
            Slt => Sge,
            Sle => Sgt,
        }
    }
    /// The predicate with its operands exchanged.
    pub fn swap(self) -> Self {
        use Predicate::*;
        match self {
            Eq => Eq,
            Ne => Ne,
            Ugt => Ult,
            Uge => Ule,
            Ult => Ugt,
            Ule => Uge,
            Sgt => Slt,
            Sge => Sle,
            Slt => Sgt,
            Sle => Sge,
        }
    }
}

pub enum Instruction {
    Return(Operand),
    Alloca(Id),
    Load(Id, Id),
    Store(Operand, Id),
    /// A word-sized integer or pointer phi with its incoming blocks.
    Phi(Id, Type, Vec<(Operand, Id)>),
    Add(Id, Operand, Operand),
    Sub(Id, Operand, Operand),
    Mul(Id, Operand, Operand),
    Shift(Id, Operand, Operand),
    LogicalShiftRight(Id, Operand, Operand),
    And(Id, Operand, Operand),
    UnsignedRemainder(Id, Operand, Operand),
    /// Zero extension of an integer of the given width to a word.
    ZeroExtend(Id, u32),
    /// The two values a `select` chooses between.
    Select(Id, Operand, Operand),
    /// Two `i1` conditions that both hold: `and i1 a, b` or `select i1 a, b, false`.
    Conjunction(Id, Operand, Operand),
    /// `base + constant + sum(index * scale)` in bytes.
    Address {
        id: Id,
        base: Operand,
        constant: i128,
        indices: Vec<(Operand, i128)>,
    },
    Compare(Id, Predicate, Operand, Operand),
    Clobber,
}

pub struct Branch {
    pub condition: Id,
    pub if_true: Id,
    pub if_false: Id,
}

pub struct Block {
    pub id: Id,
    pub name: String,
    pub successors: Vec<Id>,
    pub branch: Option<Branch>,
    pub instructions: Vec<Instruction>,
}

pub struct MemoryAccess {
    pub pointer: Id,
    pub bytes: u32,
    pub alignment: u32,
    pub write: bool,
}

pub struct Function {
    pub parameters: Vec<Parameter>,
    pub result: Type,
    pub direct_register_abi: bool,
    /// The first parameter is the hidden `sret` pointer to the caller's result object
    /// (Thumb only): its region is the result's size, writable.
    pub hidden_result: bool,
    pub blocks: Vec<Block>,
    pub memory_accesses: Vec<MemoryAccess>,
    pub value_names: BTreeMap<Id, String>,
}

impl Api {
    // Every reference passed to these helpers is owned by the live module
    // being traversed in capture and has the kind checked by its caller.
    unsafe fn read_type(&self, ty: Ref, word_bits: u32) -> Type {
        unsafe {
            match (self.type_kind)(ty) {
                8 if (self.int_width)(ty) == word_bits => Type::Word,
                0 => Type::Void,
                8 if (self.int_width)(ty) < word_bits => Type::NarrowInteger,
                12 if (self.address_space)(ty) == 0 => Type::Pointer,
                11 if {
                    let element = (self.element_type)(ty);
                    (self.type_kind)(element) == 8 && (self.int_width)(element) == word_bits
                } =>
                {
                    match u8::try_from((self.array_length)(ty)) {
                        Ok(n @ 1..=4) => Type::Words(n),
                        _ => Type::Other,
                    }
                }
                _ => Type::Other,
            }
        }
    }

    unsafe fn value_name(&self, value: Ref) -> String {
        unsafe {
            let mut length = 0;
            let name = (self.name)(value, &mut length);
            if length == 0 || name.is_null() {
                return String::new();
            }
            String::from_utf8_lossy(std::slice::from_raw_parts(name.cast(), length)).into_owned()
        }
    }

    unsafe fn read_operand(&self, value: Ref) -> Operand {
        unsafe {
            if !(self.is_const_int)(value).is_null()
                && (self.int_width)((self.value_type)(value)) <= 64
            {
                Operand::Constant(i128::from((self.signed_const)(value)))
            } else {
                Operand::Value(value as Id)
            }
        }
    }

    unsafe fn memory_access(&self, instr: Ref) -> Option<MemoryAccess> {
        unsafe {
            let (pointer, value, write) = match (self.opcode)(instr) {
                27 => ((self.operand)(instr, 0), instr, false),
                28 => ((self.operand)(instr, 1), (self.operand)(instr, 0), true),
                _ => return None,
            };
            let ty = (self.value_type)(value);
            if (self.type_kind)(ty) != 8 {
                return None;
            }
            let width = (self.int_width)(ty);
            if !matches!(width, 8 | 16 | 32 | 64) {
                return None;
            }
            Some(MemoryAccess {
                pointer: pointer as Id,
                bytes: width / 8,
                alignment: (self.alignment)(instr),
                write,
            })
        }
    }

    /// Byte offsets of a `getelementptr` with the module's data layout.
    unsafe fn address(&self, layout: Ref, instr: Ref) -> Option<Instruction> {
        unsafe {
            let count = u32::try_from((self.count_operands)(instr)).ok()?;
            let mut ty = (self.gep_source)(instr);
            let mut constant = 0i128;
            let mut indices = Vec::new();
            for position in 1..count {
                let index = self.read_operand((self.operand)(instr, position));
                // The first index steps over whole source elements.
                let scale = if position == 1 {
                    (self.abi_size)(layout, ty)
                } else {
                    match (self.type_kind)(ty) {
                        10 => {
                            let Operand::Constant(field) = index else {
                                return None;
                            };
                            let field = c_uint::try_from(field).ok()?;
                            constant += i128::from((self.element_offset)(layout, ty, field));
                            ty = (self.struct_element)(ty, field);
                            continue;
                        }
                        11 => {
                            ty = (self.element_type)(ty);
                            (self.abi_size)(layout, ty)
                        }
                        _ => return None,
                    }
                };
                let scale = i128::from(scale);
                match index {
                    Operand::Constant(value) => constant += value.checked_mul(scale)?,
                    Operand::Value(_) => indices.push((index, scale)),
                }
            }
            Some(Instruction::Address {
                id: instr as Id,
                base: self.read_operand((self.operand)(instr, 0)),
                constant,
                indices,
            })
        }
    }

    unsafe fn read_instruction(
        &self,
        layout: Ref,
        instr: Ref,
        word_bits: u32,
    ) -> Option<Instruction> {
        use Instruction::*;
        // Opcode numbers are LLVMOpcode's stable public C ABI values.
        unsafe {
            let id = instr as Id;
            let count = (self.count_operands)(instr);
            let raw = |i| (self.operand)(instr, i);
            let operand = |i| self.read_operand(raw(i));
            let result = || self.read_type((self.value_type)(instr), word_bits);
            let word = || result() == Type::Word;
            let bit = || {
                let ty = (self.value_type)(instr);
                (self.type_kind)(ty) == 8 && (self.int_width)(ty) == 1
            };
            match (self.opcode)(instr) {
                23 if count == 2 && bit() => Some(Conjunction(id, operand(0), operand(1))),
                46 if count == 3 && bit() && matches!(operand(2), Operand::Constant(0)) => {
                    Some(Conjunction(id, operand(0), operand(1)))
                }
                1 if count == 1 => Some(Return(operand(0))),
                26 if count == 1
                    && self.read_type((self.allocated)(instr), word_bits) == Type::Word
                    && matches!(operand(0), Operand::Constant(1)) =>
                {
                    Some(Alloca(id))
                }
                27 if count == 1 && word() => Some(Load(id, raw(0) as Id)),
                28 if count == 2
                    && self.read_type((self.value_type)(raw(0)), word_bits) == Type::Word =>
                {
                    Some(Store(operand(0), raw(1) as Id))
                }
                44 if matches!(result(), Type::Word | Type::Pointer) => Some(Phi(
                    id,
                    result(),
                    (0..(self.count_incoming)(instr))
                        .map(|i| {
                            (
                                self.read_operand((self.incoming)(instr, i)),
                                (self.incoming_block)(instr, i) as Id,
                            )
                        })
                        .collect(),
                )),
                8 if count == 2 && word() => Some(Add(id, operand(0), operand(1))),
                10 if count == 2 && word() => Some(Sub(id, operand(0), operand(1))),
                12 if count == 2 && word() => Some(Mul(id, operand(0), operand(1))),
                20 if count == 2 && word() => Some(Shift(id, operand(0), operand(1))),
                17 if count == 2 && word() => Some(UnsignedRemainder(id, operand(0), operand(1))),
                21 if count == 2 && word() => Some(LogicalShiftRight(id, operand(0), operand(1))),
                23 if count == 2 && word() => Some(And(id, operand(0), operand(1))),
                29 if result() == Type::Pointer => self.address(layout, instr),
                31 if count == 1 && word() => {
                    let from = (self.value_type)(raw(0));
                    ((self.type_kind)(from) == 8).then(|| ZeroExtend(id, (self.int_width)(from)))
                }
                42 if count == 2 => Some(Compare(
                    id,
                    Predicate::from_c((self.icmp_predicate)(instr))?,
                    operand(0),
                    operand(1),
                )),
                46 if count == 3 && word() => Some(Select(id, operand(1), operand(2))),
                5 | 28 | 45 | 56 | 57 | 67 => Some(Clobber),
                _ => None,
            }
        }
    }
}

fn load(sysroot: &Path) -> Result<Api> {
    let library = std::fs::read_dir(sysroot.join("lib"))?
        .filter_map(|item| item.ok())
        .map(|item| item.path())
        .find(|path| {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.starts_with("libLLVM.so.") && name.contains("-rust-"))
        })
        .ok_or("pinned rustc LLVM shared library was not found")?;
    Api::load(&library)
}

impl<'a> Module<'a> {
    // LLVMParseIRInContext takes ownership of the memory buffer, which holds a
    // copy of the IR. The context owns the module until Module drops.
    fn parse(api: &'a Api, ir: &str) -> Result<Self> {
        unsafe {
            let mut module = Module {
                api,
                context: (api.context)(),
                module: ptr::null_mut(),
            };
            let buffer = (api.buffer)(ir.as_ptr().cast(), ir.len(), c"input.ll".as_ptr());
            if (api.parse)(module.context, buffer, &mut module.module, ptr::null_mut()) != 0
                || module.module.is_null()
            {
                return Err("pinned LLVM rejected the input IR".into());
            }
            Ok(module)
        }
    }
}

/// Functions, defined or declared, with the `noreturn` attribute: a call never
/// returns to its caller. Compilers derive it from source types, such as Rust's `!`
/// or C's `_Noreturn`.
pub fn noreturn_functions(sysroot: &Path, ir: &str) -> Result<BTreeSet<String>> {
    // LLVMAttributeFunctionIndex
    const FUNCTION: c_uint = c_uint::MAX;
    let api = load(sysroot)?;
    let module = Module::parse(&api, ir)?;
    let noreturn = unsafe { (api.attribute_kind)(c"noreturn".as_ptr(), "noreturn".len()) };
    if noreturn == 0 {
        return Err("pinned LLVM has no noreturn attribute".into());
    }
    let mut result = BTreeSet::new();
    unsafe {
        let mut function = (api.first_function)(module.module);
        while !function.is_null() {
            if !(api.attribute)(function, FUNCTION, noreturn).is_null() {
                result.insert(api.value_name(function));
            }
            function = (api.next_function)(function);
        }
    }
    Ok(result)
}

/// The `annotate` strings attached to functions (`llvm.global.annotations`), by function.
pub fn function_annotations(sysroot: &Path, ir: &str) -> Result<BTreeMap<String, Vec<String>>> {
    let api = load(sysroot)?;
    let module = Module::parse(&api, ir)?;
    let mut result = BTreeMap::<String, Vec<String>>::new();
    unsafe {
        let table = (api.named_global)(module.module, c"llvm.global.annotations".as_ptr());
        if table.is_null() {
            return Ok(result);
        }
        let entries = (api.initializer)(table);
        if entries.is_null() {
            return Ok(result);
        }
        let count = u32::try_from((api.count_operands)(entries)).unwrap_or(0);
        for index in 0..count {
            // { ptr function, ptr string, ptr file, i32 line, ptr arguments }
            let entry = (api.aggregate_element)(entries, index);
            if entry.is_null() {
                continue;
            }
            let function = (api.aggregate_element)(entry, 0);
            let text = (api.aggregate_element)(entry, 1);
            if function.is_null()
                || (api.is_function)(function).is_null()
                || text.is_null()
                || (api.is_global)(text).is_null()
            {
                continue;
            }
            let data = (api.initializer)(text);
            if data.is_null() || (api.is_string)(data) == 0 {
                continue;
            }
            let mut length = 0;
            let bytes = (api.as_string)(data, &mut length);
            if bytes.is_null() {
                continue;
            }
            let text = String::from_utf8_lossy(std::slice::from_raw_parts(bytes.cast(), length));
            result
                .entry(api.value_name(function))
                .or_default()
                .push(text.trim_end_matches('\0').to_owned());
        }
    }
    Ok(result)
}

pub fn capture(
    sysroot: &Path,
    ir: &str,
    target: crate::target::Target,
) -> Result<BTreeMap<String, Function>> {
    let word_bits = u32::from(target.word_bits());
    let max_params = u32::from(target.max_arg_regs());
    let api = load(sysroot)?;
    let abi_attributes = [
        "byval",
        "byref",
        "sret",
        "inalloca",
        "preallocated",
        "inreg",
        "nest",
        "swiftself",
        "swiftasync",
        "swifterror",
    ]
    .map(|name| unsafe { (api.attribute_kind)(name.as_ptr().cast(), name.len()) });
    let [dereferenceable, align, readonly, readnone, zeroext, signext] = [
        "dereferenceable",
        "align",
        "readonly",
        "readnone",
        "zeroext",
        "signext",
    ]
    .map(|name| unsafe { (api.attribute_kind)(name.as_ptr().cast(), name.len()) });
    let sret = abi_attributes[2];
    let module = Module::parse(&api, ir)?;
    // We own all handles until Module drops.
    unsafe {
        let layout = (api.data_layout)(module.module);
        let mut functions = BTreeMap::new();
        let mut function = (api.first_function)(module.module);
        while !function.is_null() {
            let current = function;
            function = (api.next_function)(current);
            let mut block = (api.first_block)(current);
            let ty = (api.function_type)(current);
            let count = (api.count_params)(current);
            // Thumb passes word arguments after r3 on the stack (the entry contract names
            // them); the other targets take only register arguments.
            if block.is_null()
                || (count > max_params && target != crate::target::Target::Thumb)
                // C (0), or on Thumb also fastcc (8), which LLVM gives internal functions: on
                // AAPCS32 it assigns integer and pointer arguments as C does, and the checker
                // checks the code against that contract either way.
                || !matches!(
                    ((api.call_conv)(current), target),
                    (0, _) | (8, crate::target::Target::Thumb)
                )
                || (api.is_var_arg)(ty) != 0
            {
                continue;
            }
            // AAPCS32 passes the address of a returned struct in r0; other ABIs differ
            // (AArch64 uses x8), so only Thumb reads it as an ordinary first argument.
            let hidden_result = target == crate::target::Target::Thumb
                && count > 0
                && sret != 0
                && !(api.attribute)(current, 1, sret).is_null();
            let parameters = (0..count)
                .map(|i| {
                    let parameter = (api.param)(current, i);
                    let ty = api.read_type((api.value_type)(parameter), word_bits);
                    let attr = |kind| {
                        if kind == 0 {
                            ptr::null_mut()
                        } else {
                            (api.attribute)(current, i + 1, kind)
                        }
                    };
                    let value = |kind| {
                        let attribute = attr(kind);
                        (!attribute.is_null()).then(|| (api.attribute_value)(attribute))
                    };
                    let region = if hidden_result && i == 0 && ty == Type::Pointer {
                        let result = (api.type_attribute_value)(attr(sret));
                        Some(PointerRegion {
                            bytes: (api.abi_size)(layout, result),
                            alignment: value(align).unwrap_or(1),
                            read_only: false,
                        })
                        .filter(|region| region.bytes > 0)
                    } else if ty == Type::Pointer && attr(readnone).is_null() {
                        value(dereferenceable)
                            .filter(|&bytes| bytes > 0)
                            .map(|bytes| PointerRegion {
                                bytes,
                                alignment: value(align).unwrap_or(1),
                                read_only: !attr(readonly).is_null(),
                            })
                    } else {
                        None
                    };
                    let extended = (ty == Type::NarrowInteger)
                        .then(|| {
                            let width = (api.int_width)((api.value_type)(parameter));
                            let signed = match (attr(zeroext).is_null(), attr(signext).is_null()) {
                                (false, true) => false,
                                (true, false) => true,
                                _ => return None,
                            };
                            let bits = u8::try_from(width).ok()?;
                            matches!(bits, 1 | 8 | 16 | 32)
                                .then_some(crate::abi::Int { bits, signed })
                        })
                        .flatten();
                    Parameter {
                        read_only: ty == Type::Pointer
                            && (!attr(readonly).is_null() || !attr(readnone).is_null()),
                        id: parameter as Id,
                        name: api.value_name(parameter),
                        ty,
                        extended,
                        region,
                    }
                })
                .collect();
            let result = api.read_type((api.return_type)(ty), word_bits);
            let mut blocks = Vec::new();
            let mut memory_accesses = Vec::new();
            let mut value_names = BTreeMap::new();
            while !block.is_null() {
                let terminal = (api.terminator)(block);
                if terminal.is_null() {
                    blocks.clear();
                    break;
                }
                let successors: Vec<_> = (0..(api.count_successors)(terminal))
                    .map(|i| (api.successor)(terminal, i) as Id)
                    .collect();
                // A conditional `br` has the condition and its true and false targets.
                // Its opcode number differs across LLVM versions, so test the class.
                let branch = (!(api.is_branch)(terminal).is_null()
                    && (api.is_conditional)(terminal) != 0
                    && successors.len() == 2)
                    .then(|| Branch {
                        condition: (api.condition)(terminal) as Id,
                        if_true: successors[0],
                        if_false: successors[1],
                    });
                let name = {
                    let name = (api.block_name)(block);
                    if name.is_null() {
                        String::new()
                    } else {
                        std::ffi::CStr::from_ptr(name)
                            .to_string_lossy()
                            .into_owned()
                    }
                };
                let mut instructions = Vec::new();
                let mut instr = (api.first_instr)(block);
                let mut instruction_index = 0;
                while !instr.is_null() {
                    memory_accesses.extend(api.memory_access(instr));
                    if let Some(value) = api.read_instruction(layout, instr, word_bits) {
                        let mut name = api.value_name(instr);
                        if name.is_empty() {
                            name = format!("block{}:instruction{instruction_index}", blocks.len());
                        }
                        value_names.insert(instr as Id, name);
                        instructions.push(value);
                    }
                    instruction_index += 1;
                    instr = (api.next_instr)(instr);
                }
                blocks.push(Block {
                    id: block as Id,
                    name,
                    successors,
                    branch,
                    instructions,
                });
                block = (api.next_block)(block);
            }
            functions.insert(
                api.value_name(current),
                Function {
                    parameters,
                    result,
                    direct_register_abi: (0..=count).all(|index| {
                        abi_attributes.iter().all(|&kind| {
                            kind == 0
                                || (hidden_result && index == 1 && kind == sret)
                                || (api.attribute)(current, index, kind).is_null()
                        })
                    }),
                    hidden_result,
                    blocks,
                    memory_accesses,
                    value_names,
                },
            );
        }
        Ok(functions)
    }
}
