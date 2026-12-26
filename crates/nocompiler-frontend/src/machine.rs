//! ISA-generic normalized machine-instruction and CFG view shared by
//! `flow`, `flow/domain`, `loops`, `chc`, and `contracts::discover`.
//!
//! For RV64, every instruction maps 1:1 to its existing semantics so RV64
//! annotation output remains byte-identical. For AArch64 and Thumb-2, flag-setting
//! comparisons (`cmp`, `subs`) are lowered into virtual flag registers (`FLAG_LHS`,
//! `FLAG_RHS`) and conditional branches (`b.cond`, `cbz`/`cbnz`) into normalized
//! two-operand branches so the same abstract domains, loop invariant synthesis,
//! struct invariant discovery, and CHC pruning run uniformly across all ISAs.
use crate::target::Target;
use nocompiler_typed::rv64::isa::Rv64Reg;
use nocompiler_typed::{
    a64::parse as a64,
    rv64::asm,
    rv64::isa::{BrOp, IOp, Instr, LdOp, RA, ROp, Reg, SP, ShOp, StOp, Target as RvTarget, ZERO},
    thumb::parse as thumb,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Virtual register holding the left operand of the most recent flag-setting subtraction/compare
/// on flag-based ISAs (AArch64 and Thumb-2). Never emitted in annotations.
pub const FLAG_LHS: Reg = Reg(32);
/// Virtual register holding the right operand of the most recent flag-setting subtraction/compare
/// on flag-based ISAs (AArch64 and Thumb-2). Never emitted in annotations.
pub const FLAG_RHS: Reg = Reg(33);
/// Virtual constant-zero register used by flag-based ISAs (`cbz`/`cbnz`, `xzr` comparisons)
/// so `ZERO` never collides with architectural `r0`/`x0` or `sp`.
pub const ZERO_CONST: Reg = Reg(34);

struct Cfg {
    successors: Vec<Vec<usize>>,
    predecessors: Vec<Vec<usize>>,
    back_edges: Vec<(usize, usize)>,
}

impl Cfg {
    fn new(n: usize, successors: Vec<Vec<usize>>) -> Self {
        let mut predecessors = vec![Vec::new(); n];
        for (u, edges) in successors.iter().enumerate() {
            for &v in edges {
                if v < n {
                    predecessors[v].push(u);
                }
            }
        }
        let mut back_edges = Vec::new();
        if n > 0 {
            let doms = Self::dominators(n, &successors, &predecessors);
            for (u, edges) in successors.iter().enumerate() {
                for &v in edges {
                    if v < n && doms[u].as_ref().is_some_and(|set| set.contains(&v)) {
                        back_edges.push((u, v));
                    }
                }
            }
        }
        Self {
            successors,
            predecessors,
            back_edges,
        }
    }

    fn dominators(
        n: usize,
        successors: &[Vec<usize>],
        predecessors: &[Vec<usize>],
    ) -> Vec<Option<BTreeSet<usize>>> {
        let mut reachable = vec![false; n];
        let mut stack = vec![0usize];
        reachable[0] = true;
        while let Some(u) = stack.pop() {
            for &v in &successors[u] {
                if v < n && !reachable[v] {
                    reachable[v] = true;
                    stack.push(v);
                }
            }
        }
        let all: BTreeSet<usize> = (0..n).filter(|&i| reachable[i]).collect();
        let mut dom: Vec<Option<BTreeSet<usize>>> = (0..n)
            .map(|i| {
                if !reachable[i] {
                    None
                } else if i == 0 {
                    Some(BTreeSet::from([0]))
                } else {
                    Some(all.clone())
                }
            })
            .collect();
        loop {
            let mut changed = false;
            for node in 1..n {
                if !reachable[node] {
                    continue;
                }
                let mut preds = predecessors[node]
                    .iter()
                    .filter(|&&p| reachable[p])
                    .filter_map(|&p| dom[p].as_ref());
                let Some(first) = preds.next() else {
                    continue;
                };
                let mut next: BTreeSet<usize> = first.clone();
                for other in preds {
                    next.retain(|x| other.contains(x));
                }
                next.insert(node);
                if dom[node].as_ref() != Some(&next) {
                    dom[node] = Some(next);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        dom
    }
}

/// Target ISA parameters consumed by the generic analyses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IsaSpec {
    pub target: Target,
    pub word_bits: u32,
    pub word_bytes: u32,
    pub word_max: u64,
    pub zero_reg: Reg,
    pub sp_reg: Reg,
    pub reg_count: u8,
}

impl IsaSpec {
    pub fn for_target(target: Target) -> Self {
        match target {
            Target::Riscv64 => Self {
                target,
                word_bits: 64,
                word_bytes: 8,
                word_max: u64::MAX,
                zero_reg: ZERO,
                sp_reg: SP,
                reg_count: 32,
            },
            Target::Aarch64 => Self {
                target,
                word_bits: 64,
                word_bytes: 8,
                word_max: u64::MAX,
                zero_reg: ZERO_CONST,
                sp_reg: Reg(31),
                reg_count: 32,
            },
            Target::Thumb => Self {
                target,
                word_bits: 32,
                word_bytes: 4,
                word_max: u32::MAX as u64,
                zero_reg: ZERO_CONST,
                sp_reg: Reg(13),
                reg_count: 16,
            },
        }
    }

    pub fn is_zero(self, reg: Reg) -> bool {
        reg == self.zero_reg
    }

    pub fn is_arch_reg(self, reg: Reg) -> bool {
        reg.0 < self.reg_count
    }

    pub fn is_preserved(self, reg: Reg) -> bool {
        match self.target {
            Target::Riscv64 => reg.is_preserved(),
            Target::Aarch64 => (19..=29).contains(&reg.0) || reg.0 == 31,
            Target::Thumb => (4..=11).contains(&reg.0) || reg.0 == 13,
        }
    }

    pub fn reg_name(self, reg: Reg) -> &'static str {
        self.target.reg_name(reg)
    }

    pub fn arch_regs(self) -> impl Iterator<Item = Reg> {
        (0..self.reg_count).map(Reg)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CondOp {
    Eq,
    Ne,
    Lt,
    Ge,
    Ltu,
    Geu,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BitImmOp {
    Or,
    Xor,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BitRegOp {
    And,
    Or,
    Xor,
    Mul,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CmpRhs {
    Reg(Reg),
    Imm(i64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CmpUpdate {
    /// Flags of `lhs - rhs` (from `cmp` / `subs`).
    Sub { lhs: Reg, rhs: CmpRhs },
    /// Flags overwritten by an unmodeled flag-setting operation (`adds`, `cmn`, `ands`, call, …).
    Clear,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MachineOp {
    Nop,
    AddImm {
        rd: Reg,
        rs1: Reg,
        imm: i64,
    },
    AddReg {
        rd: Reg,
        rs1: Reg,
        rs2: Reg,
        sub: bool,
    },
    /// `rd = rs1 + (rs2 << shl)` (AArch64/Thumb shifted register add).
    AddShl {
        rd: Reg,
        rs1: Reg,
        rs2: Reg,
        shl: u8,
        sub: bool,
    },
    ShlImm {
        rd: Reg,
        rs1: Reg,
        sh: u8,
    },
    ShrImm {
        rd: Reg,
        rs1: Reg,
        sh: u8,
        signed: bool,
    },
    AndImm {
        rd: Reg,
        rs1: Reg,
        imm: i64,
    },
    BitwiseImm {
        op: BitImmOp,
        rd: Reg,
        rs1: Reg,
        imm: i64,
    },
    BitwiseReg {
        op: BitRegOp,
        rd: Reg,
        rs1: Reg,
        rs2: Reg,
    },
    SetLess {
        rd: Reg,
        rs1: Reg,
        rhs: CmpRhs,
        signed: bool,
    },
    Const {
        rd: Reg,
        imm: i64,
    },
    Load {
        rd: Reg,
        base: Reg,
        offset: i64,
        width: u32,
        unsigned: bool,
        writeback: Option<i64>,
    },
    Store {
        rs: Reg,
        base: Reg,
        offset: i64,
        width: u32,
        writeback: Option<i64>,
    },
    Branch {
        op: CondOp,
        rs1: Reg,
        rs2: Reg,
        target: usize,
    },
    Call {
        callee: Option<String>,
        tail: bool,
    },
    IndirectJump {
        rd: Option<Reg>,
        rs1: Reg,
        offset: i64,
    },
    Return,
    /// Instruction that writes unknown values to `clobbers` (and optionally updates `base` by `writeback`).
    Clobber {
        clobbers: Vec<Reg>,
        writeback: Option<(Reg, i64)>,
    },
}

impl MachineOp {
    pub fn rd(&self) -> Option<Reg> {
        match self {
            Self::AddImm { rd, .. }
            | Self::AddReg { rd, .. }
            | Self::AddShl { rd, .. }
            | Self::ShlImm { rd, .. }
            | Self::ShrImm { rd, .. }
            | Self::AndImm { rd, .. }
            | Self::BitwiseImm { rd, .. }
            | Self::BitwiseReg { rd, .. }
            | Self::SetLess { rd, .. }
            | Self::Const { rd, .. }
            | Self::Load { rd, .. } => Some(*rd),
            Self::IndirectJump { rd, .. } => *rd,
            Self::Clobber { clobbers, .. } if clobbers.len() == 1 => Some(clobbers[0]),
            _ => None,
        }
    }

    pub fn written_regs(&self) -> Vec<Reg> {
        match self {
            Self::Load {
                rd,
                base,
                writeback: Some(_),
                ..
            } if rd != base => vec![*rd, *base],
            Self::Store {
                base,
                writeback: Some(_),
                ..
            } => vec![*base],
            Self::Clobber {
                clobbers,
                writeback,
            } => {
                let mut regs = clobbers.clone();
                if let Some((base, _)) = writeback
                    && !regs.contains(base)
                {
                    regs.push(*base);
                }
                regs
            }
            _ => self.rd().into_iter().collect(),
        }
    }

    pub fn is_call(&self) -> bool {
        matches!(self, Self::Call { .. })
    }

    pub fn low_bit_mask(&self) -> bool {
        matches!(*self, Self::AndImm { imm, .. } if imm > 0 && (imm as u64 + 1).is_power_of_two())
    }

    pub fn access(&self) -> Option<(Reg, i64, u32, bool)> {
        match *self {
            Self::Load {
                base,
                offset,
                width,
                ..
            } => Some((base, offset, width, false)),
            Self::Store {
                base,
                offset,
                width,
                ..
            } => Some((base, offset, width, true)),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct MachinePoint {
    pub line: usize,
    pub op: MachineOp,
    pub cmp: Option<CmpUpdate>,
}

#[derive(Clone, Debug)]
pub struct MachineFunc {
    pub name: String,
    pub isa: IsaSpec,
    pub points: Vec<MachinePoint>,
    pub labeled: BTreeSet<usize>,
    pub successors: Vec<Vec<usize>>,
    pub predecessors: Vec<Vec<usize>>,
    pub reverse_postorder: Vec<usize>,
    pub back_edges: Vec<(usize, usize)>,
}

impl MachineFunc {
    pub fn from_rv64(func: &asm::Func) -> Self {
        let cfg = nocompiler_typed::rv64::cfg::control_flow(func);
        let points = func
            .instrs
            .iter()
            .map(|p| MachinePoint {
                line: p.line,
                op: lower_rv64(&p.instr),
                cmp: None,
            })
            .collect();
        Self {
            name: func.name.clone(),
            isa: IsaSpec::for_target(Target::Riscv64),
            points,
            labeled: func.labels.values().copied().collect(),
            successors: cfg.successors,
            predecessors: cfg.predecessors,
            reverse_postorder: cfg.reverse_postorder,
            back_edges: cfg.back_edges,
        }
    }

    pub fn from_a64(func: &a64::Func) -> Self {
        let n = func.instrs.len();
        let succ: Vec<Vec<usize>> = (0..n).map(|i| a64_successors(func, i)).collect();
        let cfg = Cfg::new(n, succ);
        let rpo = compute_rpo(n, &cfg.successors);
        let points = func
            .instrs
            .iter()
            .map(|p| {
                let (op, cmp) = lower_a64(&p.ins, n);
                MachinePoint {
                    line: p.line,
                    op,
                    cmp,
                }
            })
            .collect();
        Self {
            name: func.name.clone(),
            isa: IsaSpec::for_target(Target::Aarch64),
            points,
            labeled: func.labels.values().copied().collect(),
            successors: cfg.successors,
            predecessors: cfg.predecessors,
            reverse_postorder: rpo,
            back_edges: cfg.back_edges,
        }
    }

    pub fn from_thumb(func: &thumb::Func) -> Self {
        // `b f` inside `f` (an assembly `while (1)`) branches to the entry, as in the checker.
        let mut owned = func.clone();
        owned.labels.entry(owned.name.clone()).or_insert(0);
        let func = &owned;
        let n = func.instrs.len();
        let succ: Vec<Vec<usize>> = (0..n).map(|i| thumb_successors(func, i)).collect();
        // join points: instructions a branch reaches (not by falling through)
        let targets: BTreeSet<usize> = succ
            .iter()
            .enumerate()
            .flat_map(|(i, next)| next.iter().copied().filter(move |&s| s != i + 1))
            .collect();
        let cfg = Cfg::new(n, succ);
        let rpo = compute_rpo(n, &cfg.successors);
        let points = func
            .instrs
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let (op, cmp) = match &p.instr {
                    // `movw rd, #lo; ...; movt rd, #hi`: the constant `hi * 65536 + lo`, when the
                    // `movw` is the last write of `rd` on the straight-line run before.
                    thumb::Instr::Movt { rd, imm } if movw_before(func, &targets, i, *rd) => (
                        MachineOp::AddImm {
                            rd: Reg(*rd),
                            rs1: Reg(*rd),
                            imm: i64::from(*imm) << 16,
                        },
                        None,
                    ),
                    _ => lower_thumb(&p.instr, &func.labels, n),
                };
                MachinePoint {
                    line: p.line,
                    op,
                    cmp,
                }
            })
            .collect();
        Self {
            name: func.name.clone(),
            isa: IsaSpec::for_target(Target::Thumb),
            points,
            labeled: func.labels.values().copied().collect(),
            successors: cfg.successors,
            predecessors: cfg.predecessors,
            reverse_postorder: rpo,
            back_edges: cfg.back_edges,
        }
    }

    pub fn natural_loops(&self) -> BTreeMap<usize, (BTreeSet<usize>, BTreeSet<usize>)> {
        let mut bodies: BTreeMap<_, _> =
            nocompiler_typed::checker::cfg::loop_bodies(&self.predecessors, &self.back_edges)
                .into_iter()
                .map(|(head, body)| (head, (BTreeSet::new(), body)))
                .collect();
        for &(latch, head) in &self.back_edges {
            if let Some((latches, _)) = bodies.get_mut(&head) {
                latches.insert(latch);
            }
        }
        bodies
    }

    pub fn order(
        &self,
        loops: &BTreeMap<usize, (BTreeSet<usize>, BTreeSet<usize>)>,
    ) -> Option<crate::flow::Schedule> {
        let mut preds: Vec<BTreeSet<usize>> = self
            .predecessors
            .iter()
            .map(|p| p.iter().copied().collect())
            .collect();
        let reachable: BTreeSet<usize> = self.reverse_postorder.iter().copied().collect();
        let mut successors = vec![vec![]; preds.len()];
        for &node in &reachable {
            // Unreachable code (e.g. repeated inline-asm `b .` after the first) is no input.
            preds[node].retain(|p| reachable.contains(p));
            if let Some((latches, _)) = loops.get(&node) {
                preds[node].retain(|p| !latches.contains(p));
            }
            for &p in &preds[node] {
                successors[p].push(node);
            }
        }
        let mut pending: VecDeque<_> = reachable
            .iter()
            .copied()
            .filter(|&n| preds[n].is_empty())
            .collect();
        let mut degrees: Vec<_> = preds.iter().map(BTreeSet::len).collect();
        let mut order = vec![];
        while let Some(node) = pending.pop_front() {
            order.push(node);
            for &next in &successors[node] {
                degrees[next] -= 1;
                if degrees[next] == 0 {
                    pending.push_back(next);
                }
            }
        }
        (order.len() == reachable.len()).then_some(crate::flow::Schedule { preds, order })
    }
}

fn compute_rpo(n: usize, successors: &[Vec<usize>]) -> Vec<usize> {
    if n == 0 {
        return vec![];
    }
    let mut visited = vec![false; n];
    let mut postorder = Vec::new();
    let mut stack = vec![(0usize, 0usize)];
    visited[0] = true;
    while let Some((node, idx)) = stack.last_mut() {
        let u = *node;
        if *idx < successors[u].len() {
            let v = successors[u][*idx];
            *idx += 1;
            if v < n && !visited[v] {
                visited[v] = true;
                stack.push((v, 0));
            }
        } else {
            postorder.push(u);
            stack.pop();
        }
    }
    postorder.reverse();
    postorder
}

/// 1:1 lowering of RV64 `Instr` so RV64 analysis output is byte-identical.
pub fn lower_rv64(instr: &Instr) -> MachineOp {
    match *instr {
        Instr::IOp { op, rd, rs1, imm } => match op {
            IOp::Addi => MachineOp::AddImm { rd, rs1, imm },
            IOp::Andi => MachineOp::AndImm { rd, rs1, imm },
            IOp::Ori => MachineOp::BitwiseImm {
                op: BitImmOp::Or,
                rd,
                rs1,
                imm,
            },
            IOp::Xori => MachineOp::BitwiseImm {
                op: BitImmOp::Xor,
                rd,
                rs1,
                imm,
            },
            IOp::Slti => MachineOp::SetLess {
                rd,
                rs1,
                rhs: CmpRhs::Imm(imm),
                signed: true,
            },
            IOp::Sltiu => MachineOp::SetLess {
                rd,
                rs1,
                rhs: CmpRhs::Imm(imm),
                signed: false,
            },
        },
        Instr::ROp { op, rd, rs1, rs2 } => match op {
            ROp::Add => MachineOp::AddReg {
                rd,
                rs1,
                rs2,
                sub: false,
            },
            ROp::Sub => MachineOp::AddReg {
                rd,
                rs1,
                rs2,
                sub: true,
            },
            ROp::And => MachineOp::BitwiseReg {
                op: BitRegOp::And,
                rd,
                rs1,
                rs2,
            },
            ROp::Or => MachineOp::BitwiseReg {
                op: BitRegOp::Or,
                rd,
                rs1,
                rs2,
            },
            ROp::Xor => MachineOp::BitwiseReg {
                op: BitRegOp::Xor,
                rd,
                rs1,
                rs2,
            },
            ROp::Mul => MachineOp::BitwiseReg {
                op: BitRegOp::Mul,
                rd,
                rs1,
                rs2,
            },
            ROp::Slt => MachineOp::SetLess {
                rd,
                rs1,
                rhs: CmpRhs::Reg(rs2),
                signed: true,
            },
            ROp::Sltu => MachineOp::SetLess {
                rd,
                rs1,
                rhs: CmpRhs::Reg(rs2),
                signed: false,
            },
            _ => MachineOp::Clobber {
                clobbers: vec![rd],
                writeback: None,
            },
        },
        Instr::Shift { op, rd, rs1, sh } => match op {
            ShOp::Slli => MachineOp::ShlImm {
                rd,
                rs1,
                sh: sh as u8,
            },
            ShOp::Srli => MachineOp::ShrImm {
                rd,
                rs1,
                sh: sh as u8,
                signed: false,
            },
            ShOp::Srai => MachineOp::ShrImm {
                rd,
                rs1,
                sh: sh as u8,
                signed: true,
            },
            _ => MachineOp::Clobber {
                clobbers: vec![rd],
                writeback: None,
            },
        },
        Instr::Lui { rd, imm } => MachineOp::Const {
            rd,
            imm: ((imm << 12) as i32) as i64,
        },
        Instr::Load { op, rd, rs1, off } => MachineOp::Load {
            rd,
            base: rs1,
            offset: off,
            width: op.width(),
            unsigned: matches!(op, LdOp::Lbu | LdOp::Lhu | LdOp::Lwu),
            writeback: None,
        },
        Instr::Store { op, rs1, rs2, off } => MachineOp::Store {
            rs: rs2,
            base: rs1,
            offset: off,
            width: match op {
                StOp::Sb => 1,
                StOp::Sh => 2,
                StOp::Sw => 4,
                StOp::Sd => 8,
            },
            writeback: None,
        },
        Instr::Branch {
            op,
            rs1,
            rs2,
            target: RvTarget::Local(target),
        } => MachineOp::Branch {
            op: match op {
                BrOp::Beq => CondOp::Eq,
                BrOp::Bne => CondOp::Ne,
                BrOp::Blt => CondOp::Lt,
                BrOp::Bge => CondOp::Ge,
                BrOp::Bltu => CondOp::Ltu,
                BrOp::Bgeu => CondOp::Geu,
            },
            rs1,
            rs2,
            target,
        },
        Instr::CallPair {
            rd,
            target: RvTarget::Symbol(ref name),
            ..
        }
        | Instr::Jal {
            rd,
            target: RvTarget::Symbol(ref name),
        } => MachineOp::Call {
            callee: Some(name.clone()),
            tail: rd == ZERO,
        },
        Instr::Jal { rd, .. } if rd != ZERO => MachineOp::Call {
            callee: None,
            tail: false,
        },
        Instr::Jalr { rd: RA, .. } | Instr::Ecall => MachineOp::Call {
            callee: None,
            tail: false,
        },
        Instr::Jalr {
            rd: ZERO,
            rs1: RA,
            off: 0,
        } => MachineOp::Return,
        Instr::Jalr { rd, rs1, off } => MachineOp::IndirectJump {
            rd: (rd != ZERO).then_some(rd),
            rs1,
            offset: off,
        },
        _ => match instr.rd() {
            Some(rd) => MachineOp::Clobber {
                clobbers: vec![rd],
                writeback: None,
            },
            None => MachineOp::Nop,
        },
    }
}

fn a64_successors(func: &a64::Func, index: usize) -> Vec<usize> {
    let n = func.instrs.len();
    let next = (index + 1 < n).then_some(index + 1);
    let local = |label: &a64::Label| match *label {
        a64::Label::Local(target) if target < n => Some(target),
        _ => None,
    };
    match &func.instrs[index].ins {
        a64::Ins::Ret { .. } | a64::Ins::TailCall { .. } => vec![],
        a64::Ins::B { target } => local(target).into_iter().collect(),
        a64::Ins::BCond { target, .. }
        | a64::Ins::Cbz { target, .. }
        | a64::Ins::Tbz { target, .. } => {
            let mut out = Vec::new();
            if let Some(t) = local(target) {
                out.push(t);
            }
            if let Some(f) = next
                && !out.contains(&f)
            {
                out.push(f);
            }
            out
        }
        _ => next.into_iter().collect(),
    }
}

fn a64_reg(reg: a64::XReg) -> Reg {
    match reg {
        a64::XReg::Zr => ZERO_CONST,
        a64::XReg::Sp => Reg(31),
        a64::XReg::X(n) => Reg(n),
    }
}

fn a64_cond(cond: a64::Cond) -> Option<(CondOp, bool)> {
    Some(match cond {
        a64::Cond::Eq => (CondOp::Eq, false),
        a64::Cond::Ne => (CondOp::Ne, false),
        a64::Cond::Cc => (CondOp::Ltu, false),
        a64::Cond::Cs => (CondOp::Geu, false),
        a64::Cond::Hi => (CondOp::Ltu, true),
        a64::Cond::Ls => (CondOp::Geu, true),
        a64::Cond::Lt => (CondOp::Lt, false),
        a64::Cond::Ge => (CondOp::Ge, false),
        a64::Cond::Gt => (CondOp::Lt, true),
        a64::Cond::Le => (CondOp::Ge, true),
        _ => return None,
    })
}

fn lower_a64(ins: &a64::Ins, n: usize) -> (MachineOp, Option<CmpUpdate>) {
    use a64::{Addr, Ins, Label, ValOp, XReg};
    match ins {
        Ins::Nop | Ins::B { .. } => (MachineOp::Nop, None),
        Ins::Ret { .. } => (MachineOp::Return, None),
        Ins::Mov { rd, rm, w32 } => {
            if *rd == XReg::Zr {
                return (MachineOp::Nop, None);
            }
            let d = a64_reg(*rd);
            if *rm == XReg::Zr {
                (MachineOp::Const { rd: d, imm: 0 }, None)
            } else if *w32 {
                (
                    MachineOp::AndImm {
                        rd: d,
                        rs1: a64_reg(*rm),
                        imm: i64::from(u32::MAX),
                    },
                    None,
                )
            } else {
                (
                    MachineOp::AddImm {
                        rd: d,
                        rs1: a64_reg(*rm),
                        imm: 0,
                    },
                    None,
                )
            }
        }
        Ins::AddSubImm {
            op,
            rd,
            rn,
            imm,
            sh,
            w32,
        } => {
            let amount = i64::from(*imm) << if *sh { 12 } else { 0 };
            let signed_imm = if op.is_sub() { -amount } else { amount };
            let src = a64_reg(*rn);
            let cmp = if op.sets_flags() {
                if op.is_sub() && !w32 {
                    Some(CmpUpdate::Sub {
                        lhs: src,
                        rhs: CmpRhs::Imm(amount),
                    })
                } else {
                    Some(CmpUpdate::Clear)
                }
            } else {
                None
            };
            let op = if *rd == XReg::Zr {
                MachineOp::Nop
            } else if *w32 {
                MachineOp::Clobber {
                    clobbers: vec![a64_reg(*rd)],
                    writeback: None,
                }
            } else {
                MachineOp::AddImm {
                    rd: a64_reg(*rd),
                    rs1: src,
                    imm: signed_imm,
                }
            };
            (op, cmp)
        }
        Ins::AddSubReg {
            op,
            rd,
            rn,
            rm,
            lsl,
            w32,
        } => {
            let lhs = a64_reg(*rn);
            let rhs = a64_reg(*rm);
            let cmp = if op.sets_flags() {
                if op.is_sub() && *lsl == 0 && !w32 {
                    Some(CmpUpdate::Sub {
                        lhs,
                        rhs: CmpRhs::Reg(rhs),
                    })
                } else {
                    Some(CmpUpdate::Clear)
                }
            } else {
                None
            };
            let mop = if *rd == XReg::Zr {
                MachineOp::Nop
            } else if *w32 {
                MachineOp::Clobber {
                    clobbers: vec![a64_reg(*rd)],
                    writeback: None,
                }
            } else if *lsl == 0 {
                MachineOp::AddReg {
                    rd: a64_reg(*rd),
                    rs1: lhs,
                    rs2: rhs,
                    sub: op.is_sub(),
                }
            } else {
                MachineOp::AddShl {
                    rd: a64_reg(*rd),
                    rs1: lhs,
                    rs2: rhs,
                    shl: *lsl as u8,
                    sub: op.is_sub(),
                }
            };
            (mop, cmp)
        }
        Ins::Val { rd, op } => {
            if *rd == XReg::Zr {
                return (MachineOp::Nop, None);
            }
            let d = a64_reg(*rd);
            let mop = match *op {
                ValOp::Const(v) => MachineOp::Const {
                    rd: d,
                    imm: v as i64,
                },
                ValOp::AndImm { rn, mask, w32 } => {
                    let eff_mask = if w32 {
                        mask & u64::from(u32::MAX)
                    } else {
                        mask
                    };
                    if eff_mask <= i64::MAX as u64 {
                        MachineOp::AndImm {
                            rd: d,
                            rs1: a64_reg(rn),
                            imm: eff_mask as i64,
                        }
                    } else {
                        MachineOp::Clobber {
                            clobbers: vec![d],
                            writeback: None,
                        }
                    }
                }
                ValOp::Bitfield {
                    rn,
                    signed,
                    w32,
                    immr,
                    imms,
                } => {
                    let bits = if w32 { 32 } else { 64 };
                    let src = a64_reg(rn);
                    if !signed && !w32 && imms + 1 == immr {
                        // `lsl xd, xn, #s` where s = 64 - immr.
                        let s = (bits - immr) as u8;
                        MachineOp::ShlImm {
                            rd: d,
                            rs1: src,
                            sh: s,
                        }
                    } else if !w32 && imms == bits - 1 && immr < bits {
                        MachineOp::ShrImm {
                            rd: d,
                            rs1: src,
                            sh: immr as u8,
                            signed,
                        }
                    } else if !signed && immr == 0 && imms < 63 {
                        let mask = (1u64 << (imms + 1)) - 1;
                        MachineOp::AndImm {
                            rd: d,
                            rs1: src,
                            imm: mask as i64,
                        }
                    } else {
                        MachineOp::Clobber {
                            clobbers: vec![d],
                            writeback: None,
                        }
                    }
                }
                ValOp::Madd {
                    rn,
                    rm,
                    ra: XReg::Zr,
                    sub: false,
                    w32: false,
                } => MachineOp::BitwiseReg {
                    op: BitRegOp::Mul,
                    rd: d,
                    rs1: a64_reg(rn),
                    rs2: a64_reg(rm),
                },
                _ => MachineOp::Clobber {
                    clobbers: vec![d],
                    writeback: None,
                },
            };
            (mop, None)
        }
        Ins::Ldr {
            rt,
            addr,
            bytes,
            signed,
        } => {
            let rd = a64_reg(*rt);
            match *addr {
                Addr::Offset(base, off) => (
                    MachineOp::Load {
                        rd,
                        base: a64_reg(base),
                        offset: off,
                        width: u32::from(*bytes),
                        unsigned: !*signed && *bytes < 8,
                        writeback: None,
                    },
                    None,
                ),
                Addr::Pre(base, off) => (
                    MachineOp::Load {
                        rd,
                        base: a64_reg(base),
                        offset: off,
                        width: u32::from(*bytes),
                        unsigned: !*signed && *bytes < 8,
                        writeback: Some(off),
                    },
                    None,
                ),
                Addr::Post(base, off) => (
                    MachineOp::Load {
                        rd,
                        base: a64_reg(base),
                        offset: 0,
                        width: u32::from(*bytes),
                        unsigned: !*signed && *bytes < 8,
                        writeback: Some(off),
                    },
                    None,
                ),
                _ => (
                    MachineOp::Clobber {
                        clobbers: if *rt == XReg::Zr { vec![] } else { vec![rd] },
                        writeback: None,
                    },
                    None,
                ),
            }
        }
        Ins::Str { rt, addr, bytes } => {
            let rs = a64_reg(*rt);
            match *addr {
                Addr::Offset(base, off) => (
                    MachineOp::Store {
                        rs,
                        base: a64_reg(base),
                        offset: off,
                        width: u32::from(*bytes),
                        writeback: None,
                    },
                    None,
                ),
                Addr::Pre(base, off) => (
                    MachineOp::Store {
                        rs,
                        base: a64_reg(base),
                        offset: off,
                        width: u32::from(*bytes),
                        writeback: Some(off),
                    },
                    None,
                ),
                Addr::Post(base, off) => (
                    MachineOp::Store {
                        rs,
                        base: a64_reg(base),
                        offset: 0,
                        width: u32::from(*bytes),
                        writeback: Some(off),
                    },
                    None,
                ),
                _ => (MachineOp::Nop, None),
            }
        }
        Ins::Pair {
            load,
            rt1,
            rt2,
            addr,
            ..
        } => {
            let wb = match *addr {
                Addr::Pre(b, off) | Addr::Post(b, off) => Some((a64_reg(b), off)),
                _ => None,
            };
            let mut clobbers = Vec::new();
            if *load {
                if *rt1 != XReg::Zr {
                    clobbers.push(a64_reg(*rt1));
                }
                if *rt2 != XReg::Zr {
                    clobbers.push(a64_reg(*rt2));
                }
            }
            (
                MachineOp::Clobber {
                    clobbers,
                    writeback: wb,
                },
                None,
            )
        }
        Ins::Cbz {
            nz,
            rt,
            target: Label::Local(t),
            w32,
        } if *t < n && !w32 => (
            MachineOp::Branch {
                op: if *nz { CondOp::Ne } else { CondOp::Eq },
                rs1: a64_reg(*rt),
                rs2: ZERO_CONST,
                target: *t,
            },
            None,
        ),
        Ins::BCond {
            cond,
            target: Label::Local(t),
        } if *t < n => {
            if let Some((op, swap)) = a64_cond(*cond) {
                let (rs1, rs2) = if swap {
                    (FLAG_RHS, FLAG_LHS)
                } else {
                    (FLAG_LHS, FLAG_RHS)
                };
                (
                    MachineOp::Branch {
                        op,
                        rs1,
                        rs2,
                        target: *t,
                    },
                    None,
                )
            } else {
                (MachineOp::Nop, None)
            }
        }
        Ins::Bl { callee } => (
            MachineOp::Call {
                callee: Some(callee.clone()),
                tail: false,
            },
            Some(CmpUpdate::Clear),
        ),
        Ins::TailCall { callee } => (
            MachineOp::Call {
                callee: Some(callee.clone()),
                tail: true,
            },
            Some(CmpUpdate::Clear),
        ),
        Ins::Blr { .. } | Ins::Svc { .. } => (
            MachineOp::Call {
                callee: None,
                tail: false,
            },
            Some(CmpUpdate::Clear),
        ),
        Ins::Dp { rd, flags } => (
            MachineOp::Clobber {
                clobbers: if *rd == XReg::Zr {
                    vec![]
                } else {
                    vec![a64_reg(*rd)]
                },
                writeback: None,
            },
            flags.then_some(CmpUpdate::Clear),
        ),
        Ins::CondCmp => (MachineOp::Nop, Some(CmpUpdate::Clear)),
        Ins::Simd { gpr, flags, .. } => (
            MachineOp::Clobber {
                clobbers: gpr
                    .filter(|r| *r != XReg::Zr)
                    .map(a64_reg)
                    .into_iter()
                    .collect(),
                writeback: None,
            },
            flags.then_some(CmpUpdate::Clear),
        ),
        Ins::SimdMem { addr, .. } => {
            let wb = match *addr {
                Addr::Pre(b, off) | Addr::Post(b, off) => Some((a64_reg(b), off)),
                _ => None,
            };
            (
                MachineOp::Clobber {
                    clobbers: vec![],
                    writeback: wb,
                },
                None,
            )
        }
        Ins::Adr { rd, .. } | Ins::AddLo12 { rd, .. } | Ins::Sel { rd, .. } => (
            MachineOp::Clobber {
                clobbers: if *rd == XReg::Zr {
                    vec![]
                } else {
                    vec![a64_reg(*rd)]
                },
                writeback: None,
            },
            None,
        ),
        Ins::Cbz { .. } | Ins::BCond { .. } | Ins::Tbz { .. } | Ins::Other { .. } => {
            (MachineOp::Nop, None)
        }
    }
}

fn thumb_successors(func: &thumb::Func, index: usize) -> Vec<usize> {
    let n = func.instrs.len();
    let next = (index + 1 < n).then_some(index + 1);
    let label = |name: &str| func.labels.get(name).copied().filter(|&t| t < n);
    match &func.instrs[index].instr {
        thumb::Instr::Bx { cond: None, .. }
        | thumb::Instr::Pop { pop_pc: true, .. }
        | thumb::Instr::Udf => vec![],
        thumb::Instr::B { target } => label(target).into_iter().collect(),
        thumb::Instr::BCond { target, .. } | thumb::Instr::Cbz { target, .. } => {
            let mut out = Vec::new();
            if let Some(t) = label(target) {
                out.push(t);
            }
            if let Some(f) = next
                && !out.contains(&f)
            {
                out.push(f);
            }
            out
        }
        _ => next.into_iter().collect(),
    }
}

fn thumb_cond(cond: thumb::Cond) -> Option<(CondOp, bool)> {
    Some(match cond {
        thumb::Cond::Eq => (CondOp::Eq, false),
        thumb::Cond::Ne => (CondOp::Ne, false),
        thumb::Cond::Cc => (CondOp::Ltu, false),
        thumb::Cond::Cs => (CondOp::Geu, false),
        thumb::Cond::Hi => (CondOp::Ltu, true),
        thumb::Cond::Ls => (CondOp::Geu, true),
        thumb::Cond::Lt => (CondOp::Lt, false),
        thumb::Cond::Ge => (CondOp::Ge, false),
        thumb::Cond::Gt => (CondOp::Lt, true),
        thumb::Cond::Le => (CondOp::Ge, true),
        _ => return None,
    })
}

fn lower_thumb(
    instr: &thumb::Instr,
    labels: &BTreeMap<String, usize>,
    n: usize,
) -> (MachineOp, Option<CmpUpdate>) {
    use thumb::{AddrMode, Instr as T, ShiftKind};
    match instr {
        T::Udf => (
            MachineOp::Clobber {
                clobbers: (0..=14).map(Reg).collect(),
                writeback: None,
            },
            Some(CmpUpdate::Clear),
        ),
        T::Nop | T::Barrier | T::It { .. } => (MachineOp::Nop, None),
        T::MulLong { lo, hi, .. } => (
            MachineOp::Clobber {
                clobbers: vec![Reg(*lo), Reg(*hi)],
                writeback: None,
            },
            None,
        ),
        // A predicated instruction may or may not write its registers; the tracked comparison
        // is dropped when the instruction may set the flags.
        T::Predicated { instr, .. } => {
            let clobbers = crate::thumb_arch::written_regs(instr)
                .into_iter()
                .map(Reg)
                .collect();
            let flags = lower_thumb(instr, labels, n).1.map(|_| CmpUpdate::Clear);
            (
                MachineOp::Clobber {
                    clobbers,
                    writeback: None,
                },
                flags,
            )
        }
        T::Ldm {
            rn,
            regs,
            writeback,
        } => {
            let clobbers: Vec<Reg> = regs.iter().copied().map(Reg).collect();
            let wb = writeback.then(|| (Reg(*rn), 4 * regs.len() as i64));
            (
                MachineOp::Clobber {
                    clobbers,
                    writeback: wb,
                },
                None,
            )
        }
        T::Ldrex { rt, .. } => (
            MachineOp::Clobber {
                clobbers: vec![Reg(*rt)],
                writeback: None,
            },
            None,
        ),
        T::Strex { rd, .. } => (
            MachineOp::Clobber {
                clobbers: vec![Reg(*rd)],
                writeback: None,
            },
            None,
        ),
        T::Clrex | T::Msr { .. } | T::Cps => (MachineOp::Nop, None),
        T::Mrs { rd } => (
            MachineOp::Clobber {
                clobbers: vec![Reg(*rd)],
                writeback: None,
            },
            None,
        ),
        T::Stm {
            rn,
            regs,
            writeback,
        } => (
            MachineOp::Clobber {
                clobbers: vec![],
                writeback: writeback.then(|| (Reg(*rn), 4 * regs.len() as i64)),
            },
            None,
        ),
        T::MovImm { rd, imm, set_flags } => (
            MachineOp::Const {
                rd: Reg(*rd),
                imm: *imm,
            },
            set_flags.then_some(CmpUpdate::Clear),
        ),
        T::Movw { rd, imm } => (
            MachineOp::Const {
                rd: Reg(*rd),
                imm: i64::from(*imm),
            },
            None,
        ),
        T::Movt { rd, .. } => (
            MachineOp::Clobber {
                clobbers: vec![Reg(*rd)],
                writeback: None,
            },
            None,
        ),
        T::MovReg { rd, rm, set_flags } => (
            MachineOp::AddImm {
                rd: Reg(*rd),
                rs1: Reg(*rm),
                imm: 0,
            },
            set_flags.then_some(CmpUpdate::Clear),
        ),
        T::AddImm {
            rd,
            rn,
            imm,
            set_flags,
        } => (
            MachineOp::AddImm {
                rd: Reg(*rd),
                rs1: Reg(*rn),
                imm: *imm,
            },
            set_flags.then_some(CmpUpdate::Clear),
        ),
        T::SubImm {
            rd,
            rn,
            imm,
            set_flags,
        } => (
            MachineOp::AddImm {
                rd: Reg(*rd),
                rs1: Reg(*rn),
                imm: -*imm,
            },
            set_flags.then_some(CmpUpdate::Sub {
                lhs: Reg(*rn),
                rhs: CmpRhs::Imm(*imm),
            }),
        ),
        T::AddReg {
            rd,
            rn,
            rm,
            shift,
            set_flags,
        } => {
            let mop = match shift {
                None => MachineOp::AddReg {
                    rd: Reg(*rd),
                    rs1: Reg(*rn),
                    rs2: Reg(*rm),
                    sub: false,
                },
                Some((ShiftKind::Lsl, sh)) => MachineOp::AddShl {
                    rd: Reg(*rd),
                    rs1: Reg(*rn),
                    rs2: Reg(*rm),
                    shl: *sh,
                    sub: false,
                },
                _ => MachineOp::Clobber {
                    clobbers: vec![Reg(*rd)],
                    writeback: None,
                },
            };
            (mop, set_flags.then_some(CmpUpdate::Clear))
        }
        T::SubReg {
            rd,
            rn,
            rm,
            shift,
            set_flags,
        } => {
            let mop = match shift {
                None => MachineOp::AddReg {
                    rd: Reg(*rd),
                    rs1: Reg(*rn),
                    rs2: Reg(*rm),
                    sub: true,
                },
                Some((ShiftKind::Lsl, sh)) => MachineOp::AddShl {
                    rd: Reg(*rd),
                    rs1: Reg(*rn),
                    rs2: Reg(*rm),
                    shl: *sh,
                    sub: true,
                },
                _ => MachineOp::Clobber {
                    clobbers: vec![Reg(*rd)],
                    writeback: None,
                },
            };
            let cmp = if *set_flags {
                if shift.is_none() {
                    Some(CmpUpdate::Sub {
                        lhs: Reg(*rn),
                        rhs: CmpRhs::Reg(Reg(*rm)),
                    })
                } else {
                    Some(CmpUpdate::Clear)
                }
            } else {
                None
            };
            (mop, cmp)
        }
        T::RsbImm { rd, set_flags, .. } => (
            MachineOp::Clobber {
                clobbers: vec![Reg(*rd)],
                writeback: None,
            },
            set_flags.then_some(CmpUpdate::Clear),
        ),
        T::CmpImm { rn, imm } => (
            MachineOp::Nop,
            Some(CmpUpdate::Sub {
                lhs: Reg(*rn),
                rhs: CmpRhs::Imm(*imm),
            }),
        ),
        T::CmpReg { rn, rm } => (
            MachineOp::Nop,
            Some(CmpUpdate::Sub {
                lhs: Reg(*rn),
                rhs: CmpRhs::Reg(Reg(*rm)),
            }),
        ),
        T::CmnImm { .. } | T::CmnReg { .. } | T::CmpShifted { .. } | T::TestFlags => {
            (MachineOp::Nop, Some(CmpUpdate::Clear))
        }
        T::Saturate { rd } => (
            MachineOp::Clobber {
                clobbers: vec![Reg(*rd)],
                writeback: None,
            },
            None,
        ),
        T::PureOp {
            rd,
            set_flags,
            shift_imm,
            zero_mask,
            ..
        } => {
            let mop = if let Some((ShiftKind::Lsl, rn, sh)) = *shift_imm {
                MachineOp::ShlImm {
                    rd: Reg(*rd),
                    rs1: Reg(rn),
                    sh,
                }
            } else if let Some((rn, bits)) = *zero_mask
                && bits < 32
            {
                MachineOp::AndImm {
                    rd: Reg(*rd),
                    rs1: Reg(rn),
                    imm: (1i64 << bits) - 1,
                }
            } else {
                MachineOp::Clobber {
                    clobbers: vec![Reg(*rd)],
                    writeback: None,
                }
            };
            (mop, set_flags.then_some(CmpUpdate::Clear))
        }
        T::Load {
            rt,
            width,
            signed,
            mode,
            ..
        } => match *mode {
            AddrMode::Offset { rn, imm } => (
                MachineOp::Load {
                    rd: Reg(*rt),
                    base: Reg(rn),
                    offset: imm,
                    width: u32::from(*width),
                    unsigned: !*signed && *width < 4,
                    writeback: None,
                },
                None,
            ),
            AddrMode::PreIndex { rn, imm } => (
                MachineOp::Load {
                    rd: Reg(*rt),
                    base: Reg(rn),
                    offset: imm,
                    width: u32::from(*width),
                    unsigned: !*signed && *width < 4,
                    writeback: Some(imm),
                },
                None,
            ),
            AddrMode::PostIndex { rn, imm } => (
                MachineOp::Load {
                    rd: Reg(*rt),
                    base: Reg(rn),
                    offset: 0,
                    width: u32::from(*width),
                    unsigned: !*signed && *width < 4,
                    writeback: Some(imm),
                },
                None,
            ),
            AddrMode::RegOffset { .. } => (
                MachineOp::Clobber {
                    clobbers: vec![Reg(*rt)],
                    writeback: None,
                },
                None,
            ),
        },
        T::Store {
            rt, width, mode, ..
        } => match *mode {
            AddrMode::Offset { rn, imm } => (
                MachineOp::Store {
                    rs: Reg(*rt),
                    base: Reg(rn),
                    offset: imm,
                    width: u32::from(*width),
                    writeback: None,
                },
                None,
            ),
            AddrMode::PreIndex { rn, imm } => (
                MachineOp::Store {
                    rs: Reg(*rt),
                    base: Reg(rn),
                    offset: imm,
                    width: u32::from(*width),
                    writeback: Some(imm),
                },
                None,
            ),
            AddrMode::PostIndex { rn, imm } => (
                MachineOp::Store {
                    rs: Reg(*rt),
                    base: Reg(rn),
                    offset: 0,
                    width: u32::from(*width),
                    writeback: Some(imm),
                },
                None,
            ),
            AddrMode::RegOffset { .. } => (MachineOp::Nop, None),
        },
        T::Ldrd { rt, rt2, mode } => {
            let wb = match *mode {
                AddrMode::PreIndex { rn, imm } | AddrMode::PostIndex { rn, imm } => {
                    Some((Reg(rn), imm))
                }
                _ => None,
            };
            (
                MachineOp::Clobber {
                    clobbers: vec![Reg(*rt), Reg(*rt2)],
                    writeback: wb,
                },
                None,
            )
        }
        T::Strd { mode, .. } => {
            let wb = match *mode {
                AddrMode::PreIndex { rn, imm } | AddrMode::PostIndex { rn, imm } => {
                    Some((Reg(rn), imm))
                }
                _ => None,
            };
            (
                MachineOp::Clobber {
                    clobbers: vec![],
                    writeback: wb,
                },
                None,
            )
        }
        T::Push { regs } => (
            MachineOp::Clobber {
                clobbers: vec![],
                writeback: Some((Reg(13), -4 * regs.len() as i64)),
            },
            None,
        ),
        T::Pop { regs, pop_pc } => {
            if *pop_pc {
                (MachineOp::Return, None)
            } else {
                let mut clobbers: Vec<Reg> = regs.iter().copied().map(Reg).collect();
                let count = regs.len();
                clobbers.retain(|r| r.0 != 13);
                (
                    MachineOp::Clobber {
                        clobbers,
                        writeback: Some((Reg(13), 4 * count as i64)),
                    },
                    None,
                )
            }
        }
        T::B { target } => {
            if !labels.contains_key(target) {
                (
                    MachineOp::Call {
                        callee: Some(target.clone()),
                        tail: true,
                    },
                    Some(CmpUpdate::Clear),
                )
            } else {
                (MachineOp::Nop, None)
            }
        }
        T::BCond { cond, target } => {
            if let Some(&t) = labels.get(target).filter(|&&t| t < n)
                && let Some((op, swap)) = thumb_cond(*cond)
            {
                let (rs1, rs2) = if swap {
                    (FLAG_RHS, FLAG_LHS)
                } else {
                    (FLAG_LHS, FLAG_RHS)
                };
                (
                    MachineOp::Branch {
                        op,
                        rs1,
                        rs2,
                        target: t,
                    },
                    None,
                )
            } else {
                (MachineOp::Nop, None)
            }
        }
        T::Cbz { nz, rn, target } => {
            if let Some(&t) = labels.get(target).filter(|&&t| t < n) {
                (
                    MachineOp::Branch {
                        op: if *nz { CondOp::Ne } else { CondOp::Eq },
                        rs1: Reg(*rn),
                        rs2: ZERO_CONST,
                        target: t,
                    },
                    None,
                )
            } else {
                (MachineOp::Nop, None)
            }
        }
        T::Bl { target } => (
            MachineOp::Call {
                callee: Some(target.clone()),
                tail: false,
            },
            Some(CmpUpdate::Clear),
        ),
        T::Blx { .. } => (
            MachineOp::Call {
                callee: None,
                tail: false,
            },
            Some(CmpUpdate::Clear),
        ),
        T::Bx { cond: None, rm } if *rm == 14 => (MachineOp::Return, None),
        T::Bx { cond: None, .. } => (
            MachineOp::Call {
                callee: None,
                tail: true,
            },
            Some(CmpUpdate::Clear),
        ),
        T::Bx { .. } => (MachineOp::Nop, None),
    }
}

/// Whether the last write of `rd` before instruction `at` is a `movw`, on the straight-line run
/// that ends at `at` (no branch target in between, so every path to `at` passes it).
fn movw_before(func: &thumb::Func, targets: &BTreeSet<usize>, at: usize, rd: u8) -> bool {
    let mut j = at;
    while j > 0 && !targets.contains(&j) {
        j -= 1;
        let instr = &func.instrs[j].instr;
        if let thumb::Instr::Movw { rd: written, .. } = instr {
            if *written == rd {
                return true;
            }
            continue;
        }
        if crate::thumb_arch::written_regs(instr).contains(&rd)
            || matches!(
                instr,
                thumb::Instr::B { .. } | thumb::Instr::Bx { .. } | thumb::Instr::Predicated { .. }
            )
        {
            return false;
        }
    }
    false
}
