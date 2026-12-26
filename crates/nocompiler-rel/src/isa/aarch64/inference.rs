//! Bounded concrete samples for AArch64 certificate proposals.
//! The relational checker, not the trace interpreter, decides every obligation.

use std::collections::BTreeMap;

use nocompiler_arch::{Flow, Insn};
use nocompiler_core::{Addr, AddrRange, Arch, MemoryMap, Perms, Segment};
use nocompiler_ir::{
    interp::{Machine, Step, step},
    lift::aarch64::{gpr_offset, lift, sp_offset, vec_offset},
    op::{IrOp, Op},
};

use crate::{
    certificate::REGS_A64,
    certificate::inference::{
        Registers, Rng, Run, buffer_facts_for, buffers_of, loop_candidates, loop_points_at,
    },
    certificate::typed::Sig,
    equivalence::Side,
    isa::rv64::emu::Mark,
};

const ABI: Registers = Registers {
    names: &REGS_A64,
    first: 0,
    end: 32,
    arg_start: 0,
    prefer_equal: true,
    affine: true,
};
const SP: usize = 31;
const LINK: usize = 30;
const MAX_INSNS: u64 = 256;
const FUEL: u64 = 1024;
const STACK: u64 = 4096;
const BUFFER: u64 = 2048;
/// The row pointers at the start of a buffer that holds them.
const POINTERS: u64 = 8;
/// Sample draws at most, and the usable pairs after which drawing stops (after 128 draws).
const ATTEMPTS: usize = 2048;
const USABLE: usize = 64;

fn offset(r: usize) -> u64 {
    if r == SP {
        sp_offset()
    } else {
        gpr_offset(r as u8)
    }
}

/// Decode only reachable words. Addresses stay absolute across holes and callees.
pub(super) struct Cfg {
    entry: u64,
    pub(super) insns: BTreeMap<u64, Insn>,
}

impl Cfg {
    pub(super) fn new(side: &Side) -> Result<Self, String> {
        let mut segments = Vec::new();
        for (entry, size) in
            std::iter::once((side.entry, side.size)).chain(side.callees.iter().map(|c| (c.0, c.1)))
        {
            if size == 0 || size % 4 != 0 {
                return Err("expected a nonempty, aligned function".into());
            }
            let start = entry
                .checked_sub(side.base)
                .filter(|n| n % 4 == 0)
                .ok_or("entry is outside the aligned code image")?
                / 4;
            let end = entry.checked_add(size).ok_or("function address overflow")?;
            let words = side
                .words
                .get(start as usize..(start + size / 4) as usize)
                .ok_or("function is outside the code image")?;
            segments.push((entry..end, words));
        }
        Self::reachable(side.entry, &segments)
    }

    #[cfg(test)]
    fn from_words(entry: u64, words: &[u32]) -> Result<Self, String> {
        Self::reachable(entry, &[(entry..entry + 4 * words.len() as u64, words)])
    }

    fn reachable(entry: u64, segments: &[(std::ops::Range<u64>, &[u32])]) -> Result<Self, String> {
        let mut insns = BTreeMap::new();
        let mut pending = vec![entry];
        let mut indirect = false;
        while let Some(pc) = pending.pop() {
            if insns.contains_key(&pc) {
                continue;
            }
            let Some((range, words)) = segments.iter().find(|(r, _)| r.contains(&pc)) else {
                // An outgoing edge stops here. A sample following it stays incomplete.
                continue;
            };
            let word = words[((pc - range.start) / 4) as usize];
            let insn = nocompiler_arch::decode(&Arch::AArch64, &word.to_le_bytes(), Addr(pc))
                .ok_or_else(|| format!("decode failed at {pc:#x}"))?;
            match insn.flow {
                Flow::Branch(_) | Flow::CondBranch(_) | Flow::Next | Flow::Return => {}
                Flow::Call(t) if segments.iter().any(|(r, _)| r.contains(&t.get())) => {
                    pending.push(t.get());
                }
                // Without a jump table bound any word may be a target. Keep the
                // previous conservative scan in this case, once per image.
                Flow::IndirectBranch if insn.mnemonic == "br" => {
                    if !indirect {
                        indirect = true;
                        for (range, _) in segments {
                            pending.extend(range.clone().step_by(4));
                        }
                    }
                }
                _ => return Err(format!("unsupported control flow at {pc:#x}")),
            }
            pending.extend(insn.successors().map(Addr::get));
            insns.insert(pc, insn);
        }
        Ok(Self { entry, insns })
    }

    fn loops(&self) -> Vec<Vec<u64>> {
        let pcs: Vec<_> = self.insns.keys().copied().collect();
        loop_points_at(
            &pcs,
            |pc| pc + 4,
            |pc| match self.insns[&pc].flow {
                Flow::Branch(t) | Flow::CondBranch(t) if self.insns.contains_key(&t.get()) => {
                    Some(t.get())
                }
                _ => None,
            },
            |pc| self.insns[&pc].flow.falls_through(),
            |pc| {
                // A cut does not relate the flags read by b.cond.
                let i = &self.insns[&pc];
                if matches!(i.flow, Flow::CondBranch(_)) && i.mnemonic.starts_with("b.") {
                    pc.checked_sub(4)
                        .filter(|p| self.insns.contains_key(p))
                        .unwrap_or(pc)
                } else {
                    pc
                }
            },
        )
    }
}

struct Program {
    entry: u64,
    insns: BTreeMap<u64, Vec<IrOp>>,
    vector_inputs: Vec<u8>,
}

#[derive(Debug, PartialEq, Eq)]
enum TraceFailure {
    FuelExhausted,
    Incomplete,
    /// A read of memory the sample did not seed (its first byte's address).
    Unseeded(u64),
}

impl Program {
    fn new(cfg: &Cfg) -> Result<Self, String> {
        if cfg.insns.len() as u64 > MAX_INSNS {
            return Err(format!(
                "sampling supports at most {MAX_INSNS} instructions per side"
            ));
        }
        let mut insns = BTreeMap::new();
        for (&pc, insn) in &cfg.insns {
            let mut lifted = lift(insn);
            if matches!(insn.flow, Flow::Call(_)) {
                // the callee runs here (`Cfg` admits only calls into the segments): keep the
                // link write and the call, not the caller-saved clobbers of an opaque call
                lifted.ops.truncate(2);
            }
            if !lifted.complete || lifted.ops.iter().any(|op| op.op == Op::Undefine) {
                return Err(format!("unsupported lift of {} at {pc:#x}", insn.mnemonic));
            }
            insns.insert(pc, lifted.ops);
        }
        Ok(Self {
            entry: cfg.entry,
            vector_inputs: (0..32)
                .filter(|&i| {
                    let range = vec_offset(i)..vec_offset(i) + 16;
                    insns.values().flatten().flat_map(IrOp::inputs).any(|v| {
                        v.space == nocompiler_ir::op::Space::Register && range.contains(&v.offset)
                    })
                })
                .collect(),
            insns,
        })
    }

    fn touches_memory(&self) -> bool {
        self.insns
            .values()
            .flatten()
            .any(|op| matches!(op.op, Op::Load | Op::Store))
    }

    fn at(&self, pc: u64) -> Option<&[IrOp]> {
        self.insns.get(&pc).map(Vec::as_slice)
    }

    fn trace<'a>(
        &self,
        entry: &[u64; 32],
        memory: &'a MemoryMap,
        loops: &[Vec<u64>],
        zone: u64,
    ) -> Result<(Machine<'a>, Vec<Mark>), TraceFailure> {
        let mut m = Machine::over(memory);
        m.log = Some(Vec::new());
        for (r, &value) in entry.iter().enumerate() {
            m.set_reg(offset(r), 8, value);
        }
        // Different live-in SIMD lanes must not all look like zero. Use the
        // same deterministic draw on both sides, independent of instruction order.
        for &i in &self.vector_inputs {
            let mut rng = Rng((entry[LINK] << 6) | (i as u64 + 1));
            m.set_reg(vec_offset(i), 8, rng.next());
            m.set_reg(vec_offset(i) + 8, 8, rng.next());
        }
        let mut marks = Vec::new();
        let mut pc = self.entry;
        let mut stack_bytes = 0;
        for _ in 0..FUEL {
            let ops = self.at(pc).ok_or(TraceFailure::Incomplete)?;
            if loops.iter().flatten().any(|&p| p == pc) {
                let stack: Vec<_> = m
                    .written()
                    .range(entry[SP] - zone..entry[SP])
                    .map(|(&a, &b)| (entry[SP] - a, b))
                    .collect();
                stack_bytes += stack.len();
                if stack_bytes > 16_384 {
                    return Err(TraceFailure::Incomplete);
                }
                marks.push(Mark {
                    pc,
                    regs: std::array::from_fn(|r| m.reg(offset(r), 8)),
                    outside: 0, // Only used for straight-line cut discovery.
                    stack,
                });
            }
            pc += 4;
            m.end_instruction();
            for op in ops {
                let action = step(&mut m, op);
                if let Some(a) = m.unknown_reads.first() {
                    return Err(TraceFailure::Unseeded(a.get()));
                }
                match action {
                    Step::Next => {}
                    Step::Jump(t) => {
                        pc = t.get();
                        break;
                    }
                    Step::Leave(t) if t.get() == entry[LINK] => return Ok((m, marks)),
                    // a call into, and the return from, a function run as part of this one
                    Step::Call(t) | Step::Leave(t) if self.at(t.get()).is_some() => {
                        pc = t.get();
                        break;
                    }
                    _ => return Err(TraceFailure::Incomplete),
                }
            }
        }
        Err(TraceFailure::FuelExhausted)
    }
}

fn sample_input(rng: &mut Rng) -> ([u64; 32], MemoryMap) {
    let mut entry = std::array::from_fn(|_| rng.next());
    entry[SP] = 0x7000_0000 - 16 * rng.below(64);
    entry[LINK] = 0x4000_0000 + 4 * rng.below(1 << 20);
    let mut mem = MemoryMap::new();
    let mut seed = |rng: &mut Rng, start, len, pointers: &[u64]| {
        let mut bytes: Vec<u8> = (0..len)
            .step_by(8)
            .flat_map(|_| rng.next().to_le_bytes())
            .collect();
        for (k, p) in pointers.iter().enumerate() {
            bytes[8 + 8 * k..16 + 8 * k].copy_from_slice(&p.to_le_bytes());
        }
        let range = AddrRange::sized(Addr(start), len).unwrap();
        mem.add(Segment::new(range, Perms::new(true, true, false), "sample", 0, bytes).unwrap());
    };
    seed(rng, entry[SP] - STACK, STACK, &[]);
    // Mix short counts with buffers at separate bases. Vary their alignment in
    // the seeded range so that the affine solver sees more than page-aligned pointers.
    for (r, value) in entry.iter_mut().enumerate().skip(ABI.arg_start).take(8) {
        if *value & 1 == 0 {
            // short counts, and some up to 64 (the buffer facts' extents come from these runs)
            *value = (*value >> 32) % if *value & 2 == 0 { 17 } else { 65 };
        } else {
            let base = 0x1000_0000 + (r as u64) * 0x0100_0000 + ((*value >> 32) % 1024) * 4096;
            // Some buffers start with pointers to buffers of their own (an array of rows):
            // the pointed-to buffers at a separate base, 8-byte aligned like the array.
            let rows: Vec<u64> = if *value & 4 != 0 {
                (0..POINTERS)
                    .map(|k| {
                        let at = 0x2000_0000 + (r as u64) * 0x0100_0000 + k * 0x0001_0000;
                        seed(rng, at, BUFFER, &[]);
                        at + 8 * (rng.below(8))
                    })
                    .collect()
            } else {
                Vec::new()
            };
            *value = if rows.is_empty() {
                base + 8 + (*value >> 16) % 64
            } else {
                base + 8
            };
            seed(rng, base, BUFFER, &rows);
        }
    }
    (entry, mem)
}

/// Where the signature-guided sampler puts the buffers: above the untyped sampler's regions
/// (buffers, rows, arena, return addresses).
const TYPED_BASE: i128 = 0x1_0000_0000;
/// The bytes of a signature's buffer seeded at most.
const TYPED_BUFFER: u64 = 1 << 20;

/// An entry state that meets the left signature's precondition (and the right one's, as far as
/// the registers determine it): the untyped state with the input registers and the
/// capabilities' buffers the signature gives.
fn typed_input(rng: &mut Rng, sl: &Sig, sr: Option<&Sig>) -> Option<([u64; 32], MemoryMap)> {
    let (mut entry, mut mem) = sample_input(rng);
    let env = sl.sample_at(rng, TYPED_BASE)?;
    for (q, v) in sl.registers(&env) {
        if (q as usize) < SP {
            entry[q as usize] = v;
        }
    }
    if sr.is_some_and(|sr| sr.admits(&|q| entry[q as usize & 31]) == Some(false)) {
        return None;
    }
    for (b, n) in sl.buffers(&env) {
        let n = n.min(TYPED_BUFFER).div_ceil(8) * 8;
        let bytes: Vec<u8> = (0..n)
            .step_by(8)
            .flat_map(|_| rng.next().to_le_bytes())
            .collect();
        let range = AddrRange::sized(Addr(b), n)?;
        mem.add(Segment::new(range, Perms::new(true, true, false), "typed", 0, bytes).ok()?);
    }
    Some((entry, mem))
}

/// Pointers stored in memory (a struct of pointers, `task->im->buf`) point into an arena whose
/// 4 KiB pages are seeded when a run first reads them; the run is then repeated on both sides.
const ARENA: u64 = 0x2000_0000;
const ARENA_SLOTS: u64 = 1024;
const ARENA_SLOT: u64 = 1 << 20;
const PAGE: u64 = 4096;

/// Words of a structured buffer: half small counts, half pointers into the arena.
fn structured_bytes(rng: &mut Rng, len: u64) -> Vec<u8> {
    (0..len)
        .step_by(8)
        .flat_map(|_| {
            let w = if rng.next() & 1 == 0 {
                rng.below(65)
            } else {
                ARENA + rng.below(ARENA_SLOTS) * ARENA_SLOT + 8 * rng.below(8)
            };
            w.to_le_bytes()
        })
        .collect()
}

/// An entry whose argument buffers hold structured words (see [`ARENA`]).
fn sample_structured(rng: &mut Rng) -> ([u64; 32], MemoryMap) {
    let (entry, mut mem) = sample_input(rng);
    let bufs: Vec<u64> = (ABI.arg_start..ABI.arg_start + 8)
        .map(|r| entry[r])
        .filter(|&v| v >= 0x1000_0000)
        .collect();
    for v in bufs {
        // `sample_input` seeds each buffer at `v - 8 - (v >> 16) % 64` rounded to a page
        let base = (v - 8) & !(PAGE - 1);
        let bytes = structured_bytes(rng, BUFFER);
        mem.patch(Addr(base), &bytes);
    }
    (entry, mem)
}

/// Seed the arena page holding `a`, if `a` is in the arena and the page is new.
fn seed_page(rng: &mut Rng, mem: &mut MemoryMap, a: u64) -> bool {
    if !(ARENA..ARENA + ARENA_SLOTS * ARENA_SLOT).contains(&a) || mem.slice(Addr(a), 1).is_some() {
        return false;
    }
    let base = a & !(PAGE - 1);
    let range = AddrRange::sized(Addr(base), PAGE).unwrap();
    let bytes = structured_bytes(rng, PAGE);
    mem.add(Segment::new(range, Perms::new(true, true, false), "arena", 0, bytes).unwrap());
    true
}

fn same_observation(
    l: &Machine<'_>,
    r: &Machine<'_>,
    outs: &[u8],
    sp: u64,
    zone: u64,
    mem: &MemoryMap,
) -> bool {
    let byte = |m: &Machine<'_>, a| {
        m.written()
            .get(&a)
            .copied()
            .or_else(|| mem.slice(Addr(a), 1).map(|b| b[0]))
    };
    outs.iter()
        .all(|&q| l.reg(offset(q as usize), 8) == r.reg(offset(q as usize), 8))
        && l.written()
            .keys()
            .chain(r.written().keys())
            .all(|&a| (sp - zone..sp).contains(&a) || byte(l, a) == byte(r, a))
}

#[derive(Clone)]
pub(crate) struct InferenceFailure {
    pub code: &'static str,
    pub message: String,
}

impl InferenceFailure {
    pub(crate) fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

pub(crate) fn propose(
    l: &Side,
    r: &Side,
    outs: &[u8],
    zone: u64,
    samples: &Samples,
) -> Result<Vec<String>, InferenceFailure> {
    let inspect =
        |side| Cfg::new(side).map_err(|err| InferenceFailure::new("unsupported_cfg", err));
    let (l_types, r_types) = (l.types.as_ref(), r.types.as_ref());
    let (l, r) = (inspect(l)?, inspect(r)?);
    let (ll, lr) = (l.loops(), r.loops());
    if ll.len() != lr.len() {
        return Err(InferenceFailure::new(
            "different_loop_structures",
            format!(
                "detected {} left and {} right loop headers",
                ll.len(),
                lr.len()
            ),
        ));
    }
    let head = format!(
        "outs {}\nzone {zone}\n",
        outs.iter()
            .map(|&q| ABI.names[q as usize])
            .collect::<Vec<_>>()
            .join(" ")
    );
    if ll.is_empty() {
        return Ok(vec![head]);
    }
    if zone > STACK {
        return Err(InferenceFailure::new(
            "unsupported_sampling",
            format!("sampling supports a stack zone of at most {STACK} bytes"),
        ));
    }
    let sigs = (l_types.map(|t| &t.1.sig), r_types.map(|t| &t.1.sig));
    let runs = samples.runs(&l, &r, &ll, &lr, outs, zone, sigs)?;
    // the buffers the samples access: entry facts (no wrap, no overlap with each other or the
    // stack), as on RV64 (`infer::buffer_facts`)
    let mut head = head;
    for f in buffer_facts_for(&a64_buffers(runs, zone), zone, ABI.names) {
        head += &format!("pre {f}\n");
    }
    let candidates = loop_candidates(runs, &ll, &lr, &head, ABI, &[]);
    if candidates.is_empty() {
        return Err(InferenceFailure::new(
            "no_loop_cut_alignment",
            "no loop cut alignment found in the clean samples",
        ));
    }
    Ok(candidates)
}

/// The sample runs of a pair, drawn once: the buffer facts (`buffer_pre`) and the Rust proposer
/// (`propose`) read the same runs. The draws are deterministic (fixed seeds), so sharing them
/// changes no result.
#[derive(Default)]
pub(crate) struct Samples(std::cell::OnceCell<Result<Vec<Run>, InferenceFailure>>);

impl Samples {
    #[allow(clippy::too_many_arguments)]
    fn runs(
        &self,
        l: &Cfg,
        r: &Cfg,
        ll: &[Vec<u64>],
        lr: &[Vec<u64>],
        outs: &[u8],
        zone: u64,
        sigs: (Option<&Sig>, Option<&Sig>),
    ) -> Result<&[Run], InferenceFailure> {
        self.0
            .get_or_init(|| sample_runs(l, r, ll, lr, outs, zone, sigs))
            .as_ref()
            .map(Vec::as_slice)
            .map_err(Clone::clone)
    }
}

/// Paired sample runs of both sides (the loop points marked), at least 3.
fn sample_runs(
    l: &Cfg,
    r: &Cfg,
    ll: &[Vec<u64>],
    lr: &[Vec<u64>],
    outs: &[u8],
    zone: u64,
    sigs: (Option<&Sig>, Option<&Sig>),
) -> Result<Vec<Run>, InferenceFailure> {
    let (ll, lr) = (ll.to_vec(), lr.to_vec());
    // a typed pair: entry states that meet the signatures, while some can be drawn
    let mut typed = sigs.0;
    let mut typed_misses = 0;
    let lift =
        |cfg| Program::new(cfg).map_err(|err| InferenceFailure::new("unsupported_sampling", err));
    let (l, r) = (lift(l)?, lift(r)?);
    let memory_free = !l.touches_memory() && !r.touches_memory();
    let mut rng = Rng(1);
    let mut runs = Vec::new();
    // Sampling only filters the data used to suggest invariants. In particular
    // a mismatch supplies neither a precondition nor a counterexample.
    let mut marks = 0;
    let mut fuel_pairs = 0;
    let mut attempts = 0;
    // Draw until there are enough usable pairs: an argument that must be a buffer of row
    // pointers, another a buffer and a third a count leaves few of the first draws usable.
    for k in 0..ATTEMPTS {
        if k >= 128 && runs.len() >= USABLE {
            break;
        }
        attempts += 1;
        let (entry, memory) = match typed {
            Some(sl) => match typed_input(&mut rng, sl, sigs.1) {
                Some(x) => x,
                None => {
                    typed_misses += 1;
                    if typed_misses >= 256 && runs.is_empty() {
                        typed = None;
                    }
                    continue;
                }
            },
            None => sample_input(&mut rng),
        };
        match (
            l.trace(&entry, &memory, &ll, zone),
            r.trace(&entry, &memory, &lr, zone),
        ) {
            (Ok((mut ml, left)), Ok((mut mr, right)))
                if same_observation(&ml, &mr, outs, entry[SP], zone, &memory) =>
            {
                marks += left.len() + right.len();
                let mut log = ml.log.take().unwrap_or_default();
                log.extend(mr.log.take().unwrap_or_default());
                runs.push(Run {
                    entry,
                    log,
                    left,
                    right,
                });
                if marks >= 8192 {
                    break;
                }
            }
            (Err(TraceFailure::FuelExhausted), _) | (_, Err(TraceFailure::FuelExhausted)) => {
                fuel_pairs += 1;
            }
            _ => {}
        }
    }
    // Too few clean runs that reach a loop: try entries whose buffers hold pointers (structs of
    // pointers), seeding the pages the runs read on demand and repeating both sides on the grown
    // memory.
    // Code that neither loads nor stores runs the same on any memory: its structured entries
    // would only be more draws of the registers above, which gave too few runs already.
    let looping = |runs: &[Run]| runs.iter().filter(|r| !r.left.is_empty()).count();
    if looping(&runs) < 3 && !memory_free {
        let mut rng = Rng(2);
        // each pointer field is a coin flip, so few entries are usable: many cheap attempts
        for _ in 0..32768 {
            attempts += 1;
            let (entry, mut memory) = sample_structured(&mut rng);
            for _ in 0..16 {
                let unseeded = match (
                    l.trace(&entry, &memory, &ll, zone),
                    r.trace(&entry, &memory, &lr, zone),
                ) {
                    (Ok((mut ml, left)), Ok((mut mr, right))) => {
                        if same_observation(&ml, &mr, outs, entry[SP], zone, &memory) {
                            let mut log = ml.log.take().unwrap_or_default();
                            log.extend(mr.log.take().unwrap_or_default());
                            runs.push(Run {
                                entry,
                                log,
                                left,
                                right,
                            });
                        }
                        None
                    }
                    (Err(TraceFailure::Unseeded(a)), _) | (_, Err(TraceFailure::Unseeded(a))) => {
                        Some(a)
                    }
                    (Err(TraceFailure::FuelExhausted), _)
                    | (_, Err(TraceFailure::FuelExhausted)) => {
                        fuel_pairs += 1;
                        None
                    }
                    _ => None,
                };
                match unseeded {
                    Some(a) if seed_page(&mut rng, &mut memory, a) => {}
                    _ => break,
                }
            }
            if looping(&runs) >= 32 {
                break;
            }
        }
    }
    if runs.len() < 3 {
        let code = if fuel_pairs == attempts {
            "sampling_fuel_exhausted"
        } else {
            "insufficient_usable_samples"
        };
        return Err(InferenceFailure::new(
            code,
            format!(
                "needed at least 3 usable sample pairs, got {} of {attempts}; {fuel_pairs} pairs hit the sampling fuel limit",
                runs.len()
            ),
        ));
    }
    Ok(runs)
}

/// The buffers of the runs, each extent rounded up to twice a power of two: a sampled maximum
/// count is below the precondition's bound (`x1 <=u 64`), and a larger extent only strengthens
/// the entry fact (the caller's buffers are further from the stack).
fn a64_buffers(runs: &[Run], zone: u64) -> Vec<(usize, u64, bool)> {
    buffers_of(runs, zone, SP, ABI.arg_start)
        .into_iter()
        .map(|(q, l, w)| (q, 2 * l.next_power_of_two(), w))
        .collect()
}

/// The buffer entry facts of a pair (certificate notation), from sample runs; none when the
/// pair has no loops or cannot be sampled. For the Lean proposer, which takes them as `pre`.
pub(crate) fn buffer_pre(
    l: &Side,
    r: &Side,
    outs: &[u8],
    zone: u64,
    samples: &Samples,
) -> Vec<String> {
    let sigs = (
        l.types.as_ref().map(|t| &t.1.sig),
        r.types.as_ref().map(|t| &t.1.sig),
    );
    let (Ok(l), Ok(r)) = (Cfg::new(l), Cfg::new(r)) else {
        return vec![];
    };
    let (ll, lr) = (l.loops(), r.loops());
    if ll.is_empty() && lr.is_empty() || zone > STACK {
        return vec![];
    }
    // runs of code that neither loads nor stores access no buffers
    if let (Ok(pl), Ok(pr)) = (Program::new(&l), Program::new(&r))
        && !pl.touches_memory()
        && !pr.touches_memory()
    {
        return vec![];
    }
    match samples.runs(&l, &r, &ll, &lr, outs, zone, sigs) {
        Ok(runs) => buffer_facts_for(&a64_buffers(runs, zone), zone, ABI.names),
        Err(_) => vec![],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reachable_cfg_ignores_dead_calls_and_loops() {
        // Two successors converge at ret. Neither the external call, the invalid
        // word nor the unconditional self-loop between the blocks is reachable.
        let cfg = Cfg::from_words(
            0x1000,
            &[
                0xb40000a0,
                0x14000004,
                0x94000100,
                0xffff_ffff,
                0x14000000,
                0xd65f03c0,
            ],
        )
        .unwrap();
        assert_eq!(
            cfg.insns.keys().copied().collect::<Vec<_>>(),
            [0x1000, 0x1004, 0x1014]
        );
        assert!(cfg.loops().is_empty());
        assert!(Program::new(&cfg).unwrap().at(0x1008).is_none());
        // A conditional branch makes the otherwise dead call reachable.
        assert!(Cfg::from_words(0x1000, &[0xb4000040, 0xd65f03c0, 0x94000100]).is_err());
    }

    #[test]
    fn reachable_cfg_follows_calls_and_preserves_return_edges() {
        let cfg = Cfg::reachable(
            0x1000,
            &[
                (0x1000..0x1008, &[0x94000400, 0xd65f03c0]),
                (0x2000..0x2008, &[0xd65f03c0, 0xffff_ffff]),
            ],
        )
        .unwrap();
        assert_eq!(
            cfg.insns.keys().copied().collect::<Vec<_>>(),
            [0x1000, 0x1004, 0x2000]
        );
    }

    #[test]
    fn sample_fmla_accumulates_each_lane() {
        // fmla v0.2d,v2.2d,v3.2d / fmadd d0,d2,d3,d0
        let inputs = [0x4e63cc40, 0x1f430040];
        let run = |words: &[u32]| {
            let mut machine = Machine::new();
            for (r, x) in [(0, 1.0f64), (2, 2.0), (3, 3.0)] {
                machine.set_reg(vec_offset(r), 8, x.to_bits());
                machine.set_reg(vec_offset(r) + 8, 8, (x + 1.0).to_bits());
            }
            for word in words {
                let cfg = Cfg::from_words(0x1000, &[*word]).unwrap();
                let p = Program::new(&cfg).unwrap();
                machine.end_instruction();
                for op in p.at(0x1000).unwrap() {
                    assert_eq!(step(&mut machine, op), Step::Next);
                }
            }
            (
                machine.reg(vec_offset(0), 8),
                machine.reg(vec_offset(0) + 8, 8),
            )
        };
        let packed = run(&inputs[..1]);
        let scalar = run(&inputs[1..2]);
        assert_eq!(packed.0, scalar.0);
        assert_eq!(packed.0, 7.0f64.to_bits());
        assert_eq!(packed.1, 14.0f64.to_bits());
        assert_eq!(scalar.1, 0);
    }

    #[test]
    fn fp_compare_uses_concrete_witness_and_unordered_flags() {
        use nocompiler_ir::lift::aarch64::{flag_c, flag_n, flag_v, flag_z};
        let cfg = Cfg::from_words(0x1000, &[0x1e600800, 0x1e602008]).unwrap(); // fmul d0,d0,d0; fcmp d0,#0
        let program = Program::new(&cfg).unwrap();
        for (x, expected) in [
            (-0.0f64, [0, 1, 1, 0]),
            (f64::NAN, [0, 0, 1, 1]),
            (2.0, [0, 0, 1, 0]),
        ] {
            let mut m = Machine::new();
            m.set_reg(vec_offset(0), 8, x.to_bits());
            for ops in program.insns.values() {
                m.end_instruction();
                for op in ops {
                    assert_eq!(step(&mut m, op), Step::Next);
                }
            }
            assert_eq!(
                [flag_n(), flag_z(), flag_c(), flag_v()].map(|v| m.reg(v.offset, 1)),
                expected
            );
        }
    }

    /// A signature `x0: ρ, x1: n, x2: m` with `8 ∣ ρ, 2 ≤ n ≤ 40, m = 8n` and `ρ ↦ bytes[8n]`:
    /// every typed entry meets it and the buffer is mapped to its end.
    #[test]
    fn typed_entries_meet_the_signature() {
        use crate::certificate::typed::{Cap, Fm, Lin};
        let l = |k: i128, t: &[(i128, u32)]| Lin {
            k,
            terms: t.to_vec(),
        };
        let sig = Sig {
            params: vec![0, 1, 2],
            ins: vec![
                (0, l(0, &[(1, 0)])),
                (1, l(0, &[(1, 1)])),
                (2, l(0, &[(1, 2)])),
            ],
            pre: vec![
                Fm::Dvd(8, l(0, &[(1, 0)])),
                Fm::Le(l(2, &[]), l(0, &[(1, 1)])),
                Fm::Le(l(0, &[(1, 1)]), l(40, &[])),
                Fm::Eq(l(0, &[(1, 2)]), l(0, &[(8, 1)])),
            ],
            caps: vec![Cap {
                guard: Fm::True,
                base: l(0, &[(1, 0)]),
                len: l(0, &[(8, 1)]),
                rw: false,
            }],
            ..Default::default()
        };
        let mut rng = Rng(7);
        for _ in 0..50 {
            let (e, mem) = typed_input(&mut rng, &sig, Some(&sig)).expect("an entry");
            assert_eq!(e[0] % 8, 0);
            assert!((2..=40).contains(&e[1]), "{}", e[1]);
            assert_eq!(e[2], 8 * e[1]);
            assert!(mem.read(Addr(e[0] + 8 * e[1] - 8), 8).is_ok());
        }
    }

    #[test]
    fn records_loop_visits_and_stack_writes() {
        let cfg = Cfg::from_words(
            0x1000,
            &[
                0xd10043ff, // sub sp, sp, #16
                0xf90003e0, // str x0, [sp]
                0xf94003e0, // ldr x0, [sp]
                0xf1000421, // subs x1, x1, #1
                0x54ffffc1, // b.ne back to the load
                0x910043ff, // add sp, sp, #16
                0xd65f03c0, // ret
            ],
        )
        .unwrap();
        let mut entry = [0; 32];
        entry[0] = 0x1234;
        entry[1] = 3;
        entry[LINK] = 0x2000;
        entry[SP] = 0x8000;
        let memory = MemoryMap::new();
        let loops = cfg.loops();
        let p = Program::new(&cfg).unwrap();
        assert_eq!(loops, vec![vec![0x1008, 0x100c]]);
        assert!(p.touches_memory());
        let (end, marks) = p.trace(&entry, &memory, &loops, 16).unwrap();
        assert_eq!(
            marks
                .iter()
                .filter(|m| m.pc == 0x1008)
                .map(|m| m.regs[1])
                .collect::<Vec<_>>(),
            [3, 2, 1]
        );
        assert_eq!(marks[0].regs[SP], 0x7ff0);
        assert_eq!(marks[0].stack[..2], [(16, 0x34), (15, 0x12)]);
        assert_eq!(end.reg(offset(0), 8), entry[0]);
        assert_eq!(end.reg(offset(SP), 8), entry[SP]);
    }

    /// A loop that never touches memory skips the structured (pointer-seeded) entries, whose
    /// memory it cannot read: `b .` exhausts the fuel on the plain entries alone.
    #[test]
    fn memory_free_loop_skips_structured_entries() {
        let spin = Cfg::from_words(0x1000, &[0x14000000]).unwrap(); // b .
        assert!(!Program::new(&spin).unwrap().touches_memory());
        let loops = spin.loops();
        let Err(e) = sample_runs(&spin, &spin, &loops, &loops, &[0], 0, (None, None)) else {
            panic!("a never-returning loop has no usable samples");
        };
        assert_eq!(e.code, "sampling_fuel_exhausted");
        assert!(
            e.message.contains(&format!("of {ATTEMPTS};")),
            "{}",
            e.message
        );
    }

    #[test]
    fn abandons_incomplete_traces() {
        let mut entry = [0; 32];
        entry[SP] = 0x8000;
        entry[LINK] = 0x2000;
        let memory = MemoryMap::new();
        for (words, expected) in [
            (&[0x14000000][..], TraceFailure::FuelExhausted), // b .
            (&[0x14000002][..], TraceFailure::Incomplete),    // branch outside the region
            (&[0xd65f0000][..], TraceFailure::Incomplete),    // ret x0
            (
                &[0xf94003e0, 0xd65f03c0][..],
                TraceFailure::Unseeded(0x8000),
            ), // unseeded read
        ] {
            let cfg = Cfg::from_words(0x1000, words).unwrap();
            let p = Program::new(&cfg).unwrap();
            assert_eq!(
                p.trace(&entry, &memory, &cfg.loops(), 0).err(),
                Some(expected)
            );
        }
        let cfg = Cfg::from_words(0x1000, &[0x9ac05c00]).unwrap(); // crc32cx w0, w0, x0 (not lifted)
        assert!(cfg.loops().is_empty());
        assert!(Program::new(&cfg).is_err());
    }

    #[test]
    fn samples_integer_vector_code() {
        let cfg = Cfg::from_words(
            0x1000,
            &[
                0xfd400000, // ldr d0, [x0]
                0x2e31a801, // uminv b1, v0.8b
                0x2e30a802, // umaxv b2, v0.8b
                0x0e013c20, // umov w0, v1.b[0]
                0x0e013c41, // umov w1, v2.b[0]
                0xd65f03c0, // ret
            ],
        )
        .unwrap();
        let p = Program::new(&cfg).unwrap();
        let mut entry = [0; 32];
        entry[0] = 0x4000;
        entry[SP] = 0x8000;
        entry[LINK] = 0x2000;
        let mut memory = MemoryMap::new();
        let bytes = vec![7, 200, 3, 9, 250, 4, 5, 6];
        let range = AddrRange::sized(Addr(0x4000), 8).unwrap();
        memory.add(Segment::new(range, Perms::new(true, false, false), "in", 0, bytes).unwrap());
        let (m, _) = p.trace(&entry, &memory, &[], 0).ok().unwrap();
        assert_eq!((m.reg(offset(0), 8), m.reg(offset(1), 8)), (3, 250));
    }
}
