# The instruction-set models

Each ISA provides four things:

- a **decoder and instruction semantics** (trusted);
- a **permission-checked step** `Step c P` that fetches from a code image;
- a **hardware step** that fetches from memory, used by the adequacy theorems;
- a **lowering** to the shared micro-operations, through which the generic checkers reach the ISA
  ([soundness.md](soundness.md)).

How each model is tested is in [trust.md](../trust.md). Coverage per feature is in
[support-matrix.md](../reference/support-matrix.md).

```mermaid
flowchart LR
  Dec["decoder + semantics (trusted)"] --> Step["Step c P: fetch from the code image, permission-checked"]
  Dec --> Hw["hardware step (fetch from memory)"]
  Step -->|"adequacy: VerifiedImg.hw / Exec.hw_safe"| Hw
  Dec --> Low["IsaLowering (proved)"]
  Low --> Chk["generic typed and relational checkers"]
  Chk --> Step
```

| ISA | Semantics | Status |
| --- | --- | --- |
| RV64 (RV64IM + Zba + Zbb) | Own model, plus a mixed-width variant with compressed instructions for whole programs | Typed and relational, proved |
| AArch64 | Google DeepMind's Arm model (Armv8.0-A and a few later features), vendored unmodified, plus an extension layer | Typed and relational, proved |
| ARMv7E-M / Thumb-2 (Cortex-M4/M7) | Own model, integer and DSP subset | Experimental. Typed and relational, proved; no FPU, no compilation from source |

## 1. RV64

There are two models:

- The **typed checker's model** fetches 32-bit words.
- The **mixed-width model** is byte-addressed and also decodes compressed instructions. Whole-program and
  replacement proofs use it, because linked programs contain compressed instructions.

### 1.1 Instructions the mixed-width model does not interpret

In a replacement proof, code outside the replaced region runs on both sides from related states. For an
instruction that only reads and writes registers, its exact meaning does not matter. Only two things do:

- it is **deterministic**;
- its **footprint** is exact (every memory access and control transfer is visible).

So the model runs a fixed class of instructions as one step of an opaque, deterministic function
`unmodeledStep` over the integer registers, FP registers and `fcsr`. Nothing else is known about this
function, so every theorem holds whatever the hardware computes. The step moves the pc by 4, touches no
memory and never faults.

| In the class | Not in the class |
| --- | --- |
| F/D arithmetic, fused multiply-add, comparisons, conversions | Counters (`rdcycle`, `rdtime`, `rdinstret`) |
| Accesses to `fflags` / `frm` / `fcsr` | `fence.i` |
| `fence` | Reserved encodings, anything touching memory or the pc |

Known gap: on hardware, an FP operation with dynamic rounding traps if `frm` holds an invalid value; the
model does not. An original that sets an invalid `frm` is outside its input contract.

### 1.2 Memory instructions

These are decoded exactly: compressed loads and stores, the compressed integer ALU forms, and the A extension
on one hart.

- `lr` loads and sets the reservation.
- `sc` stores and writes 0 if the reservation matches; otherwise it writes 1 without storing. It clears the
  reservation either way. Spurious SC failure is not modelled, so the model covers runs where SC succeeds at
  its first matching attempt.
- AMOs are a read and a write that return the old value.
- `aq` / `rl` are ignored.

All of these lower to micro-operations, with the three lowering obligations proved.

## 2. AArch64

### 2.1 The vendored model

- The decoder and semantics are six files of the Google DeepMind code-verification model, vendored
  unmodified. A script checks this.
- The hardware step `HwStepUp` is upstream's step without hooks, proved equal to it against a pinned upstream.

### 2.2 The extension layer

It adds instruction families upstream lacks (currently dot product, `SDOT` / `UDOT`, and integer
multiply by element, `MUL` / `MLA` / `MLS` / `SMULL` / `UMLAL` … `Vm.h[i]` / `Vm.s[i]`) without changing
upstream:

- It decodes only words upstream does not decode, so no upstream word changes meaning.
- A second step constructor, `Step.ext`, steps an extension instruction under the same conditions as upstream
  ones. The hardware step runs the extension's execution on an extension word.
- Each instruction declares its memory access (both families are pure). A family without one does not step, so
  code using it is rejected.

**Dot product.** Each 32-bit lane of `Vd` gets the sum of four byte products, added modulo `2^32`, signed or
unsigned, vector or by-element. The 64-bit form zeroes the upper half. Testing:

- against QEMU on all 480 variants;
- the decoder against LLVM, including every single-bit flip of each word;
- three deliberately wrong semantics, each of which must disagree with QEMU.

Assemble with `+dotprod`.

**Multiply by element.** `MUL`, `MLA`, `MLS` (`.4h`/`.8h`/`.2s`/`.4s`) multiply each lane by one lane of
`Vm` modulo the lane width, then set, add or subtract; the 64-bit forms zero the upper half. The long
forms `SMULL`/`UMULL`, `SMLAL`/`UMLAL`, `SMLSL`/`UMLSL` and their `2` forms widen the low (or, for `2`,
high) half of `Vn` signed or unsigned, giving `.4s` from `.h` and `.2d` from `.s`. `Vm` is `v0`–`v15` for
`.h` (index 0–7) and `v0`–`v31` for `.s` (index 0–3). The saturating doubling and floating-point forms of
the class are not included. Testing as for dot product:

- against QEMU on every variant (all forms, arrangements and indices, register extremes);
- the decoder against LLVM, including every single-bit flip of each word;
- four deliberately wrong semantics (signedness, the element, the half of `Vn`, the upper half of
  `Vd`), each of which must disagree with QEMU.

Part of base Armv8.0 AdvSIMD; no extra assembler flag.

### 2.3 Memory model

- The machine faults on misalignment only where the architecture always does: sp-based accesses with a
  misaligned sp, atomics, exclusives, acquire/release.
- Ordinary unaligned `ldr` / `str` succeed, as on Normal memory with alignment checking off.
- With the MMU off or on Device memory, results hold only for code whose accesses are aligned.

## 3. ARMv7E-M / Thumb-2 (experimental)

### 3.1 The model

Results are stated over `Armv7em.Step prof c P`: fetch a 16- or 32-bit instruction from the code image,
decode, check permissions, execute. `prof` is `Profile.base` (ARMv7-M) or `Profile.withDsp` (ARMv7E-M).
Cortex-M4 and Cortex-M7 share the model. So does Cortex-M33 (ARMv8-M Mainline with the DSP
extension): every encoding the decoder accepts means the same in ARMv8-M Mainline, and the
encodings ARMv8-M adds (security-state changes `sg`/`bxns`/`blxns`, `tt`, acquire/release loads and
stores, the stack-limit registers) decode to no step. `nocompiler compile --cpu cortex-m33` builds
for it.

The model is compared with `qemu-arm` on random programs (all three CPUs):

- compared state: registers, the stack area, a scratch buffer, and the N, Z, C, V, Q flags;
- covered: 16- and 32-bit encodings, IT blocks, shifts, multiplies and divides, bit-field, saturate, extend,
  the modelled DSP instructions, every load/store addressing mode, and the SY barriers.

That test and an independent audit ([thumb2-isa.md](../audit/thumb2-isa.md)) found model bugs; each was
fixed with a regression theorem. One consequence: a write to SP of a value with bits [1:0] set has no step,
and the typed checker accepts an SP write only of a value it proves a multiple of 4.

### 3.2 Barriers

`dmb sy`, `dsb sy` and `isb sy` decode to `Instr.barrier` and step like `nop`: the pc advances by 4
and nothing else changes. That is exact for the machine the theorems are about, which has one core,
memory that every load reads as the last store left it, and a fixed code image. In that machine a
barrier cannot change a result:

- DMB and DSB order this core's memory accesses as other observers see them (other cores, DMA, a
  device behind a write buffer). The model has no other observer, and its loads and stores already
  complete in program order.
- DSB also waits for cache, branch-predictor and TLB maintenance and for an MPU or SCB write to take
  effect. The model has no caches, no MPU and no system-register writes (`msr` has no step).
- ISB flushes the pipeline so that later instructions are fetched again. Fetch reads the fixed code
  image, which no store changes.

So a barrier adds nothing to a memory-safety proof and takes nothing away. A function whose
correctness depends on the ordering a barrier gives (a doorbell write after a buffer fill, code
after an MPU change) gets no guarantee about that ordering. Its accesses are checked as usual.
Other barrier options (`dmb ish`, …), `wfi`/`wfe`/`sev`, `cpsid`/`cpsie` and `mrs`/`msr` still
have no step. The relational checker treats a barrier as unsupported, so an equivalence proof
never relates code with a barrier to code without one.

### 3.3 Not in the model (no step)

- RRX, TEQ, SBC with an immediate;
- DSP instructions beyond the modelled ones (APSR.GE is not modelled);
- division by zero, unaligned loads and stores;
- floating point, system instructions, exceptions and `EXC_RETURN`;
- UNPREDICTABLE encodings and the PC/SP forms the audit flagged.

What this means for the theorems:

- A **typed** theorem proves a checked program never reaches one of these.
- A **relational** theorem is a partial equivalence. It says nothing about an input on which either side
  reaches one, while the processor would continue.

### 3.4 32-bit values in the 64-bit relational checker

The relational checker works on 64-bit words. The ARMv7E-M instance:

- zero-extends registers, pcs and addresses;
- masks every computed value and address back to 32 bits;
- keeps accesses aligned, so none straddles `2^32`.

The result is stated back in 32 bits. The entry condition asks that the compared-out stack zone not wrap below
address 0. Small test pairs check that accepted pairs are equal exactly modulo `2^32` (carries, signed
comparison, extension, shifts, addresses wrapping to 0), and that pairs only a 64-bit reading would accept are
rejected.

### 3.5 What equivalence means: ABI-level function equivalence

Two functions called under AAPCS32 are entered in the same state and observed when each returns to the caller.

| Compared | Not compared |
| --- | --- |
| The return pc | The APSR flags (caller-saved under AAPCS) |
| The result registers the certificate names | Other caller-saved registers |
| Callee-saved `r4`–`r11` and `sp` | The dead stack zone below the entry `sp` |
| Every memory byte outside that zone | The order, number and values of individual memory accesses |

Memory is plain RAM observed at return: no MMIO, interrupts or other bus masters.

This is the right notion for replacing a compiled function behind its symbol. It is **not** enough when:

- the compared code is a fragment whose successor reads the flags;
- a helper returns its result in APSR, or the code is followed by an `mrs` of Q or GE;
- a caller relies on stack bytes below its `sp`;
- memory is shared with devices, interrupt handlers, other cores or DMA.

Also, nothing yet forbids a pointer argument into the dead stack zone. No AAPCS-conforming caller passes one,
but the checker does not enforce it.

### 3.6 Capabilities in the Lean checker

Signatures mean the same as elsewhere, at `w = 32, k = 4`: an `int` field is an aligned 4-byte word equal to
its value modulo `2^32`; a `u8` field is a byte.

The Lean Thumb checker:

- tracks known fields of the signature's borrows: loads read them, stores at constant offsets update or drop
  them, joins and the exit must entail them;
- accepts guarded borrows in the function's own signature, usable only where the guard is entailed;
- rejects `take`, `give`, tokens, heap capabilities, and callee signatures with fields or guards.

Stacked arguments: `in sp: int(e)` binds the entry `sp`; `Fn.inKept` adds `sp₀ ≡ e (mod 2^32)` to the base
facts, and a field address may differ from its borrow's base by a constant only after replacing `sp₀` by
`e` (`Fn.spAlias`), the offset then being checked under the facts (`fieldAddr?`). An `i32` field is an entry
field fact like an `int` one (its value modulo `2^32`). Field facts are not kept across a call.

A callee's borrow at a `bl` is covered by a borrow of the caller (`Fn.callerCovers`) or lies in the caller's
own frame, between the current `sp` and the entry `sp` (`Fn.frameCovers`): an `sret` result object or another
local whose address the caller passes. `applyCall_parts` proves the callee's entry condition from this: the
lent bytes are in the caller's stack region, so they are writable to the caller, and they are at or above the
current `sp`, so they are apart from the callee's stack below it. A stack slot survives the call only if it is
at or above `sp` and apart from every writable loan not covered by a caller borrow (`Fn.slotKept`); the
callee's frame condition then keeps its bytes.

Features the Rust Thumb checker accepts beyond these give `checked` verdicts, not `proved` ones.

### 3.7 Functions that may run forever (`partial`, `ensures false`)

A `partial` Thumb signature means `MeetsFP` (`Typed/Sem.lean`): from every entry that meets the
precondition, every finite prefix of every run is safe (each step stays in the code domain and is allowed by
the signature's permissions), and a run that returns meets the postcondition and the memory frame. Nothing
is claimed about termination. `Fn.check_soundP` proves it (`Fn.check_soundFP` for a leaf; `compile` states a `partial` function's theorem this way, under `Fn.CalleesOkA` when a callee is an assumed `partial extern fn`); `Fn.check_soundA` gives `MeetsFA` (`MeetsF` for a
total signature, `MeetsFP` for a `partial` one), and `Lib.Ok`/`Prog.check_sound` carry `MeetsFA` per
function.

- Loops of a `partial` function need no measure: `Fn.edgeOk` checks only the subtyping into the target point
  (its `inv`), and the driver is `Core.ReachP.points` (one checked step from each point, then every prefix
  reaches a point or the exit) instead of the ranked `Core.Reach.points`. A total function's edges still
  decrease the rank, so `Fn.check_soundIn` (total, `MeetsF`) holds as before; it takes
  `f.sig.isPartial = false` (by `rfl` for a concrete function).
- A total function may not call a `partial` one (`Fn.structOk`: `!callee.isPartial || f.sig.isPartial`);
  a `partial` caller may call either. At a call the callee's `MeetsFP` run is lifted into the caller
  (`CallTarget.liftPrefix`); where it returns, the caller resumes at its next point.
- `ensures false` (`Sig.noReturn`): no state meets the exit condition, so a run that calls such a callee
  never comes back to the caller. `Fn.callNext` then requires no edge to the next point, only that the return
  address lies in the caller (`k + 1 < f.size`), which keeps it outside the callee's domain (the callee's
  `Entry` needs `retOutside`). The callee's precondition is still checked at the call (borrows, registers,
  stack), as for any call. A `bl` that ends a function (the return address would be the next function) is
  rejected, so `compile` builds Thumb with `-trap-unreachable`: a `udf` follows such a call, an untyped point.
- A function claimed `ensures false` that can return is rejected: its return must entail `false`.

This is partial correctness for the function itself, and a safety property of every step: an
`Error_Handler` that spins in `while (1);` or waits for a reset after writing `SCB->AIRCR`, and a polling loop
such as `while (!(STATUS & READY));`, are `partial`, and so is every function that calls one. Total
correctness (`MeetsF`) of their callers is then not claimed.

## 4. Adding an ISA

An ISA plugs into the shared proofs through one interface. Above it, the relational checker is proved once.
The typed checker's soundness is still proved per ISA today ([soundness.md](soundness.md);
[architecture.md](../architecture.md), "Target design and current state").

What a new ISA supplies, in order:

| Step | What | Trusted? |
| --- | --- | --- |
| 1. Model | `lean/isa/<isa>/`: decoding, semantics, machine state, `Step c P`, hardware step | **Trusted** |
| 2. Adequacy | `Step` agrees with the hardware step on a loaded image | Proved |
| 3. Lowering | `ISA/<ISA>/Lowering`: an `IsaLowering w` instance | Proved |
| 4. ABI | Definitions plus a `CallTarget` adapter | **Definitions trusted** |
| 5. Typed instance | `ISA/<ISA>/Typed` | Proved |
| 6. Relational instance | `ISA/<ISA>/Rel` | Proved |
| 7. Deployment (optional) | `Deployment/`: loader and start-up model | Proved |
| 8. Rust | Decoder, lowering, checkers, export to Lean | Untrusted |

A mistake outside the trusted rows makes a proof fail, not a false theorem.

Details per step:

1. **Model.** List its files in the trusted base ([trust.md](../trust.md)). Test it: differential runs against
   QEMU, the decoder against LLVM (including bit flips), and deliberately wrong semantics the tests must catch.
2. **Adequacy.** Results stated over `Step` then carry to the hardware (`VerifiedImg.hw` for RV64).
3. **Lowering.** A view of the state as the shared `MState`, and per opcode class:
   - `lower_exact`: the step is the lowered micro-operation run, for success and failure;
   - `lower_access`: the step's permission judgement is the trace's;
   - `lower_sys`: a trap hands the ISA's state to the environment.

   Use `opaque` for exact operations the checkers need not interpret (floating point, SIMD).
4. **ABI.** Stack pointer and its alignment, link register and return address, callee-saved registers.
   `Core.CallProof` then gives calls and returns.
5. **Typed instance.** The checker over the generic transfer, plus any ISA-local abstract component (flags,
   IT state, vector registers) with its own preservation lemmas. `Fn.check_sound` and `Prog.check_sound` for
   the ISA follow from the generic soundness and steps 2–4.
6. **Relational instance.** The symbolic step from the lowering (soundness from `sym_sound`), the ISA's
   observation at return (which registers and flags are compared), and the equivalence statement over
   `Core.Equiv`.
7. **Deployment.** The ELF or image loader and the start-up model, for whole-program and replacement theorems.
8. **Rust.** The decoder and lowering used by the Rust checkers; the typed checker's parser and ISA extensions
   (`nocompiler-typed`); the relational checker's lowering and certificate proposer (`nocompiler-rel`); and the
   export of each to Lean. Add the ISA to [support-matrix.md](../reference/support-matrix.md).
