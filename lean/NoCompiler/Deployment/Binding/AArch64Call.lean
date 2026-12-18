import NoCompiler.Deployment.Binding.AArch64Canonical
import NoCompiler.Deployment.Link.AArch64Call

/-! An ELF64 CALL26 at the end of a patch window. The symbol resolver supplies the
    linker's chosen target, and the unchanged preceding bytes bind as usual. -/
namespace NoCompiler.Deployment.Binding.AArch64Call

open NoCompiler NoCompiler.Deployment.ELF.Image
open NoCompiler.Machine (Byte)
open NoCompiler.Deployment.Link.Relocatable (patchWord)

structure Site where
  offset : Nat
  symbolTable : Nat
  symbol : Nat
  addend : Word
  instruction : BitVec 32
  deriving DecidableEq, Repr

/-- Authenticate the terminal relocation and reject other fields in this window. -/
def resolve (file : ByteArray) (sectionIndex offset length : Nat) : Option Site := do
  let (sectionStart, sec, entries) ← Relocatable.parseEntriesAt file .aarch64 sectionIndex
  let finish := offset + length
  if length ≤ 4 || offset % 4 != 0 || length % 4 != 0 || sec.bytes.size < finish then none
  let [entry] := entries.filter (fun e =>
    e.field.offset < finish && offset < e.field.offset + e.field.width) | none
  if entry.kind != 283 || entry.field.width != 4 || entry.field.offset + 4 != finish then none
  let addend ← entry.addend
  let instruction := BitVec.ofNat 32 (le file (sectionStart + entry.field.offset) 4)
  if instruction &&& 0xfc000000 != 0x94000000 then none
  return ⟨entry.field.offset, entry.symbolTable, entry.symbol, BitVec.ofNat 64 addend, instruction⟩

def Site.target (site : Site) (symbols : Nat → Nat → Word) : Word :=
  symbols site.symbolTable site.symbol + site.addend

def Site.word (site : Site) (base : Nat) (symbols : Nat → Nat → Word) : BitVec 32 :=
  patchWord .a64Call26 site.instruction (site.target symbols - BitVec.ofNat 64 (base + site.offset))

def Site.bytes (site : Site) (base : Nat) (symbols : Nat → Nat → Word) : CodeBytes :=
  rvBytes site.offset ⟨0, #[site.word base symbols]⟩

/-- The linker can choose any symbol address. Its CALL26 field is present alongside
    the section bytes outside all relocation footprints. -/
def Holds (sec : Relocatable.Section) (site : Site) (base : Nat)
    (symbols : Nat → Nat → Word) (mem : Word → Byte) : Prop :=
  Relocatable.Holds sec base mem ∧ InMem (site.bytes base symbols) base mem

/-- Only the opcode and the encodable displacement determine the linked word. -/
theorem callWord {site : Site} {base : Nat} {symbols : Nat → Nat → Word} {delta : BitVec 28}
    (opcode : site.instruction &&& 0xfc000000 = 0x94000000)
    (target : BitVec.ofNat 64 (base + site.offset) + delta.signExtend 64 = site.target symbols) :
    site.word base symbols = patchWord .a64Call26 0x94000000 (delta.signExtend 64) := by
  unfold Site.word
  rw [← target]
  have disp (addr : Word) : addr + delta.signExtend 64 - addr = delta.signExtend 64 := by bv_omega
  rw [disp]
  change (site.instruction &&& 0xfc000000) ||| _ = _
  rw [opcode]
  rfl

/-- The original and candidate use identical raw CALL26 instructions and
    reference the same symbol-table entry and addend. -/
def preserves (left right : Site) : Bool := decide (left = right)

theorem inMemThroughCall {sec : Relocatable.Section} {site : Site} {offset base : Nat}
    {symbols : Nat → Nat → Word} {mem : Word → Byte} {prefixBytes : Array UInt8} {delta : BitVec 28}
    (checked : Relocatable.check sec offset prefixBytes = true)
    (loaded : Holds sec site base symbols mem)
    (opcode : site.instruction &&& 0xfc000000 = 0x94000000)
    (target : BitVec.ofNat 64 (base + site.offset) + delta.signExtend 64 = site.target symbols) :
    InMem ⟨offset, prefixBytes⟩ base mem ∧
      InMem (rvBytes site.offset ⟨0, #[patchWord .a64Call26 0x94000000 (delta.signExtend 64)]⟩) base mem := by
  refine ⟨Relocatable.inMem checked loaded.1, ?_⟩
  have linked := loaded.2
  unfold Site.bytes at linked
  rw [callWord opcode target] at linked
  exact linked

open NoCompiler.ISA.AArch64

def callAddress (base : Word) (count : Nat) : Word := base + BitVec.ofNat 64 (count * 4)

def callDomain (base : Word) (count : Nat) : Dom := [(base, count * 4), (callAddress base count, 1)]

def callImage (base : Word) (ws : Array (BitVec 32)) (delta : BitVec 28) : Code :=
  ⟨base, ws.push (patchWord .a64Call26 0x94000000 (delta.signExtend 64))⟩

private theorem callOffset {base : Word} {count : Nat} (fit : count * 4 < 2^64) :
    (callAddress base count - base).toNat = count * 4 := by
  unfold callAddress
  have h : base + BitVec.ofNat 64 (count * 4) - base = BitVec.ofNat 64 (count * 4) := by bv_omega
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

private theorem callDomainIn (base : Word) (ws : Array (BitVec 32)) (st : Arm64.State) :
    InD (callDomain base ws.size) st ↔
      InD (AArch64Canonical.dom base ws) st ∨ (st.pc = callAddress base ws.size ∧ st.status = .Running) := by
  have same : (st.pc - callAddress base ws.size).toNat < 1 ↔ st.pc = callAddress base ws.size := by
    constructor
    · intro h
      have zero : (st.pc - callAddress base ws.size).toNat = 0 := by omega
      have bits : st.pc - callAddress base ws.size = 0 := BitVec.eq_of_toNat_eq zero
      bv_omega
    · intro h
      simp [h]
  simp only [InD, callDomain, AArch64Canonical.dom, Machine.Dom.mem, List.any_cons, List.any_nil,
    Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, same]
  exact ⟨fun ⟨loc, live⟩ => loc.elim (fun h => .inl ⟨h, live⟩) (fun h => .inr ⟨h, live⟩),
    fun h => h.elim (fun ⟨loc, live⟩ => ⟨.inl loc, live⟩) (fun ⟨loc, live⟩ => ⟨.inr loc, live⟩)⟩

private theorem prefixFetch {base pc : Word} {ws : Array (BitVec 32)} {delta : BitVec 28}
    (inside : (AArch64Canonical.dom base ws).mem pc) :
    (⟨base, ws⟩ : Code).fetch pc = (callImage base ws delta).fetch pc := by
  simp only [AArch64Canonical.dom, Machine.Dom.mem, List.any_cons, List.any_nil, Bool.or_false,
    decide_eq_true_eq] at inside
  unfold Code.fetch callImage
  dsimp only
  split
  · rw [Array.getElem?_push, ite_eq_right (by omega)]
  · rfl

private theorem terminalFetch {base : Word} {ws : Array (BitVec 32)} {delta : BitVec 28}
    (fit : ws.size * 4 < 2^64) :
    (callImage base ws delta).fetch (callAddress base ws.size) =
      some (patchWord .a64Call26 0x94000000 (delta.signExtend 64)) := by
  simp [Code.fetch, callImage, callOffset fit]

/-- Apply a checked code-prefix proof to whole runs ending at a relocated call. -/
theorem placedTerminal {base target : Word} {left right : Array (BitVec 32)} {delta : BitVec 28}
    {o : Rel.Obs} {s l r : Arm64.State}
    (size : left.size = right.size) (fit : left.size * 4 < 2^64)
    (outsideTarget : ¬ (callDomain base left.size).mem target)
    (align : delta &&& 3 = 0) (reaches : callAddress base left.size + delta.signExtend 64 = target)
    (checked : ∀ u v, Rel.Run ⟨base, left⟩ (AArch64Canonical.dom base left) s u →
      Rel.Run ⟨base, right⟩ (AArch64Canonical.dom base right) s v → o.Eq s u v)
    (runL : Rel.Run (callImage base left delta) (callDomain base left.size) s l)
    (runR : Rel.Run (callImage base right delta) (callDomain base left.size) s r) :
    o.Eq s l r := by
  have sameDom : AArch64Canonical.dom base left = AArch64Canonical.dom base right := by
    simp [AArch64Canonical.dom, size]
  have outsideBody : ¬ (AArch64Canonical.dom base left).mem (callAddress base left.size) := by
    simp only [AArch64Canonical.dom, Machine.Dom.mem, List.any_cons, List.any_nil,
      Bool.or_false, decide_eq_true_eq, callOffset fit, Nat.lt_irrefl, not_false_eq_true]
  apply Link.AArch64Call.equivThroughCall (callDomainIn base left) outsideBody outsideTarget
    (fun _ => prefixFetch) (fun _ hp => prefixFetch (sameDom ▸ hp))
    (terminalFetch fit) (by rw [size]; exact terminalFetch (size ▸ fit))
    align reaches _ runL runR
  intro u v leftRun rightRun
  exact checked u v leftRun (sameDom ▸ rightRun)

/-- A checked canonical prefix and its terminal call preserve the input SIMD state and FPSR. -/
theorem terminalPreservesVector {base target : Word} {words : Array (BitVec 32)} {delta : BitVec 28}
    {s result : Arm64.State}
    (checked : AArch64Canonical.checkedWords words = true) (fit : words.size * 4 < 2^64)
    (outsideTarget : ¬ (callDomain base words.size).mem target)
    (align : delta &&& 3 = 0)
    (reaches : callAddress base words.size + delta.signExtend 64 = target)
    (run : Rel.Run (callImage base words delta) (callDomain base words.size) s result) :
    result.vregs = s.vregs ∧ result.fpsr = s.fpsr := by
  have outsideBody : ¬ (AArch64Canonical.dom base words).mem (callAddress base words.size) := by
    simp only [AArch64Canonical.dom, Machine.Dom.mem, List.any_cons, List.any_nil,
      Bool.or_false, decide_eq_true_eq, callOffset fit, Nat.lt_irrefl, not_false_eq_true]
  obtain ⟨middle, prefixRun, endState⟩ := Link.AArch64Call.splitCallRun
    (callDomainIn base words) outsideBody outsideTarget (fun _ => prefixFetch)
    (terminalFetch fit) align reaches run
  have inherited := AArch64Canonical.runPreservesVector checked prefixRun
  rw [endState]
  split <;> exact inherited

end NoCompiler.Deployment.Binding.AArch64Call
