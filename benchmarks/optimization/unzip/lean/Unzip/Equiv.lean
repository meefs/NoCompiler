import Unzip.Stepper
import Unzip.Norm
import Unzip.Glue
import Unzip.Zone
import NoCompiler.ISA.Arm.Flags
import NoCompiler.ISA.AArch64.Rel.Spec

/-!
# The patched crc32 refines the original's (the loop region)

A cut-point simulation (`Core.RelSim`) between the original's region after `get_crc_table`
(`codeL`, from `0x21cb30` to the end of the function) and the patched one (`codeR`), at five
pairs of cut points (entry, 8-byte loop head, tail test, byte loop head, done). Related states
agree everywhere except the pc, x9 and x10. Each pair of segments is walked one instruction at a
time (`Unzip.Seg`), the table lookups being `crcByte` (`Unzip.Glue.byte_step`, from `TableOk`)
and the `crc32x`/`crc32b` instructions `crcBytes`/`crcByte` (`NoCompiler.Crc.Arm64`).
-/
namespace NoCompiler.Unzip.Code

open NoCompiler NoCompiler.Unzip Arm64 NoCompiler.Crc

/-- The original's region: `0x21cb30` (after `bl get_crc_table`) to the end (`ret`), 62 words. -/
def DL : Dom := [(0x21cb30#64, 0xf8)]
/-- The patched region: the same entry to its `ret`, 18 words. -/
def DR : Dom := [(0x21cb30#64, 0x48)]

def cutsL : List Word := [0x21cb30#64, 0x21cb3c#64, 0x21cbf4#64, 0x21cbf8#64, 0x21cc14#64]
def cutsR : List Word := [0x21cb30#64, 0x21cb3c#64, 0x21cb50#64, 0x21cb54#64, 0x21cb64#64]

/-- Inside a segment: in the region, not a cut point. -/
def IL (p : Word) : Prop := DL.mem p ∧ p ∉ cutsL
def IR (p : Word) : Prop := DR.mem p ∧ p ∉ cutsR
instance : DecidablePred IL := fun p => by unfold IL; infer_instance
instance : DecidablePred IR := fun p => by unfold IR; infer_instance

/-- The return address the epilogue reloads (saved by the prologue at `sp + 8`) is outside both
    regions: the caller's code. -/
def RetOk (s : Arm64.State) : Prop :=
  ¬ DL.mem (s.mem.read64 (s.sp + 8#64)) ∧ ¬ DR.mem (s.mem.read64 (s.sp + 8#64))

/-- The entry facts kept along the loops (the base state of every cut point). -/
structure Base (b : Arm64.State) : Prop where
  live : b.status = .Running
  table : TableOk b.mem (rg b 0#5)
  ret : RetOk b

/-- A pair of cut points `pL`, `pR`: the left state is `b`, the right one `b` with memory `m`,
    equal to `b`'s outside the zone `Z` (`MemZ`); both with the same flags and x8, x19, x20. The
    frame (48 bytes from sp) and the buffer left to read (x19 bytes from x20, at least `k`) miss
    `Z`. The return address satisfies `Rt`. With `Z` empty, `m` is `b`'s memory. -/
def Cut (Z Rt : Word → Prop) (k : Nat) (pL pR : Word) (l r : Arm64.State) : Prop :=
  ∃ b m fl x8 x9 x10 x19 x20 a c, l = St b pL fl x8 x9 x10 x19 x20 ∧
    r = St { b with mem := m } pR fl x8 a c x19 x20 ∧ Base b ∧ MemZ Z b.mem m ∧
    Off Z b.sp 48 ∧ Off Z x20 x19.toNat ∧ k ≤ x19.toNat ∧ Rt (b.mem.read64 (b.sp + 8#64))

/-- After the return: the states agree except x9, x10 and the bytes of `Z`, at a pc outside both
    regions, satisfying `Rt`. -/
def Exit (Z Rt : Word → Prop) (l r : Arm64.State) : Prop :=
  l.pc = r.pc ∧ l.status = r.status ∧ l.sp = r.sp ∧ (∀ a, ¬ Z a → l.mem.read8 a = r.mem.read8 a) ∧
    (∀ j, j ≠ 9#5 → j ≠ 10#5 → rg l j = rg r j) ∧ l.pstate = r.pstate ∧
    (NoCompiler.ISA.AArch64.Lowering.view l).aux = (NoCompiler.ISA.AArch64.Lowering.view r).aux ∧ ¬ DL.mem l.pc ∧ ¬ DR.mem l.pc ∧ Rt l.pc

def Inv (Z Rt : Word → Prop) (l r : Arm64.State) : Prop :=
  Cut Z Rt 0 0x21cb30#64 0x21cb30#64 l r ∨ Cut Z Rt 8 0x21cb3c#64 0x21cb3c#64 l r ∨
    Cut Z Rt 0 0x21cbf4#64 0x21cb50#64 l r ∨ Cut Z Rt 1 0x21cbf8#64 0x21cb54#64 l r ∨
    Cut Z Rt 0 0x21cc14#64 0x21cb64#64 l r ∨ Exit Z Rt l r

variable {Z Rt : Word → Prop}

/-! ## Loop bounds and the zone -/

theorem subsFl_c (x y : BitVec 64) : (subsFl x y).c = decide (y.toNat ≤ x.toNat) := by
  unfold subsFl; rw [NoCompiler.ISA.Arm.awc64]; exact NoCompiler.ISA.Arm.sub_c 64 x y

theorem subsFl_z (x y : BitVec 64) : (subsFl x y).z = decide (x = y) := by
  unfold subsFl; rw [NoCompiler.ISA.Arm.awc64]; exact NoCompiler.ISA.Arm.sub_z 64 x y

theorem cc8 {x : BitVec 64}
    (h : ConditionHolds .CC (subsFl x (BitVec.setWidth 64 (8#12 : BitVec 12))) = false) :
    8 ≤ x.toNat := by
  simp only [ConditionHolds, subsFl_c, Bool.not_eq_false', decide_eq_true_eq] at h
  simpa using h

theorem hi7 {x : BitVec 64}
    (h : ConditionHolds .HI (subsFl x (BitVec.setWidth 64 (7#12 : BitVec 12))) = true) :
    8 ≤ x.toNat := by
  simp only [ConditionHolds, subsFl_c, subsFl_z, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨h1, h2⟩ := h
  have : x.toNat ≠ 7 := fun e => h2 (BitVec.eq_of_toNat_eq (by simpa using e))
  simp at h1; omega

theorem ne1 {x : BitVec 64}
    (h : ConditionHolds .NE (subsFl x (BitVec.setWidth 64 (1#12 : BitVec 12))) = true) :
    1 ≤ (x - BitVec.setWidth 64 (1#12 : BitVec 12)).toNat := by
  simp only [ConditionHolds, subsFl_z, Bool.not_eq_true', decide_eq_false_iff_not] at h
  have : x.toNat ≠ 1 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
  simp only [BitVec.reduceSetWidth, BitVec.toNat_sub]
  have := x.isLt
  rcases Nat.lt_or_ge x.toNat 1 with h0 | h0
  · have : x.toNat = 0 := by omega
    rw [this]; simp
  · rw [show 2 ^ 64 - (1#64).toNat + x.toNat = (x.toNat - 1) + 2 ^ 64 by simp; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

theorem ne0 {x : BitVec 64} (h : ¬ x = 0#64) : 1 ≤ x.toNat := by
  have : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
  omega

/-- `d` bytes of the buffer consumed: the rest still misses the zone. -/
theorem Off.step {x19 x20 : Word} {d : Nat} (hz : Off Z x20 x19.toNat) (hd : d ≤ x19.toNat) :
    Off Z (x20 + BitVec.ofNat 64 d) (x19 - BitVec.ofNat 64 d).toNat := by
  have hlt := x19.isLt
  have e : (x19 - BitVec.ofNat 64 d).toNat = x19.toNat - d := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
      show 2 ^ 64 - d + x19.toNat = (x19.toNat - d) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  rw [e]; exact hz.shift d hd

/-- 8 bytes of the frame at offset `k`. -/
theorem frame8 {sp : Word} (hf : Off Z sp 48) (k : Nat) (hk : k + 8 ≤ 48) :
    Off Z (sp + BitVec.ofNat 64 k) 8 := (hf.shift k (by omega)).mono (by omega)

@[simp] theorem with_mem (b : Arm64.State) (m : Memory) :
    ({ b with mem := m } : Arm64.State).mem = m := rfl

abbrev SL := NoCompiler.ISA.AArch64.Step codeL (Machine.Perm.top 64)
abbrev SR := NoCompiler.ISA.AArch64.Step codeR (Machine.Perm.top 64)

/-- What a segment proof shows. -/
def SegOk (Z Rt : Word → Prop) (l r : Arm64.State) : Prop :=
  ∀ l', Core.Run SL (Seg l IL) l l' → ∃ r', Core.Run SR (Seg r IR) r r' ∧ Inv Z Rt l' r'

section
variable {l : Arm64.State} {b : Arm64.State} {pc : Word} {fl : PState} {x8 x9 x10 x19 x20 : Word}
theorem inL (hI : IL pc) (hs : b.status = .Running) : Seg l IL (St b pc fl x8 x9 x10 x19 x20) :=
  Seg.inner hI hs
theorem inR (hI : IR pc) (hs : b.status = .Running) : Seg l IR (St b pc fl x8 x9 x10 x19 x20) :=
  Seg.inner hI hs
theorem outL (hI : ¬ IL pc) : ¬ IL (St b pc fl x8 x9 x10 x19 x20).pc := hI
theorem outR (hI : ¬ IR pc) : ¬ IR (St b pc fl x8 x9 x10 x19 x20).pc := hI
end

/-! ## Segment E: `cmp x19, #8; mvn w8, w21; b.lo T` against `mvn; cmp; b.lo T` -/

theorem innerD {l s : Arm64.State} (p : Word) (hp : s.pc = p) (hI : IL p)
    (hs : s.status = .Running) : Seg l IL s := Seg.inner (hp ▸ hI) hs
theorem innerDR {l s : Arm64.State} (p : Word) (hp : s.pc = p) (hI : IR p)
    (hs : s.status = .Running) : Seg l IR s := Seg.inner (hp ▸ hI) hs

/-- Normalize states to `St`. -/
macro "nrm" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [St_advancePC, St_setFl, St_setPC, St_setR8, St_setR9, St_setR10, St_setR19,
    St_setR20, St_rg8, St_rg9, St_rg10, St_rg19, St_rg20, St_rg0, St_rg21, St_mem, St_pstate,
    St_sp, BitVec.reduceAdd, BitVec.reduceSetWidth] $[$loc]?)

theorem seg_E {l r : Arm64.State} (h : Cut Z Rt 0 0x21cb30#64 0x21cb30#64 l r) : SegOk Z Rt l r := by
  obtain ⟨b, m, fl, x8, x9, x10, x19, x20, a, c, rfl, rfl, hb, hm, hf, hz, hk, hrt⟩ := h
  intro l' run
  have hs := hb.live
  have w := walk run Seg.start (sL9 _ rfl hs)
  simp only [St_advancePC, St_setFl, St_rg19, BitVec.reduceAdd] at w
  have w := walk w (inL (by decide) hs) (sL10 _ rfl hs)
  simp only [St_advancePC, St_setR8, St_rg21, BitVec.reduceAdd] at w
  refine fwd Seg.start (sR9 _ rfl hs) ?_
  simp only [St_advancePC, St_setR8, St_rg21, BitVec.reduceAdd]
  refine fwd (inR (by decide) hs) (sR10 _ rfl hs) ?_
  simp only [St_advancePC, St_setFl, St_rg19, BitVec.reduceAdd]
  rcases walk_ite w (inL (by decide) hs) (sL11 _ rfl hs) with ⟨hc, w⟩ | ⟨hc, w⟩
  · simp only [St_setPC, St_pstate] at w hc
    have e := walk_end w (outL (by decide)) (fun h => by have := (St_inj h).1; simp at this)
    subst e
    refine fwd_pos (by simpa using hc) (inR (by decide) hs) (sR11 _ rfl hs) ?_
    simp only [St_setPC]
    refine fwd_end (outR (by decide)) (fun h => by have := (St_inj h).1; simp at this) ?_
    exact .inr (.inr (.inl ⟨b, m, _, _, _, _, _, _, _, _, rfl, rfl, hb, hm, hf, hz, Nat.zero_le _, hrt⟩))
  · simp only [St_advancePC, St_pstate, BitVec.reduceAdd] at w hc
    have e := walk_end w (outL (by decide)) (fun h => by have := (St_inj h).1; simp at this)
    subst e
    refine fwd_neg (by simpa using hc) (inR (by decide) hs) (sR11 _ rfl hs) ?_
    simp only [St_advancePC, BitVec.reduceAdd]
    refine fwd_end (outR (by decide)) (fun h => by have := (St_inj h).1; simp at this) ?_
    exact .inr (.inl ⟨b, m, _, _, _, _, _, _, _, _, rfl, rfl, hb, hm, hf, hz, cc8 (by simpa using hc), hrt⟩)

theorem seg_H8 {l r : Arm64.State} (h : Cut Z Rt 8 0x21cb3c#64 0x21cb3c#64 l r) : SegOk Z Rt l r := by
  obtain ⟨b, m, fl, x8, x9, x10, x19, x20, a, c, rfl, rfl, hb, hm, hf, hz, hk, hrt⟩ := h
  intro l' run
  have hs := hb.live
  have tb := hb.table
  obtain ⟨hr0, w⟩ := walk_if run Seg.start (sL12 _ rfl hs)
  nrm at w hr0
  have w := walk w (inL (by decide) hs) (sL13 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL14 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL15 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL16 _ rfl hs)
  nrm at w
  obtain ⟨-, w⟩ := walk_if w (inL (by decide) hs) (sL17 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL18 _ rfl hs)
  nrm at w
  simp only [byte_step tb] at w
  obtain ⟨hr1, w⟩ := walk_if w (inL (by decide) hs) (sL19 _ rfl hs)
  nrm at w hr1
  have w := walk w (inL (by decide) hs) (sL20 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL21 _ rfl hs)
  nrm at w
  obtain ⟨-, w⟩ := walk_if w (inL (by decide) hs) (sL22 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL23 _ rfl hs)
  nrm at w
  simp only [byte_step tb] at w
  obtain ⟨hr2, w⟩ := walk_if w (inL (by decide) hs) (sL24 _ rfl hs)
  nrm at w hr2
  have w := walk w (inL (by decide) hs) (sL25 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL26 _ rfl hs)
  nrm at w
  obtain ⟨-, w⟩ := walk_if w (inL (by decide) hs) (sL27 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL28 _ rfl hs)
  nrm at w
  simp only [byte_step tb] at w
  obtain ⟨hr3, w⟩ := walk_if w (inL (by decide) hs) (sL29 _ rfl hs)
  nrm at w hr3
  have w := walk w (inL (by decide) hs) (sL30 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL31 _ rfl hs)
  nrm at w
  obtain ⟨-, w⟩ := walk_if w (inL (by decide) hs) (sL32 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL33 _ rfl hs)
  nrm at w
  simp only [byte_step tb] at w
  obtain ⟨hr4, w⟩ := walk_if w (inL (by decide) hs) (sL34 _ rfl hs)
  nrm at w hr4
  have w := walk w (inL (by decide) hs) (sL35 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL36 _ rfl hs)
  nrm at w
  obtain ⟨-, w⟩ := walk_if w (inL (by decide) hs) (sL37 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL38 _ rfl hs)
  nrm at w
  simp only [byte_step tb] at w
  obtain ⟨hr5, w⟩ := walk_if w (inL (by decide) hs) (sL39 _ rfl hs)
  nrm at w hr5
  have w := walk w (inL (by decide) hs) (sL40 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL41 _ rfl hs)
  nrm at w
  obtain ⟨-, w⟩ := walk_if w (inL (by decide) hs) (sL42 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL43 _ rfl hs)
  nrm at w
  simp only [byte_step tb] at w
  obtain ⟨hr6, w⟩ := walk_if w (inL (by decide) hs) (sL44 _ rfl hs)
  nrm at w hr6
  have w := walk w (inL (by decide) hs) (sL45 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL46 _ rfl hs)
  nrm at w
  obtain ⟨-, w⟩ := walk_if w (inL (by decide) hs) (sL47 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL48 _ rfl hs)
  nrm at w
  simp only [byte_step tb] at w
  obtain ⟨hr7, w⟩ := walk_if w (inL (by decide) hs) (sL49 _ rfl hs)
  nrm at w hr7
  have w := walk w (inL (by decide) hs) (sL50 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL51 _ rfl hs)
  nrm at w
  obtain ⟨-, w⟩ := walk_if w (inL (by decide) hs) (sL52 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL53 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL54 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL55 _ rfl hs)
  nrm at w
  simp only [byte_step tb] at w
  have hr8 := canRead8 hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7
  refine fwd_if (by simpa [hm.canRead] using hr8) Seg.start (sR12 _ rfl hs) ?_
  nrm
  simp only [hm.read64 (hz.mono hk)]
  refine fwd (inR (by decide) hs) (sR13 _ rfl hs) ?_
  nrm
  refine fwd (inR (by decide) hs) (sR14 _ rfl hs) ?_
  nrm
  refine fwd (inR (by decide) hs) (sR15 _ rfl hs) ?_
  nrm
  simp only [sw_sw, BitVec.add_zero] at w
  simp only [crc32x_eq, read64_bytes, crcBytes, List.foldl_cons, List.foldl_nil]
  rcases walk_ite w (inL (by decide) hs) (sL56 _ rfl hs) with ⟨hc, w⟩ | ⟨hc, w⟩
  · nrm at w hc
    have e := walk_end w (outL (by decide))
      (fun h => by have := (St_inj h).2.2.2.2.2.2; simp at this)
    subst e
    refine fwd_pos (by simpa using hc) (inR (by decide) hs) (sR16 _ rfl hs) ?_
    nrm
    refine fwd_end (outR (by decide))
      (fun h => by have := (St_inj h).2.2.2.2.2.2; simp at this) ?_
    exact .inr (.inl ⟨b, m, _, _, _, _, _, _, _, _, rfl, rfl, hb, hm, hf, Off.step hz hk, hi7 (by simpa using hc), hrt⟩)
  · nrm at w hc
    have w := walk w (inL (by decide) hs) (sL57 _ rfl hs)
    nrm at w
    have e := walk_end w (outL (by decide)) (fun h => by have := (St_inj h).1; simp at this)
    subst e
    refine fwd_neg (by simpa using hc) (inR (by decide) hs) (sR16 _ rfl hs) ?_
    nrm
    refine fwd_end (outR (by decide)) (fun h => by have := (St_inj h).1; simp at this) ?_
    exact .inr (.inr (.inl ⟨b, m, _, _, _, _, _, _, _, _, rfl, rfl, hb, hm, hf, Off.step hz hk, Nat.zero_le _, hrt⟩))

/-! ## Segment T: `cbz x19, D` on both sides -/

theorem seg_T {l r : Arm64.State} (h : Cut Z Rt 0 0x21cbf4#64 0x21cb50#64 l r) : SegOk Z Rt l r := by
  obtain ⟨b, m, fl, x8, x9, x10, x19, x20, a, c, rfl, rfl, hb, hm, hf, hz, hk, hrt⟩ := h
  intro l' run
  have hs := hb.live
  rcases walk_ite run Seg.start (sL58 _ rfl hs) with ⟨hc, w⟩ | ⟨hc, w⟩
  · nrm at w hc
    have e := walk_end w (outL (by decide)) (fun h => by have := (St_inj h).1; simp at this)
    subst e
    refine fwd_pos (by simpa using hc) Seg.start (sR17 _ rfl hs) ?_
    nrm
    refine fwd_end (outR (by decide)) (fun h => by have := (St_inj h).1; simp at this) ?_
    exact .inr (.inr (.inr (.inr (.inl ⟨b, m, _, _, _, _, _, _, _, _, rfl, rfl, hb, hm, hf, hz, Nat.zero_le _, hrt⟩))))
  · nrm at w hc
    have e := walk_end w (outL (by decide)) (fun h => by have := (St_inj h).1; simp at this)
    subst e
    refine fwd_neg (by simpa using hc) Seg.start (sR17 _ rfl hs) ?_
    nrm
    refine fwd_end (outR (by decide)) (fun h => by have := (St_inj h).1; simp at this) ?_
    exact .inr (.inr (.inr (.inl ⟨b, m, _, _, _, _, _, _, _, _, rfl, rfl, hb, hm, hf, hz, ne0 (by simpa using hc), hrt⟩)))

/-! ## Segment H1: one byte through the table against one `crc32b` -/

theorem seg_H1 {l r : Arm64.State} (h : Cut Z Rt 1 0x21cbf8#64 0x21cb54#64 l r) : SegOk Z Rt l r := by
  obtain ⟨b, m, fl, x8, x9, x10, x19, x20, a, c, rfl, rfl, hb, hm, hf, hz, hk, hrt⟩ := h
  intro l' run
  have hs := hb.live
  have tb := hb.table
  obtain ⟨hr, w⟩ := walk_if run Seg.start (sL59 _ rfl hs)
  nrm at w hr
  have w := walk w (inL (by decide) hs) (sL60 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL61 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL62 _ rfl hs)
  nrm at w
  obtain ⟨-, w⟩ := walk_if w (inL (by decide) hs) (sL63 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL64 _ rfl hs)
  nrm at w
  simp only [byte_step tb] at w
  refine fwd_if (by simpa [hm.canRead] using hr) Seg.start (sR18 _ rfl hs) ?_
  nrm
  simp only [with_mem, hm.read8 (by simpa using hz 0 (by omega))]
  refine fwd (inR (by decide) hs) (sR19 _ rfl hs) ?_
  nrm
  refine fwd (inR (by decide) hs) (sR20 _ rfl hs) ?_
  nrm
  simp only [crc32b_eq, sw_sw8]
  rcases walk_ite w (inL (by decide) hs) (sL65 _ rfl hs) with ⟨hc, w⟩ | ⟨hc, w⟩
  · nrm at w hc
    have e := walk_end w (outL (by decide))
      (fun h => by have := (St_inj h).2.2.2.2.2.2; simp at this)
    subst e
    refine fwd_pos (by simpa using hc) (inR (by decide) hs) (sR21 _ rfl hs) ?_
    nrm
    refine fwd_end (outR (by decide))
      (fun h => by have := (St_inj h).2.2.2.2.2.2; simp at this) ?_
    exact .inr (.inr (.inr (.inl ⟨b, m, _, _, _, _, _, _, _, _, rfl, rfl, hb, hm, hf, Off.step hz hk, ne1 (by simpa using hc), hrt⟩)))
  · nrm at w hc
    have e := walk_end w (outL (by decide)) (fun h => by have := (St_inj h).1; simp at this)
    subst e
    refine fwd_neg (by simpa using hc) (inR (by decide) hs) (sR21 _ rfl hs) ?_
    nrm
    refine fwd_end (outR (by decide)) (fun h => by have := (St_inj h).1; simp at this) ?_
    exact .inr (.inr (.inr (.inr (.inl ⟨b, m, _, _, _, _, _, _, _, _, rfl, rfl, hb, hm, hf, Off.step hz hk, Nat.zero_le _, hrt⟩))))

/-- The rest of the state, as the lowered view keeps it (`aux`). -/
abbrev auxOf (s : Arm64.State) : Arm64.State := (NoCompiler.ISA.AArch64.Lowering.view s).aux

section
variable (s : Arm64.State) (i : BitVec 5) (v p : Word) (q : PState)
@[simp] theorem auxOf_setR : auxOf (setR s i v) = auxOf s := rfl
@[simp] theorem auxOf_setFl : auxOf (setFl s q) = auxOf s := rfl
@[simp] theorem auxOf_advancePC : auxOf s.advancePC = auxOf s := rfl
@[simp] theorem auxOf_setPC : auxOf (s.setPC p) = auxOf s := rfl
@[simp] theorem auxOf_sp : auxOf ({ s with sp := v } : Arm64.State) = auxOf s := rfl
end

theorem auxOf_mem {b : Arm64.State} {m : Memory} (h : NoCompiler.ISA.AArch64.Lowering.eraseBytes m = NoCompiler.ISA.AArch64.Lowering.eraseBytes b.mem) :
    auxOf ({ b with mem := m } : Arm64.State) = auxOf b := by
  simp only [auxOf, NoCompiler.ISA.AArch64.Lowering.view, with_mem, h]

/-! ## Segment D: the same epilogue on both sides (`mvn w0, w8`, reload, `ret`) -/

theorem seg_D {l r : Arm64.State} (h : Cut Z Rt 0 0x21cc14#64 0x21cb64#64 l r) : SegOk Z Rt l r := by
  obtain ⟨b, m, fl, x8, x9, x10, x19, x20, a, c, rfl, rfl, hb, hm, hf, hz, hk, hrt⟩ := h
  intro l' run
  have hs := hb.live
  have w := walk run Seg.start (sL66 _ rfl hs)
  obtain ⟨h1, h2, w⟩ := walk_if2 w (innerD 0x21cc18#64 (by simp) (by decide) hs)
    (sL67 _ (by simp) hs)
  obtain ⟨h3, h4, w⟩ := walk_if2 w (innerD 0x21cc1c#64 (by simp) (by decide) hs)
    (sL68 _ (by simp) hs)
  obtain ⟨h5, h6, w⟩ := walk_if2 w (innerD 0x21cc20#64 (by simp) (by decide) hs)
    (sL69 _ (by simp) hs)
  have w := walk w (innerD 0x21cc24#64 (by simp) (by decide) hs) (sL70 _ (by simp) hs)
  simp only [Arm64.State.spAligned, setR_sp, advancePC_sp, St_sp, setR_mem, advancePC_mem,
    St_mem] at h1 h2 h3 h4 h5 h6
  have hret := hb.ret
  have e0 : m.read64 b.sp = b.mem.read64 b.sp := hm.read64 (by simpa using frame8 hf 0 (by omega))
  have e8 : m.read64 (b.sp + 8#64) = b.mem.read64 (b.sp + 8#64) := hm.read64 (frame8 hf 8 (by omega))
  have e16 : m.read64 (b.sp + 16#64) = b.mem.read64 (b.sp + 16#64) :=
    hm.read64 (frame8 hf 16 (by omega))
  have e32 : m.read64 (b.sp + 32#64) = b.mem.read64 (b.sp + 32#64) :=
    hm.read64 (frame8 hf 32 (by omega))
  have e40 : m.read64 (b.sp + 32#64 + 8#64) = b.mem.read64 (b.sp + 32#64 + 8#64) := by
    rw [BitVec.add_assoc]; exact hm.read64 (frame8 hf 40 (by omega))
  have e := walk_end w (fun h => hret.1 (by simpa [rg] using h.1))
    (fun h => hret.1 (by have := congrArg (·.pc) h; simp [rg] at this; rw [this]; decide))
  subst e
  refine fwd Seg.start (sR22 _ rfl hs) ?_
  refine fwd_if2 (by simpa [Arm64.State.spAligned] using h1) (by simpa [hm.canRead] using h2)
    (innerDR 0x21cb68#64 (by simp) (by decide) hs) (sR23 _ (by simp) hs) ?_
  refine fwd_if2 (by simpa [Arm64.State.spAligned] using h3) (by simpa [hm.canRead] using h4)
    (innerDR 0x21cb6c#64 (by simp) (by decide) hs) (sR24 _ (by simp) hs) ?_
  refine fwd_if2 (by simpa [Arm64.State.spAligned] using h5) (by simpa [hm.canRead] using h6)
    (innerDR 0x21cb70#64 (by simp) (by decide) hs) (sR25 _ (by simp) hs) ?_
  refine fwd (innerDR 0x21cb74#64 (by simp) (by decide) hs) (sR26 _ (by simp) hs) ?_
  refine fwd_end (fun h => hret.2 (by simpa [rg, e8] using h.1))
    (fun h => hret.2 (by have := congrArg (·.pc) h; simp [rg, e8] at this; rw [this]; decide)) ?_
  refine .inr (.inr (.inr (.inr (.inr ⟨by simp [rg, e8], by simp, by simp, ?_, ?_, by simp, ?_, ?_, ?_,
    by simpa [rg] using hrt⟩))))
  · intro x hx
    simp [St, setR, (hm.bytes x hx).symm]
  · intro j h9 h10
    simp [St, rg, h9, h10, e0, e8, e16, e32, e40]
  · show auxOf _ = auxOf _
    simp only [St, auxOf_setR, auxOf_setFl, auxOf_advancePC, auxOf_setPC, auxOf_sp,
      auxOf_mem hm.perms]
  · simpa [rg] using hret.1
  · simpa [rg] using hret.2

/-! ## The simulation -/

/-- What is compared at the end: `w0` (the CRC), the callee-saved registers, all of memory. -/
def obs : NoCompiler.ISA.AArch64.Rel.Obs := ⟨[0], 0⟩

theorem cut_in {k : Nat} {pL pR : Word} {l r : Arm64.State} (hL : DL.mem pL) (hR : DR.mem pR)
    (h : Cut Z Rt k pL pR l r) : NoCompiler.ISA.AArch64.InD DL l ∧ NoCompiler.ISA.AArch64.InD DR r := by
  obtain ⟨b, m, fl, x8, x9, x10, x19, x20, a, c, rfl, rfl, hb, -⟩ := h
  exact ⟨⟨hL, hb.live⟩, ⟨hR, hb.live⟩⟩

theorem cut_seg {k : Nat} {pL pR : Word} {l r : Arm64.State} (hL : DL.mem pL) (hR : DR.mem pR)
    (h : Cut Z Rt k pL pR l r) (sg : SegOk Z Rt l r) :
    ∃ DL' DR' : Arm64.State → Prop, DL' l ∧ (∀ u, DL' u → NoCompiler.ISA.AArch64.InD DL u) ∧
      (∀ u, DR' u → NoCompiler.ISA.AArch64.InD DR u) ∧
      ∀ l', Core.Run SL DL' l l' → ∃ r', Core.Run SR DR' r r' ∧ Inv Z Rt l' r' := by
  have hin := cut_in hL hR h
  refine ⟨Seg l IL, Seg r IR, Seg.start, ?_, ?_, sg⟩
  · rintro u (rfl | ⟨hI, hs⟩)
    · exact hin.1
    · exact ⟨hI.1, hs⟩
  · rintro u (rfl | ⟨hI, hs⟩)
    · exact hin.2
    · exact ⟨hI.1, hs⟩

theorem exit_obs (s0 : Arm64.State) {l r : Arm64.State} (h : Exit (fun _ => False) Rt l r) :
    obs.Eq s0 l r := by
  obtain ⟨hpc, hst, hsp, hm, hr, -, -, -, -, -⟩ := h
  refine ⟨hpc, hst, ?_, fun x _ => by simp [NoCompiler.ISA.AArch64.mem, hm x not_false]⟩
  intro x hx
  simp only [obs, NoCompiler.ISA.AArch64.preservedRegs, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold NoCompiler.ISA.AArch64.reg; simp only [Arm64.RegFile.read]; split <;> first | exact hsp | (apply hr <;> decide))

/-- **The cut-point simulation**, for any zone `Z`: from related cut points, every finished run
    of the original's region is matched by the patched one's, the two ends related by `Exit Z`. -/
theorem relSimZ (Z Rt : Word → Prop) :
    Core.RelSim SL SR (NoCompiler.ISA.AArch64.InD DL) (NoCompiler.ISA.AArch64.InD DR) (Inv Z Rt) (Exit Z Rt) where
  dom := by
    intro l r h
    rcases h with h | h | h | h | h | ⟨hpc, -, -, -, -, -, -, hL, hR, -⟩
    all_goals first
      | (have := cut_in (by decide) (by decide) h; exact iff_of_true this.1 this.2)
      | exact iff_of_false (fun h => hL h.1) (fun h => hR (hpc ▸ h.1))
  final := by
    intro l r h hl
    rcases h with h | h | h | h | h | h
    all_goals first
      | exact absurd (cut_in (by decide) (by decide) h).1 hl
      | exact h
  seg := by
    intro l r h hl
    rcases h with h | h | h | h | h | h
    · exact cut_seg (by decide) (by decide) h (seg_E h)
    · exact cut_seg (by decide) (by decide) h (seg_H8 h)
    · exact cut_seg (by decide) (by decide) h (seg_T h)
    · exact cut_seg (by decide) (by decide) h (seg_H1 h)
    · exact cut_seg (by decide) (by decide) h (seg_D h)
    · exact absurd hl (fun h' => h.2.2.2.2.2.2.2.1 h'.1)

theorem relSim (s0 : Arm64.State) :
    Core.RelSim SL SR (NoCompiler.ISA.AArch64.InD DL) (NoCompiler.ISA.AArch64.InD DR) (Inv (fun _ => False) (fun _ => True))
      (fun l r => obs.Eq s0 l r) where
  dom := (relSimZ _ _).dom
  final := fun l r h hl => exit_obs s0 ((relSimZ _ _).final l r h hl)
  seg := (relSimZ _ _).seg

/-! ## The patched region is deterministic (no `svc` in it) -/

theorem noSvcR : ∀ d, d < 72 →
    NoCompiler.ISA.AArch64.instrAt codeR (0x21cb30#64 + BitVec.ofNat 64 d) ≠ some (.system false 0#16) := by
  decide +kernel

theorem noSvcR' {p : Word} (h : DR.mem p) : NoCompiler.ISA.AArch64.instrAt codeR p ≠ some (.system false 0#16) := by
  have hd : (p - 0x21cb30#64).toNat < 72 := by simpa [DR, Machine.Dom.mem] using h
  have := noSvcR _ hd
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

theorem detR : Core.Det SR (NoCompiler.ISA.AArch64.InD DR) := by
  intro s a b ⟨hd, _⟩ ha hb
  have nosvc := noSvcR' hd
  cases ha with
  | exec _ hi _ _ =>
    cases hb with
    | exec _ hi' _ _ => rw [hi] at hi'; cases hi'; rfl
    | ext _ he _ _ => rw [NoCompiler.ISA.AArch64.extAt_none_of_instrAt hi] at he; cases he
    | svc _ hi' _ _ => exact absurd hi' nosvc
  | ext _ he _ _ =>
    cases hb with
    | exec _ hi _ _ => rw [NoCompiler.ISA.AArch64.extAt_none_of_instrAt hi] at he; cases he
    | ext _ he' _ _ => rw [he] at he'; cases he'; rfl
    | svc _ hi _ _ => rw [NoCompiler.ISA.AArch64.extAt_none_of_instrAt hi] at he; cases he
  | svc _ hi _ _ => exact absurd hi nosvc

/-! ## The theorem -/

/-- The entry: the pc after `bl get_crc_table` (x0 the table, x19 the length, x20 the buffer,
    x21 the incoming crc), the table correct, the saved return address outside both regions. -/
def Pre (s : Arm64.State) : Prop :=
  s.pc = 0x21cb30#64 ∧ s.status = .Running ∧ TableOk s.mem (rg s 0#5) ∧ RetOk s

theorem inv_entry {s : Arm64.State} (h : Pre s) : Inv (fun _ => False) (fun _ => True) s s := by
  obtain ⟨hpc, hs, ht, hr⟩ := h
  refine .inl ⟨s, s.mem, s.pstate, rg s 8#5, rg s 9#5, rg s 10#5, rg s 19#5, rg s 20#5, rg s 9#5,
    rg s 10#5, ?_, ?_, ⟨hs, ht, hr⟩, MemZ.refl _ _, fun _ _ h => h, fun _ _ h => h, Nat.zero_le _, trivial⟩ <;>
    rw [← hpc, St_self]

/-- Entry and exit contract for using the checked CRC loop in a larger execution. -/
def regionContract : Core.RegionContract Arm64.State where
  Rin s t := s = t ∧ Pre s
  Rout s _ l r := obs.Eq s l r

theorem crc32_region_contract :
    Core.RegionRefines SL SR (NoCompiler.ISA.AArch64.InD DL)
      (NoCompiler.ISA.AArch64.InD DR) regionContract := by
  have checked : Core.RegionRefines SL SR (NoCompiler.ISA.AArch64.InD DL)
      (NoCompiler.ISA.AArch64.InD DR)
      { Rin := Inv (fun _ => False) (fun _ => True), Rout := fun s _ => obs.Eq s } :=
    (Core.RelSim.regionRefines (fun s _ => relSim s) detR)
  rintro s t ⟨rfl, pre⟩
  exact checked s s (inv_entry pre)

/-- **The patched crc32 loop region is equivalent to the original's**: from any state at the
    region entry satisfying `Pre`, every finished run of the original and every finished run of
    the patched code (each inside its region, until the `ret`) end observably equal: same pc
    (the caller), status, `w0`, callee-saved registers and sp, and all of memory. -/
theorem crc32_region_equiv :
    Core.PartialEquiv SL (NoCompiler.ISA.AArch64.InD DL) SR (NoCompiler.ISA.AArch64.InD DR) (fun s => s) (fun s => s) Pre obs.Eq := by
  intro s sL sR hpre runL runR
  exact (crc32_region_contract s s ⟨rfl, hpre⟩).1 s sL sR trivial runL runR

/-- **Refinement**: from a `Pre` state, if the original's region terminates (every run finishes),
    so does the patched one's, and each of its finished runs matches one of the original's. -/
theorem crc32_region_refines {s : Arm64.State} (h : Pre s) :
    Core.CondTotalRefine SL SR (NoCompiler.ISA.AArch64.InD DL) (NoCompiler.ISA.AArch64.InD DR) (fun l r => obs.Eq s l r) s s :=
  (relSim s).condTotalRefine detR (inv_entry h)

end NoCompiler.Unzip.Code
