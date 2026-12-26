import NoCompiler.ISA.Armv7EM.Rel.Main

/-! Change the bytes of an image independently of the data seen by a typed call.
    The permission check applies to every instruction, including stack accesses. -/
namespace NoCompiler.ISA.Armv7EM.Rel
open NoCompiler.Machine

structure Overlay (P : Perm32) where
  byte : Addr32 → Byte → Byte
  data : ∀ a, P.readable a → ∀ v, byte a v = v

namespace Overlay
variable {P : Perm32} (o : Overlay P)

def patch (m : Addr32 → Byte) : Addr32 → Byte := fun a => o.byte a (m a)
def apply (s : State) : State := s.setMem (o.patch s.mem)

private theorem read {a : Addr32} {n : Nat} (m : Addr32 → Byte) (h : P.canRead a n) :
    readLE (o.patch m) a n = readLE m a n :=
  readLE_congr fun i hi => o.data _ (h i hi) _

private theorem load {a : Addr32} {size : MemWidth} (m : Addr32 → Byte) (sg : Bool)
    (h : P.canRead a size.bytes) :
    loadMemVal (o.patch m) a size sg = loadMemVal m a size sg := by
  cases size <;> cases sg <;> simp only [MemWidth.bytes] at h <;> simp only [loadMemVal, read8, read16, read32] <;> rw [o.read m h]

private theorem write (m : Addr32 → Byte) (a : Addr32) (v n : Nat) (h : P.canWrite a n) :
    writeLE (o.patch m) a v n = o.patch (writeLE m a v n) := by
  induction n generalizing m a v with
  | zero => rfl
  | succ n ih =>
    have rest : P.canWrite (a+1) n := fun i hi => by
      have e : a+1 + BitVec.ofNat 32 i = a + BitVec.ofNat 32 (i+1) := by bv_omega
      rw [e]; exact h _ (by omega)
    funext x
    simp only [writeLE, ih m (a+1) (v/256) rest]
    by_cases hx : x = a
    · have hw := h 0 (by omega)
      simp at hw
      simp [patch, hx, o.data a (Perm.readable_of_writable hw)]
    · simp [patch, hx]

private theorem store (s : State) (m : Addr32 → Byte) (a : Addr32) (rs : List Reg4)
    (h : P.canWrite a (4 * rs.length)) :
    storeRegs (o.patch m) a (o.apply s) rs = o.patch (storeRegs m a s rs) := by
  induction rs generalizing m a with
  | nil => rfl
  | cons r rs ih =>
    have rest : P.canWrite (a+4) (4*rs.length) := fun i hi => by
      have e : a+4 + BitVec.ofNat 32 i = a + BitVec.ofNat 32 (4+i) := by bv_omega
      rw [e]; exact h _ (by simp; omega)
    simp only [storeRegs, o.write m a _ 4 (fun i hi => h i (by simp; omega))]
    exact ih _ _ rest

private theorem set (s : State) (r : Reg4) (v : Word32) :
    (o.apply s).setReg r v = o.apply (s.setReg r v) := by
  unfold State.setReg; split <;> rfl

private theorem reads (s : State) (m : Addr32 → Byte) (a : Addr32) (rs : List Reg4)
    (h : P.canRead a (4 * rs.length)) :
    loadRegs (o.apply s) (o.patch m) a rs =
      (o.apply (loadRegs s m a rs).1, (loadRegs s m a rs).2) := by
  induction rs generalizing s a with
  | nil => rfl
  | cons r rs ih =>
    have rest : P.canRead (a+4#32) (4*rs.length) := fun i hi => by
      have e : a+4#32 + BitVec.ofNat 32 i = a + BitVec.ofNat 32 (4+i) := by bv_omega
      rw [e]; exact h _ (by simp; omega)
    have rd : read32 (o.patch m) a = read32 m a := by
      unfold read32; rw [o.read m (a := a) (n := 4) (fun i hi => h i (by simp; omega))]
    unfold loadRegs
    rw [rd]
    split <;> simp only [o.set]
    all_goals rw [ih _ _ rest]

set_option maxHeartbeats 8000000 in
private theorem runInstr {prof : Profile} {s : State} {i : Instr}
    (ok : InstrOk prof P i s) :
    exec prof i (o.apply s) = (exec prof i s).map o.apply := by
  have pc : (o.apply s).pc = s.pc := rfl
  have mem : (o.apply s).mem = o.patch s.mem := rfl
  have reg : (o.apply s).reg = s.reg := rfl
  have addr : evalAddrMode (o.apply s) = evalAddrMode s := rfl
  have dual : evalDualMode (o.apply s) = evalDualMode s := rfl
  have sk : (o.apply s).inITBlock = s.inITBlock := rfl
  have cur : (o.apply s).currentCond = s.currentCond := rfl
  by_cases en : prof.allowsFeature i.feature = true
  case neg => simp [exec, en]
  by_cases go : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · have illegal : itIllegal i (o.apply s) = itIllegal i s := by cases i <;> rfl
    simp only [exec, en, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pc, sk, cur, illegal,
      show (o.apply s).flagN = s.flagN from rfl, show (o.apply s).flagZ = s.flagZ from rfl,
      show (o.apply s).flagC = s.flagC from rfl, show (o.apply s).flagV = s.flagV from rfl, go]
    split
    · rfl
    · simp [apply, State.setPc, State.setMem, State.advanceIT, State.inITBlock, apply_ite] <;> split <;> simp_all only [not_true_eq_false, false_implies]
  unfold InstrOk access at ok
  simp only [en, Bool.not_true, Bool.false_eq_true, go, ↓reduceIte] at ok
  have illegal : itIllegal i (o.apply s) = itIllegal i s := by cases i <;> rfl
  cases i <;> simp only [exec, en, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pc, sk, cur,
    show (o.apply s).flagN = s.flagN from rfl, show (o.apply s).flagZ = s.flagZ from rfl,
    show (o.apply s).flagC = s.flagC from rfl, show (o.apply s).flagV = s.flagV from rfl, go]
  case' ldr size sg rt rn mode width =>
    simp only [addr, spWriteGuard, mem, o.load s.mem sg (size := size) (a := (evalAddrMode s rn mode).1) ok]
  case' ldrLit size sg rt imm width =>
    simp only [spWriteGuard, mem, pc, o.load s.mem sg (size := size) (a := alignDown4 (s.pc+4#32) + BitVec.ofInt 32 imm) ok]
  case' str size rt rn mode width =>
    simp only [addr, spWriteGuard, mem, reg, o.write s.mem _ _ size.bytes (show P.canWrite (evalAddrMode s rn mode).1 _ from ok)]
  case' ldrd rt rt2 rn mode =>
    let a := (evalDualMode s rn mode).1
    have h : P.canRead a 8 := ok
    have h1 : P.canRead a 4 := fun i hi => h i (by omega)
    have h2 : P.canRead (a+4#32) 4 := fun i hi => by
      rw [show a+4#32+BitVec.ofNat 32 i = a+BitVec.ofNat 32 (4+i) by bv_omega]
      exact h _ (by omega)
    dsimp only [a] at h1 h2
    simp only [dual, mem, read32, o.read s.mem h1, o.read s.mem h2]
  case' strd rt rt2 rn mode =>
    let a := (evalDualMode s rn mode).1
    have h : P.canWrite a 8 := ok
    have h1 : P.canWrite a 4 := fun i hi => h i (by omega)
    have h2 : P.canWrite (a+4#32) 4 := fun i hi => by
      rw [show a+4#32+BitVec.ofNat 32 i = a+BitVec.ofNat 32 (4+i) by bv_omega]
      exact h _ (by omega)
    dsimp only [a] at h1 h2
    simp only [dual, mem, reg, o.write _ _ _ _ h1, o.write _ _ _ _ h2]
  case' pop rl width =>
    have h : P.canRead (s.reg Reg4.sp) (4*(regListIndices rl).length) := by rw [← popcount16_eq_length]; exact ok
    simp only [mem, reg, o.reads s s.mem _ _ h]
  case' ldm rn rl wb width =>
    have h : P.canRead (s.reg rn) (4*(regListIndices rl).length) := by rw [← popcount16_eq_length]; exact ok
    simp only [mem, reg, o.reads s s.mem _ _ h]
  case' push rl width =>
    have h : P.canWrite (s.reg Reg4.sp - BitVec.ofNat 32 (4*popcount16 rl)) (4*(regListIndices rl).length) := by rw [← popcount16_eq_length]; exact ok
    simp only [mem, reg, o.store s s.mem _ _ h]
  case' stm rn rl wb width =>
    have h : P.canWrite (s.reg rn) (4*(regListIndices rl).length) := by rw [← popcount16_eq_length]; exact ok
    simp only [mem, reg, o.store s s.mem _ _ h]
  case' ldrex size rt rn imm =>
    simp only [mem, reg, o.load s.mem false (size := size) (a := s.reg rn + BitVec.ofNat 32 imm) ok]
  case' strex size rd rt rn imm =>
    cases hx : s.excl
    case' false =>
      simp only [show (o.apply s).excl = s.excl from rfl, hx, Bool.false_eq_true, ↓reduceIte]
    case' true =>
      simp only [hx, ↓reduceIte] at ok
      simp only [show (o.apply s).excl = s.excl from rfl, hx, ↓reduceIte, mem, reg,
        o.write _ _ _ _ (show P.canWrite (s.reg rn + BitVec.ofNat 32 imm) size.bytes from ok)]
  all_goals
    have lift (c : Prop) [Decidable c] (a b : Option State) :
        (if c then a else b).map o.apply = if c then a.map o.apply else b.map o.apply := by split <;> rfl
    have advance (u : State) : (o.apply u).advanceIT = o.apply u.advanceIT := by
      unfold State.advanceIT
      rw [show (o.apply u).inITBlock = u.inITBlock from rfl]
      split <;> rfl
    have branch (c : Prop) [Decidable c] (a b : State) :
        (if c then o.apply a else o.apply b) = o.apply (if c then a else b) := by split <;> rfl
    simp only [lift, branch, advance, o.set, reg, spWriteGuard, illegal,
      show (o.apply s).flagC = s.flagC from rfl,
      show (o.apply s).flagQ = s.flagQ from rfl,
      show ∀ t m, (o.apply t).setMem (o.patch m) = o.apply (t.setMem m) from fun _ _ => rfl,
      show ∀ t p, (o.apply t).setPc p = o.apply (t.setPc p) from fun _ _ => rfl,
      show ∀ t n z c, (o.apply t).setNZC n z c = o.apply (t.setNZC n z c) from fun _ _ _ _ => rfl,
      show ∀ t n z c v, (o.apply t).setNZCV n z c v = o.apply (t.setNZCV n z c v) from fun _ _ _ _ _ => rfl,
      show ∀ t q, (o.apply t).setQ q = o.apply (t.setQ q) from fun t q => by unfold State.setQ; split <;> rfl,
      show ∀ t b, (o.apply t).setExcl b = o.apply (t.setExcl b) from fun _ _ => rfl,
      show ∀ t b, (o.apply t).setPrimask b = o.apply (t.setPrimask b) from fun _ _ => rfl,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.map_none, Option.map_map]
    <;> try rfl
  all_goals repeat' (first | rfl | split)
  all_goals
    try simp only [Option.map_map, Option.map_some, Function.comp_def, advance,
      show ∀ t p, (o.apply t).setPc p = o.apply (t.setPc p) from fun _ _ => rfl, o.set]
    <;> try rfl
  all_goals simp_all only [↓reduceIte, Option.map_none]

theorem run {prof : Profile} {c : Code} {D : Dom32} {s t : State}
    (trace : Core.Run (Step prof c P) (InD D) s t) :
    Core.Run (Step prof c P) (InD D) (o.apply s) (o.apply t) := by
  induction trace with
  | done out => exact .done out
  | step inside one _ tail =>
    refine .step inside ?_ tail
    cases one with
    | @exec i live fetch perm acted =>
      refine .exec live fetch ?_ ?_
      · unfold InstrOk
        have ha : ∀ s, access prof i (o.apply s) = access prof i s := by
          intro s
          unfold access
          cases i <;> rfl
        rw [ha]; exact perm
      · rw [o.runInstr perm, acted]; rfl

end Overlay

open Classical in
/-- Bytes already different on entry are compared via the frame guarantees. All other returned bytes
    outside the certificate's dead stack zone remain observable. -/
noncomputable def Obs.onData (o : Obs) (m n : Addr32 → Byte) (entry a b : State) : Prop :=
  o.Eq entry a (b.setMem (fun x => if m x = n x then b.mem x else a.mem x))

/-- Both calls see the same input data. Writable bytes (including stack)
    are readable. Other functions in the same image may differ. -/
def AgreeOnInputs (p q : Perm32) (m n : Addr32 → Byte) : Prop :=
  ∀ x, m x ≠ n x → ¬ p.readable x ∧ ¬ q.readable x

/-- Keep the original observation on all initially equal bytes outside
    the private stack, and protect each process's own non-writable bytes. -/
def Obs.framedData (o : Obs) (p q : Perm32) (m n : Addr32 → Byte) (entry a b : State) : Prop :=
  o.onData m n entry a b ∧ Frame p m a.mem ∧ Frame q n b.mem

private theorem runFrame {prof : Profile} {c : Code} {p : Perm32} {d : Dom32} {s t : State}
    (r : Core.Run (Step prof c p) (InD d) s t) : Frame p s.mem t.mem := by
  induction r with
  | done => exact fun _ _ => rfl
  | step _ one _ ih => exact fun x h => (ih x h).trans (one.frame x h)

open Classical in
noncomputable def AgreeOnInputs.overlay {p q : Perm32} {m n : Addr32 → Byte}
    (h : AgreeOnInputs p q m n) : Overlay q where
  byte x v := if m x = n x then v else n x
  data x rd v := by rw [ite_eq_left (by apply Classical.byContradiction; intro ne; exact (h x ne).2 rd)]

theorem AgreeOnInputs.patch {p q : Perm32} {m n : Addr32 → Byte}
    (h : AgreeOnInputs p q m n) :
    h.overlay.patch m = n := by
  funext x
  simp only [Overlay.patch, overlay]
  split <;> first | assumption | rfl

theorem AgreeOnInputs.run {r : Code} {p q : Perm32} {m : Addr32 → Byte}
    {s t : State} {prof : Profile} {D : Dom32}
    (h : AgreeOnInputs p q s.mem m)
    (trace : Core.Run (Step prof r q) (InD D) s t) :
    Core.Run (Step prof r q) (InD D) (s.setMem m) (h.overlay.apply t) := by
  have tr := h.overlay.run trace
  rw [show h.overlay.apply s = s.setMem m by unfold Overlay.apply; rw [h.patch]] at tr
  exact tr

theorem AgreeOnInputs.observations {p q : Perm32} {m n : Addr32 → Byte}
    {obs : Obs} {s a b : State} (images : AgreeOnInputs p q m n)
    (eq : obs.Eq s a b) : obs.onData m n s a (images.overlay.apply b) := by
  obtain ⟨pc,halt,itl,itr,regs,mem⟩ := eq
  refine ⟨pc,halt,itl,itr,regs,?_⟩
  intro x outside
  simp only [State.setMem, Overlay.apply, Overlay.patch]
  split
  · rename_i same
    simp only [AgreeOnInputs.overlay, same, ↓reduceIte]
    exact mem x outside
  · rfl

theorem separateImages {prof : Profile} {l r : Code} {p q : Perm32}
    {dl dr : Dom32} {s u : State} {obs : Obs}
    (hl : Protected l p) (hr : Protected r q) (same : u.mem = s.mem)
    (runs : ∃ a b, Core.Run (Step prof l p) (InD dl) s a ∧
      Core.Run (Step prof r q) (InD dr) u b ∧ obs.Eq s a b)
    (m : Addr32 → Byte) (images : AgreeOnInputs p q u.mem m)
    (ll : l.Loaded s.mem) (lr : r.Loaded m) :
    Core.TotalRefine (HwStep prof) (HwStep prof) (InD dl) (InD dr)
      (obs.framedData p q s.mem m s) s (u.setMem m) := by
  obtain ⟨a,b,left,right,agree⟩ := runs
  have moved := images.run right
  exact hardwareRefinement hl hr ll lr ⟨a,images.overlay.apply b,left,moved,
    by rw [← same]; exact images.observations agree, runFrame left, runFrame moved⟩

end NoCompiler.ISA.Armv7EM.Rel
