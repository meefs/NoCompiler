import NoCompiler.ISA.AArch64.Rel.Lowered

/-! Interleaved SIMD structure transfers in the ordinary relational state. -/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel Arm64

private def bytes (q : Bool) := (SimdMemSize.ofQ q).bytes
private def width (size : BitVec 2) := 8 <<< size.toNat
private theorem valid (size : BitVec 2) : okE (width size) = true := by revert size; decide

private def chunk (q : Bool) (size : BitVec 2) (m a : Tm) (j : Nat) : Tm :=
  let b := width size / 8
  if j * b < bytes q then .ld (ldOfWidth b) m (laneAddress a (j * b)) else .lit 0

private theorem chunk_sound (ρ : Env) (q : Bool) (size : BitVec 2) (m a : Tm) (j : Nat)
    (mem : Memory) (hm : m.M ρ = view mem) :
    (chunk q size m a j).W ρ =
      laneN (mem.readSimdSized (SimdMemSize.ofQ q) (a.W ρ)) (width size) j := by
  have hv : (mem.readSimdSized (SimdMemSize.ofQ q) (a.W ρ)).toNat =
      readLE (view mem) (a.W ρ) (bytes q) := by
    cases q
    · exact read64z_readLE _ _
    · exact read128_readLE _ _
  rw [laneN_readLE hv (valid size) (by cases q <;> decide)]
  simp only [chunk]
  split
  · rw [Tm.W_ld, laneAddress_W, hm, loadVal_ldOfWidth _ _ (okE_bytes (valid size)).2]
  · rfl

private def chunks (q : Bool) (size : BitVec 2) (n : Nat) (m a : Tm) (k : Nat) : Nat → Tm :=
  let next := fun b => laneAddress b (bytes q)
  match k with
  | 0 => chunk q size m a
  | 1 => chunk q size m (next a)
  | 2 => if n ≥ 3 then chunk q size m (next (next a)) else fun _ => .lit 0
  | _ => if n ≥ 4 then chunk q size m (next (next (next a))) else fun _ => .lit 0

private def inputs (q : Bool) (n : Nat) (m : Memory) (a : Word) (k : Nat) : BitVec 128 :=
  let step := BitVec.ofNat 64 (bytes q)
  let sz := SimdMemSize.ofQ q
  match k with
  | 0 => m.readSimdSized sz a
  | 1 => m.readSimdSized sz (a + step)
  | 2 => if n ≥ 3 then m.readSimdSized sz (a + step + step) else 0
  | _ => if n ≥ 4 then m.readSimdSized sz (a + step + step + step) else 0

private theorem chunks_sound (ρ : Env) (q : Bool) (size : BitVec 2) (n : Nat) (m a : Tm)
    (mem : Memory) (hm : m.M ρ = view mem) (k j : Nat) :
    (chunks q size n m a k j).W ρ =
      laneN (inputs q n mem (a.W ρ) k) (width size) j := by
  match k with
  | 0 => exact chunk_sound ρ q size m a j mem hm
  | 1 => simp only [chunks, inputs, chunk_sound ρ q size m _ j mem hm, laneAddress_W]
  | 2 | _ + 3 =>
    simp only [chunks, inputs]
    split
    · simp only [chunk_sound ρ q size m _ j mem hm, laneAddress_W]
    · simp [laneN]

private def source (σ : Side) (size : BitVec 2) (v : BitVec 5) (i : Nat) : Tm :=
  if i < 128 / width size then rdL σ v.toNat (width size) i else .lit 0

private theorem source_sound {ρ : Env} {σ : Side} {s : State} (h : Rep ρ σ s)
    (size : BitVec 2) (v : BitVec 5) (i : Nat) :
    (source σ size v i).W ρ = laneN (s.readVReg128 v) (width size) i := by
  unfold source
  split
  · rename_i hv
    rw [rdL_W h.vrep v.isLt (valid size) hv, vreg_toNat]
  · rename_i hi
    have large : 128 ≤ width size * i := by
      rcases okE_cases (valid size) with e | e | e | e <;> rw [e] at hi ⊢ <;> omega
    have bound := Nat.lt_of_lt_of_le (s.readVReg128 v).isLt (Nat.pow_le_pow_right (by decide : 0 < 2) large)
    simp [laneN, Nat.div_eq_of_lt bound]

private def writeChunks (q : Bool) (size : BitVec 2) (f : BitVec 5 → Nat → Tm) :
    Nat → BitVec 5 → Tm → Tm → Tm
  | 0, _, _, m => m
  | n+1, v, a, m =>
    writeChunks q size f n (v + 1) (laneAddress a (bytes q))
      (storeLanes m a (width size) (f v) (bytes q * 8 / width size))

private theorem writeChunks_sound (ρ : Env) (q : Bool) (size : BitVec 2)
    (f : BitVec 5 → Nat → Tm) (rd : BitVec 5 → BitVec 128)
    (hf : ∀ v i, (f v i).W ρ = laneN (rd v) (width size) i)
    (n : Nat) (v : BitVec 5) (a m : Tm) (mem : Memory) (hm : m.M ρ = view mem) :
    (writeChunks q size f n v a m).M ρ =
      view (simdStoreRegs (SimdMemSize.ofQ q) rd n v (a.W ρ) mem) := by
  induction n generalizing v a m mem with
  | zero => exact hm
  | succ n ih =>
    simp only [writeChunks, simdStoreRegs]
    rw [show a.W ρ + BitVec.ofNat 64 (SimdMemSize.ofQ q).bytes = (laneAddress a (bytes q)).W ρ
      from (laneAddress_W ρ a _).symm]
    apply ih
    have len : bytes q * 8 / width size * (width size / 8) = bytes q := by clear ih hf; revert q size; decide
    rw [storeLanes_sound (valid size) _ (by rw [len]; cases q <;> decide)
      (fun i _ => hf v i), hm, len]
    cases q
    · change Machine.writeLE (view mem) _ _ 8 = view (mem.write64 _ ((rd v).truncate 64))
      rw [view_write64]
      simp only [BitVec.truncate, BitVec.toNat_setWidth]
      exact (writeLE_mod _ _ _ (by decide)).symm
    · exact (view_write128 _ _ _).symm

private def loadT (q : Bool) (size : BitVec 2) (n : Nat) (v : BitVec 5) (a : Tm) (σ : Side) : Side :=
  let put := fun (t : Side) (r : BitVec 5) k =>
    wrV t r.toNat (width size) (deinterleaveT q size n k (chunks q size n σ.mem a))
  let t := put (put σ v 0) (v + 1) 1
  let t := if n ≥ 3 then put t (v + 2) 2 else t
  if n ≥ 4 then put t (v + 3) 3 else t

private def loadState (q : Bool) (size : BitVec 2) (n : Nat) (v : BitVec 5) (a : Word) (s : State) : State :=
  let c := inputs q n s.mem a
  let put := fun (t : State) r k =>
    t.writeVReg128 r (simdDeinterleaveReg q size n k (c 0) (c 1) (c 2) (c 3))
  let t := put (put s v 0) (v + 1) 1
  let t := if n ≥ 3 then put t (v + 2) 2 else t
  if n ≥ 4 then put t (v + 3) 3 else t

private theorem load_sound {ρ : Env} {σ : Side} {s : State} (h : Rep ρ σ s)
    (q : Bool) (size : BitVec 2) (n : Nat) (v : BitVec 5) (a : Tm) :
    Rep ρ (loadT q size n v a σ) (loadState q size n v (a.W ρ) s) := by
  let c := inputs q n s.mem (a.W ρ)
  have correct (k j : Nat) :
      (chunks q size n σ.mem a k j).W ρ = laneN
        (match k with | 0 => c 0 | 1 => c 1 | 2 => c 2 | _ => c 3) (width size) j := by
    rw [chunks_sound _ _ _ _ _ _ _ h.memEq]
    match k with | 0 | 1 | 2 | _ + 3 => rfl
  have put {t : Side} {u : State} (ht : Rep ρ t u) (r : BitVec 5) (k : Nat) :
      Rep ρ (wrV t r.toNat (width size) (deinterleaveT q size n k (chunks q size n σ.mem a)))
        (u.writeVReg128 r (simdDeinterleaveReg q size n k (c 0) (c 1) (c 2) (c 3))) :=
    rep_wrV' ht r (valid size) fun i _ => deinterleaveT_sound ρ q size n k _ _ _ _ _ i correct
  have two := put (put h v 0) (v + 1) 1
  unfold loadT loadState
  dsimp only
  split <;> split <;> first | exact two | exact put two _ _ | exact put (put two _ _) _ _

private def storeT (q : Bool) (size : BitVec 2) (n : Nat) (v : BitVec 5) (a : Tm) (σ : Side) : Side :=
  { σ with mem := writeChunks q size (interleaveT q size n v (source σ size)) n v a σ.mem }

private theorem store_sound {ρ : Env} {σ : Side} {s : State} (h : Rep ρ σ s)
    (q : Bool) (size : BitVec 2) (n : Nat) (v : BitVec 5) (a : Tm) :
    Rep ρ (storeT q size n v a σ) (s.setMem (simdStoreRegs (SimdMemSize.ofQ q)
      (simdInterleaveChunk q size n v s.readVReg128) n v (a.W ρ) s.mem)) :=
  rep_setMem h (writeChunks_sound ρ q size _ _
    (fun r i => interleaveT_sound ρ q size n v _ _ r i (source_sound h size)) n v a _ _ h.memEq)

private def finishT (p : Word) (σ t : Side) (rn : Arm64.Reg) (post : Bool) (rm : BitVec 5) (total : Nat) : Side :=
  let inc := if rm == 31 then Tm.lit (BitVec.ofNat 64 total) else rd64 σ (Arm64.Reg.fromZRBits rm)
  let u := if post then wr64 t rn (nf (.rop .add (rd64 σ rn) inc)) else t
  { u with pc := some (p + 4) }

private def finishState (s t : State) (rn : Arm64.Reg) (post : Bool) (rm : BitVec 5) (total : Nat) : State :=
  if post then
    let inc := if rm == 31 then BitVec.ofNat 64 total else s.readReg64 (Arm64.Reg.fromZRBits rm)
    (t.writeReg64 rn (s.readReg64 rn + inc)).advancePC
  else t.advancePC

private theorem finish_sound {ρ : Env} {σ τ : Side} {s t : State} (h : Rep ρ σ s) (ht : Rep ρ τ t)
    (rn : Arm64.Reg) (post : Bool) (rm : BitVec 5) (total : Nat) (p : Word) (hp : t.pc = p) :
    Rep ρ (finishT p σ τ rn post rm total) (finishState s t rn post rm total) := by
  cases post
  · exact rep_advance ht hp
  · simp only [finishT, finishState, ↓reduceIte]
    apply rep_advance
    · apply rep_wr64 ht
      split <;> simp [nf_W, evalR, rd64_W h]
    · cases rn <;> exact hp

def structureT (p : Word) (σ : Side) (load q : Bool) (size : BitVec 2) (n : Nat)
    (rn : Arm64.Reg) (post : Bool) (rm vt : BitVec 5) : Res :=
  let op := if load then loadT else storeT
  .next (finishT p σ (op q size n vt (rd64 σ rn) σ) rn post rm (n * bytes q))

theorem structureT_sound {ρ : Env} {σ : Side} {s : State} (h : Rep ρ σ s)
    (load q : Bool) (size : BitVec 2) (n : Nat) (rn : Arm64.Reg) (post : Bool) (rm vt : BitVec 5)
    (p : Word) (hp : s.pc = p)
    (live : (exec (.simdLdStMulti load q size n rn post rm vt) s).status = .Running) :
    Gen.Covers mach 30 ρ (exec (.simdLdStMulti load q size n rn post rm vt) s)
      (structureT p σ load q size n rn post rm vt) := by
  simp only [exec, execInstWithSvc] at live ⊢
  split <;> rename_i bad
  · rw [ite_eq_left bad] at live; cases live
  rw [ite_eq_right bad] at live
  split <;> rename_i unaligned
  · simp [unaligned, State.setStatus] at live
  rw [ite_eq_right unaligned] at live
  cases load
  · simp only [Bool.false_eq_true, ↓reduceIte] at live ⊢
    split
    · rename_i fault; simp [fault, State.setStatus] at live
    · have st := store_sound h q size n vt (rd64 σ rn)
      rw [rd64_W h] at st
      exact finish_sound h st rn post rm (n * bytes q) p hp
  · simp only [↓reduceIte] at live ⊢
    split
    · rename_i fault; simp [fault, State.setStatus] at live
    · have ld := load_sound h q size n vt (rd64 σ rn)
      rw [rd64_W h] at ld
      apply finish_sound h ld rn post rm (n * bytes q) p
      simp only [loadState]
      split <;> split <;> exact hp

end NoCompiler.ISA.AArch64.Rel
