import NoCompiler.Core.Refine
import NoCompiler.Deployment.Binding.ObjectCode
import NoCompiler.ISA.RV64.Model.Mixed.Relocate
import NoCompiler.ISA.RV64.Rel.Equiv
import NoCompiler.ISA.RV64.Rel.SoundStep

/-! Transport the existing fixed-width RV64 checker to aligned object placements. -/
namespace NoCompiler.Deployment.Binding.RV64Canonical

open NoCompiler NoCompiler.ISA.RV64 NoCompiler.ISA.RV64.Rel
open NoCompiler.ISA.RV64.Mixed (shiftPc)

-- Exclude system calls and all instructions that expose the place or take an absolute target.
def safe (i : Instr) : Bool :=
  i != .ecall && Mixed.Instr.relocatesPc i

def checkedWords (ws : Array (BitVec 32)) : Bool :=
  ws.all fun w => (decode w).all safe

private theorem shiftAligned {a d : Word} (h : aligned d 4) :
    aligned (a + d) 4 ↔ aligned a 4 := by
  unfold aligned at *
  rw [BitVec.toNat_add]
  omega

private theorem execShift (i : Instr) (d : Word) (s : State)
    (align : aligned d 4) (ok : Mixed.Instr.relocatesPc i = true) :
    exec i (shiftPc d s) = (exec i s).map (shiftPc d) := by
  have swap (a b : Word) : a + d + b = a + b + d := by
    rw [BitVec.add_assoc, BitVec.add_comm d b, ← BitVec.add_assoc]
  have regPc (a : Word) (r : Reg) (v : Word) :
      ((s.setPc a).setReg r v).regs = (s.setReg r v).regs := by
    by_cases zero : r = 0 <;> simp [State.setPc, State.setReg, zero]
  cases i <;> simp only [Mixed.Instr.relocatesPc, Bool.false_eq_true] at ok
  all_goals simp [exec, jumpTo, shiftPc, State.setPc, State.reg, ea, swap, shiftAligned align]
  case lui => simpa only [State.setPc] using regPc _ _ _
  case branch =>
    rename_i op r1 r2 off
    by_cases take : evalBr op (s.reg r1) (s.reg r2) = true <;>
      by_cases dest : aligned (s.pc + off.signExtend 64) 4 <;>
      simp [State.reg] at take <;>
      simp [take, dest, shiftPc, State.setPc]
  all_goals try (split <;> simp_all [State.setPc, State.setReg, State.setMem])
  all_goals try (split <;> simp_all [State.setPc, State.setReg, State.setMem, shiftPc,
    swap, shiftAligned align])

private theorem checkedAt {base : Word} {ws : Array (BitVec 32)} {p : Word} {i : Instr}
    {test : Nat → Instr → Bool}
    (ok : ∀ k, k < ws.size → (ws[k]?.bind decode).all (test k) = true)
    (decoded : (⟨base, ws⟩ : Code).instr p = some i) :
    (p-base).toNat % 4 = 0 ∧ test ((p-base).toNat / 4) i = true := by
  unfold Code.instr Code.fetch at decoded
  dsimp only at decoded
  split at decoded
  · rename_i alignedPc
    have bounded : (p-base).toNat / 4 < ws.size := by
      by_cases h : (p-base).toNat / 4 < ws.size
      · exact h
      · rw [Array.getElem?_eq_none (Nat.le_of_not_gt h)] at decoded
        contradiction
    have wit := ok _ bounded
    rw [decoded] at wit
    exact ⟨alignedPc, wit⟩
  · simp at decoded

private theorem wordSafe {base : Word} {ws : Array (BitVec 32)} {p : Word} {i : Instr}
    (ok : checkedWords ws = true) (decoded : (⟨base, ws⟩ : Code).instr p = some i) :
    safe i = true :=
  (checkedAt (test := fun _ => safe) (fun k hk => by
    rw [Array.getElem?_eq_getElem hk]
    exact Array.all_eq_true.mp ok _ hk) decoded).2

private theorem instrShift (base d : Word) (ws : Array (BitVec 32)) (p : Word) :
    (⟨base + d, ws⟩ : Code).instr (p + d) = (⟨base, ws⟩ : Code).instr p := by
  have diff : p + d - (base + d) = p - base := by bv_omega
  simp [Code.instr, Code.fetch, diff, -BitVec.toNat_sub]

private theorem stepShift {base d : Word} {ws : Array (BitVec 32)} {s t : State}
    (align : aligned d 4) (ok : checkedWords ws = true)
    (step : Step ⟨base, ws⟩ .top s t) :
    Step ⟨base+d, ws⟩ .top (shiftPc d s) (shiftPc d t) := by
  cases step with
  | @exec i live decode perm run =>
    have clean := wordSafe ok decode
    have reloc : Mixed.Instr.relocatesPc _ = true := (Bool.and_eq_true_iff.mp clean).2
    refine .exec (i := i) live ?_ ?_ ?_
    · change (⟨base+d, ws⟩ : Code).instr (s.pc+d) = _
      rw [instrShift]
      exact decode
    · cases i <;> exact perm
    · rw [execShift _ _ _ align reloc, run]
      rfl
  | sys live decode perm run =>
    have clean := wordSafe ok decode
    simp [safe] at clean

/-- Region used by the canonical checker and by the relocated result. -/
def dom (base : Word) (ws : Array (BitVec 32)) : Dom := [(base, ws.size * 4)]

private theorem domShift (base d : Word) (ws : Array (BitVec 32)) (q : Word) :
    (dom (base+d) ws).mem (q+d) ↔ (dom base ws).mem q := by
  have diff : q+d-(base+d) = q-base := by bv_omega
  simp [dom, NoCompiler.Machine.Dom.mem, diff, -BitVec.toNat_sub]

theorem runShift {base d : Word} {ws : Array (BitVec 32)} {s t : State}
    (align : aligned d 4) (ok : checkedWords ws = true)
    (run : Run ⟨base, ws⟩ (dom base ws) s t) :
    Run ⟨base+d, ws⟩ (dom (base+d) ws) (shiftPc d s) (shiftPc d t) := by
  induction run with
  | done done =>
    refine .done ?_
    rcases done with outside | ended
    · exact .inl fun active => outside ((domShift base d ws _).mp active)
    · exact .inr ended
  | step active step _ tail =>
    exact .step ((domShift base d ws _).mpr active) (stepShift align ok step) tail

/-- Replay an existing path-checker proof for the relocated ordinary RV64 region.
    The entry side preserves the certificate's exact precondition and observation. -/
theorem placed {wl wr : Array (BitVec 32)} {pre : State → Prop} {obs : Obs}
    (base : Word) (align : aligned (-base) 4)
    (okL : checkedWords wl = true) (okR : checkedWords wr = true)
    (canonical : PartialEquiv ⟨0, wl⟩ (dom 0 wl) 0 ⟨0, wr⟩ (dom 0 wr) 0 pre obs)
    (s l r : State) (entry : s.pc = base)
    (relEntry : RelEntry (dom 0 wl) (dom 0 wr) (shiftPc (-base) s))
    (hp : pre (shiftPc (-base) s))
    (left : Run ⟨base, wl⟩ (dom base wl) s l)
    (right : Run ⟨base, wr⟩ (dom base wr) s r) :
    obs.Eq s l r := by
  have zero : base + -base = 0 := by bv_omega
  have pc0 : (shiftPc (-base) s).pc = 0 := by simp [shiftPc, State.setPc, entry, zero]
  have rightEntry : (shiftPc (-base) s).setPc 0 = shiftPc (-base) s := by
    simp [shiftPc, State.setPc, entry, zero]
  have l0 := runShift align okL left
  have r0 := runShift align okR right
  rw [zero] at l0 r0
  have result := canonical _ _ _ pc0 relEntry hp l0 (rightEntry.symm ▸ r0)
  obtain ⟨pc, exited, trace, regs, mem⟩ := result
  refine ⟨?_, exited, trace, regs, mem⟩
  change l.pc + -base = r.pc + -base at pc
  bv_omega

/-- A direct ABI return. The checker treats all other indirect jumps separately. -/
def returnInstr : Instr := .jalr 0 Reg.ra 0

private def keepsLink : Instr → Bool
  | .lui rd _ | .auipc rd _ | .jal rd _ | .jalr rd _ _ | .load _ rd _ _
  | .iop _ rd _ _ | .addiw rd _ _ | .shift _ rd _ _ | .shiftw _ rd _ _
  | .rop _ rd _ _ | .rwop _ rd _ _ | .uop _ rd _ => rd != Reg.ra
  | _ => true

private def stays (length : Nat) (offset : Word) (i : Instr) : Bool :=
  let inside (q : Word) := decide (q.toNat < length)
  match i with
  | .jal _ off => inside (offset + off.signExtend 64)
  | .branch _ _ _ off => inside (offset + off.signExtend 64) && inside (offset + 4)
  | _ => inside (offset + 4)

private def returningCheck (length : Nat) (index : Nat) (i : Instr) : Bool :=
  decide (i = returnInstr) || (safe i && keepsLink i && stays length (BitVec.ofNat 64 (index * 4)) i)

/-- Check the leaf region's ordinary edges and link-register discipline.
    Any instruction or direct branch that can leave the region must be a return. -/
def checkedReturns (ws : Array (BitVec 32)) : Bool :=
  (List.range ws.size).all fun k =>
    (ws[k]?.bind decode).all (returningCheck (ws.size * 4) k)

/-- A checked return block has no environment-dependent system steps. -/
theorem returnsDet {P : Perm} {ws : Array (BitVec 32)} (base : Word) (ok : checkedReturns ws = true) :
    Core.Det (Step ⟨base, ws⟩ P) (inRun (dom base ws)) := by
  intro s l r _ left right
  cases left with
  | exec _ hi _ ex =>
    cases right with
    | exec _ hj _ ey => rw [hi] at hj; cases hj; rw [ex] at ey; cases ey; rfl
    | sys _ hj _ _ => rw [hj] at hi; cases hi; rw [exec_ecall] at ex; cases ex
  | sys _ hi _ _ =>
    have bad := (checkedAt (test := returningCheck (ws.size * 4))
      (fun k hk => List.all_eq_true.mp ok k (List.mem_range.mpr hk)) hi).2
    simp [returningCheck, safe, returnInstr] at bad

private theorem relativePc {base : Word} {ws : Array (BitVec 32)} {s t : State} {i : Instr}
    (inside : stays (ws.size * 4) (s.pc - base) i = true)
    (safeI : safe i = true) (run : exec i s = some t) :
    (dom base ws).mem t.pc := by
  have excluded : Mixed.Instr.relocatesPc i = true := (Bool.and_eq_true_iff.mp safeI).2
  have add (x : Word) : s.pc+x-base = s.pc-base+x := by bv_omega
  cases i <;> simp only [Mixed.Instr.relocatesPc, Bool.false_eq_true] at excluded
  all_goals simp only [exec, jumpTo] at run
  all_goals try contradiction
  all_goals try (split at run <;> try contradiction)
  all_goals try (split at run <;> try contradiction)
  all_goals
    have result := Option.some.inj run
    rw [← result]
    simp only [dom, NoCompiler.Machine.Dom.mem, List.any_cons, List.any_nil, Bool.or_false,
      State.setPc, add, decide_eq_true_eq]
  all_goals simp [stays, Bool.and_eq_true, decide_eq_true_eq, -BitVec.toNat_sub] at inside
  all_goals first | exact inside | exact inside.1 | exact inside.2

private theorem execPreservesLink {s t : State} {i : Instr}
    (keeps : keepsLink i = true) (run : exec i s = some t) :
    t.reg Reg.ra = s.reg Reg.ra ∧ t.exit = s.exit := by
  have write (u : State) (rd : Reg) (value : Word) (h : rd != Reg.ra) :
      (u.setReg rd value).reg Reg.ra = u.reg Reg.ra ∧ (u.setReg rd value).exit = u.exit := by
    have ne : Reg.ra ≠ rd := Ne.symm (by simpa using h)
    by_cases zero : rd = 0 <;> simp [State.setReg, State.reg, State.upd, ne, zero]
  cases i <;> simp only [exec, jumpTo, keepsLink] at run keeps
  all_goals try contradiction
  all_goals try (split at run <;> try contradiction)
  all_goals try (split at run <;> try contradiction)
  all_goals
    have result := Option.some.inj run
    rw [← result]
    first | exact write _ _ _ keeps | rfl | exact ⟨rfl, rfl⟩

private theorem returnExec (s : State) (hal : aligned (s.reg Reg.ra) 4) :
    exec returnInstr s = some (s.setPc (s.reg Reg.ra)) := by
  have masked : s.reg Reg.ra &&& 18446744073709551614#64 = s.reg Reg.ra :=
    NoCompiler.Rel.and_not_one_of_aligned hal
  simp [returnInstr, exec, jumpTo, State.setReg, masked, hal]

/-- Retain the signature permission when extracting a concrete run. -/
theorem runPerm {c : Code} {P : Perm} {D : Dom} {Q : State → Prop} {s : State}
    (h : Exec c P D Q s) : ∃ t, Core.Run (Step c P) (inRun D) s t := by
  unfold Exec at h
  induction h with
  | done hq => exact ⟨_, .done fun ⟨hm,he⟩ => hq.1.elim (· hm) (· he)⟩
  | step hd hex _ ih =>
    obtain ⟨u, one⟩ := hex
    obtain ⟨t, tail⟩ := ih u one
    obtain ⟨_, _, _, live⟩ := one.instrOk
    exact ⟨t, .step ⟨hd, live⟩ one tail⟩

theorem returningRunPerm {P : Perm} {base d dst : Word} (offset : base+d = dst) {ws : Array (BitVec 32)} {s t : State}
    (align : aligned d 4) (checked : checkedReturns ws = true)
    (outside : ¬ (dom base ws).mem (s.reg Reg.ra))
    (outsideDest : ¬ (dom dst ws).mem (s.reg Reg.ra))
    (linkAligned : aligned (s.reg Reg.ra) 4)
    (inside : (dom base ws).mem s.pc) (live : s.exit = none)
    (run : Core.Run (Step ⟨base, ws⟩ P) (inRun (dom base ws)) s t) :
    Core.Run (Step ⟨dst, ws⟩ P) (inRun (dom dst ws)) (shiftPc d s) t := by
  induction run with
  | done done => exact False.elim (done ⟨inside, live⟩)
  | @step s u t active one tail transfer =>
    have activeDest : (dom dst ws).mem (shiftPc d s).pc :=
      offset ▸ (domShift base d ws _).mpr active.1
    have classify {i : Instr} (d : (⟨base, ws⟩ : Code).instr s.pc = some i) :
        (decide (i = returnInstr) ||
          (safe i && keepsLink i && stays (ws.size * 4) (s.pc-base) i)) = true := by
      have got := checkedAt (test := returningCheck (ws.size * 4))
        (fun k hk => List.all_eq_true.mp checked k (List.mem_range.mpr hk)) d
      have off : BitVec.ofNat 64 ((s.pc-base).toNat / 4 * 4) = s.pc-base := by
        have size := got.1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat]
        have info : (s.pc-base).toNat < 2^64 := BitVec.isLt _
        omega
      simpa only [returningCheck, off] using got.2
    have fetch {i : Instr} (h : (⟨base, ws⟩ : Code).instr s.pc = some i) :
        (⟨dst, ws⟩ : Code).instr (shiftPc d s).pc = some i := by
      have bound := instrShift base d ws s.pc
      rw [offset, h] at bound
      exact bound
    cases one with
    | @exec i alive decoded permit execute =>
      have verified := classify decoded
      rcases Bool.or_eq_true_iff.mp verified with hret | hregular
      · have h : i = returnInstr := of_decide_eq_true hret
        subst i
        rw [returnExec s linkAligned] at execute
        cases Option.some.inj execute
        cases tail with
        | done _ =>
          refine .step ⟨activeDest, live⟩ (.exec alive (fetch decoded) trivial ?_) (.done fun h => outsideDest h.1)
          exact returnExec _ linkAligned
        | step active' _ _ => exact False.elim (outside active'.1)
      · obtain ⟨safeI, noLink, localEdge⟩ := by
          simpa only [Bool.and_eq_true, and_assoc] using hregular
        have nextInside := relativePc (base := base) (ws := ws) localEdge safeI execute
        obtain ⟨link, ex⟩ := execPreservesLink noLink execute
        have tail' := transfer (link ▸ outside) (link ▸ outsideDest)
          (link ▸ linkAligned) nextInside (ex.trans live)
        have relocated : Step ⟨dst, ws⟩ P (shiftPc d s) (shiftPc d u) := by
          refine .exec alive (fetch decoded) ?_ ?_
          · cases i <;> exact permit
          · rw [execShift _ _ _ align (Bool.and_eq_true_iff.mp safeI).2, execute]
            rfl
        exact .step ⟨activeDest, live⟩ relocated tail'
    | sys alive decoded _ _ =>
      have invalid := classify decoded
      simp [safe, returnInstr] at invalid

theorem returningRunAt {base d dst : Word} (offset : base+d = dst) {ws : Array (BitVec 32)} {s t : State}
    (align : aligned d 4) (checked : checkedReturns ws = true)
    (outside : ¬ (dom base ws).mem (s.reg Reg.ra))
    (outsideDest : ¬ (dom dst ws).mem (s.reg Reg.ra))
    (linkAligned : aligned (s.reg Reg.ra) 4)
    (inside : (dom base ws).mem s.pc) (live : s.exit = none)
    (run : Run ⟨base, ws⟩ (dom base ws) s t) :
    Run ⟨dst, ws⟩ (dom dst ws) (shiftPc d s) t :=
  Run.ofCore (returningRunPerm offset align checked outside outsideDest linkAligned inside live run.toCore)

theorem placedReturns {wl wr : Array (BitVec 32)} {pre : State → Prop} {obs : Obs}
    (base : Word) (align : aligned (-base) 4)
    (dest : Word) (alignR : aligned (-dest) 4)
    (okL : checkedReturns wl = true) (okR : checkedReturns wr = true)
    (nonemptyL : 0 < wl.size) (nonemptyR : 0 < wr.size)
    (canonical : PartialEquiv ⟨0, wl⟩ (dom 0 wl) 0 ⟨0, wr⟩ (dom 0 wr) 0 pre obs)
    (s l r : State) (entry : s.pc = base)
    (relEntry : RelEntry (dom 0 wl) (dom 0 wr) (shiftPc (-base) s))
    (retL : ¬ (dom base wl).mem (s.reg Reg.ra)) (retR : ¬ (dom dest wr).mem (s.reg Reg.ra))
    (hp : pre (shiftPc (-base) s)) (left : Run ⟨base, wl⟩ (dom base wl) s l)
    (right : Run ⟨dest, wr⟩ (dom dest wr) (s.setPc dest) r) : obs.Eq s l r := by
  have zero : base + -base = 0 := by bv_omega
  have pc0 : (shiftPc (-base) s).pc = 0 := by simp [shiftPc, State.setPc, entry, zero]
  have rightEntry : shiftPc (-dest) (s.setPc dest) = (shiftPc (-base) s).setPc 0 := by
    simp [shiftPc, State.setPc, show dest + -dest = 0 by bv_omega]
  have insideL : (dom base wl).mem s.pc := by
    simp [entry, dom, NoCompiler.Machine.Dom.mem, nonemptyL, -BitVec.toNat_sub]
  have insideR : (dom dest wr).mem dest := by
    simp [dom, NoCompiler.Machine.Dom.mem, nonemptyR, -BitVec.toNat_sub]
  have l0 := returningRunAt (show base + -base = 0 by bv_omega) align okL retL relEntry.retL relEntry.retAligned insideL relEntry.live left
  have r0 := returningRunAt (s := s.setPc dest) (show dest + -dest = 0 by bv_omega) alignR okR retR relEntry.retR relEntry.retAligned insideR relEntry.live right
  exact canonical (shiftPc (-base) s) l r pc0 relEntry hp l0 (rightEntry ▸ r0)

end NoCompiler.Deployment.Binding.RV64Canonical
