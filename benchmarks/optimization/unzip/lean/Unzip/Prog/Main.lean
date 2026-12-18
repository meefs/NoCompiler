import Unzip.Prog.All
import Unzip.Prog.Region
import Unzip.Prog.CtxK

/-!
# unzip's `.text`: the patched program against the original

`NoCompiler.Rel.Replacement.Ctx.relSim` turns the kernel-checked table (`allOk`) and the regions (`Region.lean`: crc32's
entry and loop, the bitfield moves whose destination may differ) into a `RelSim` of the two
programs.
-/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.Machine NoCompiler.Core NoCompiler.Rel.Replacement

/-- **Every row checked.** -/
theorem rowsOk : NoCompiler.Rel.Replacement.Ctx.RowsOk C cWL cWR regs := rowsOk_of_segsC allOk

open NoCompiler.Unzip
open NoCompiler.ISA.AArch64.Lowering (view)

attribute [local instance] IsaLowering.decR

theorem cov_dom {q : Word} (h : C.cov q = true) : inText q = true := by
  have := rowsOk q h
  simp only [NoCompiler.Rel.Replacement.Ctx.rowOk, Bool.and_eq_true] at this
  exact this.1.1

theorem lookup_out {l : List (Word × Nat)} (hl : l.all (fun p => inText p.1) = true) {q : Word}
    (h : inText q = false) : l.lookup q = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.all_cons, Bool.and_eq_true] at hl
    simp only [List.lookup]
    split
    · rename_i hk
      have : q = k := by simpa using hk
      subst this
      rw [h] at hl; cases hl.1
    · exact ih hl.2

theorem bfMask_text : bfMask.all (fun p => inText p.1) = true := by decide +kernel

/-- Outside `.text` (no row, no bitfield entry) only x9 and x10 may differ. -/
theorem agr_out {q : Word} (h : inText q = false) : C.agr q = dec x9x10 := by
  have hc : C.cov q = false := by
    cases e : C.cov q
    · rfl
    · rw [cov_dom e] at h; cases h
  simp only [C, NoCompiler.Rel.Replacement.SegTable.cert, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hc ⊢
  rw [hc]
  show dec ((bfMask.lookup q).getD x9x10) = dec x9x10
  rw [lookup_out bfMask_text h]
  rfl

/-- **The two programs simulate each other** (`Core.RelSim`), under the obligations on the
    original (`Hyps`): shared rows step by step (the kernel-checked table), crc32 and the
    bitfield moves by their region proofs. -/
theorem prog_relSim (G : Arm64.State → Prop) (hc : Closed G) (h : Hyps G) :
    RelSim SW SWR inL inR (Rel G) (Rel G) :=
  Ctx.K.relSim C rowsOk regs_complete
    (fun l i ops g c k hi hl => by
      cases hk : kmissOk l.pc
      · cases hb : hasLoad ops
        · exact missesRd_noLoad _ hb Zc
        · exact h.miss l i ops g c hk hi hl hb
      · exact kmiss_sound k hk hi hl)
    (fun _ _ g _ hs => hc _ _ g hs)
    (fun l l' g c hr hs => by
      have hx := h.exit l l' g c hr hs
      refine ⟨hx, hx, ?_, ?_⟩
      · intro x hx'
        change (C.agr (l' : Arm64.State).pc).1 x = true at hx'
        rw [agr_out hx] at hx'
        exact hx'
      · intro f hf
        change (C.agr (l' : Arm64.State).pc).2 f = true at hf
        rw [agr_out hx] at hf
        exact hf)
    (fun l l' g c hj hs => h.cfi l l' g c hj hs)
    (fun l r inv _ hent hin => regions G hc h _ hent l r inv rfl hin)
    (by intro x vs f a; cases x <;> first | exact Nat.zero_le _ | exact Nat.le_refl _)

/-- The patched program is deterministic. -/
theorem detR : Det SWR inR := fun _ _ _ _ ha hb => NoCompiler.Rel.Replacement.Ctx.step_det ha hb

theorem row_main : NoCompiler.Rel.Replacement.Ctx.okPt C 0x21b404#64 = true ∧ T.row 0x21b404#64 = some 1536 := by
  decide +kernel

/-- The start: `main` entered (from libc) in both processes, the same state but crc32's bytes. -/
theorem rel_start {l0 : Arm64.State} {m : Arm64.Memory} (hpc : l0.pc = 0x21b404#64)
    (hm : MemZ Zc l0.mem m) : Rel (Reached l0) l0 { l0 with mem := m } := by
  refine ⟨.start, ?_, ?_⟩
  · change MAgree (C.agr l0.pc).1 (C.agr l0.pc).2 Zc (view l0) (view { l0 with mem := m })
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun a ha => (hm.bytes a ha).symm, rfl, ?_⟩
    simp only [view, hm.perms]
  · intro _
    change NoCompiler.Rel.Replacement.Ctx.okPt C l0.pc = true ∧ _
    rw [hpc]
    refine ⟨row_main.1, fun _ => ⟨?_, ?_⟩⟩
    · intro rv hrv; change rv ∈ C.kv l0.pc at hrv; rw [hpc, kv_main] at hrv; cases hrv
    · intro rv hrv
      change rv ∈ kvInF l0.pc at hrv
      rw [hpc] at hrv
      unfold kvInF at hrv; rw [if_neg (by decide)] at hrv; cases hrv

/-- **unzip's `.text`, the patched program against the original.** From `main` entered in both
    processes (the same state, but crc32's bytes), every finished run of the original's `.text`
    (it leaves `.text`: a call into libc or the PLT, `main`'s return; or the process stops) is
    matched by one of the patched program, the two ends related (`Rel`: the same state but x9,
    x10 and crc32's bytes where the context needs it); and conditional total refinement. Under
    the obligations `Hyps` on the original's reachable states. -/
theorem unzip_text (l0 : Arm64.State) (m : Arm64.Memory) (h : Hyps (Reached l0)) (hpc : l0.pc = 0x21b404#64)
    (hm : MemZ Zc l0.mem m) :
    (∀ l', Run SW inL l0 l' → ∃ r', Run SWR inR { l0 with mem := m } r' ∧ Rel (Reached l0) l' r') ∧
      CondTotalRefine SW SWR inL inR (Rel (Reached l0)) l0 { l0 with mem := m } :=
  ⟨fun _ run => (prog_relSim _ (Reached.closed l0) h).match_finished_run (rel_start hpc hm) run,
   (prog_relSim _ (Reached.closed l0) h).condTotalRefine detR (rel_start hpc hm)⟩

/-- Reuse the region proofs and checked shared code for total refinement of
the execution from `main` to the first exit from `.text`. The original
execution must be total up to that boundary. -/
theorem unzip_text_total (l0 : Arm64.State) (m : Arm64.Memory)
    (h : Hyps (Reached l0)) (hpc : l0.pc = 0x21b404#64) (hm : MemZ Zc l0.mem m)
    (original : Exec SW inL (fun _ => True) l0) :
    TotalRefine SW SWR inL inR (Rel (Reached l0)) l0 { l0 with mem := m } :=
  ((unzip_text l0 m h hpc hm).2).totalRefine original

/-- At a related end outside `.text`, the two states are the same but x9, x10 and crc32's
    bytes. -/
theorem rel_out {G : Arm64.State → Prop} {l r : Arm64.State} (h : Rel G l r) (ho : inText l.pc = false) :
    MAgree (dec x9x10).1 allF Zc (view l) (view r) := by
  have ag := h.2.1
  change MAgree (C.agr l.pc).1 (C.agr l.pc).2 Zc (view l) (view r) at ag
  rwa [agr_out ho, decF] at ag

end NoCompiler.Unzip.Prog
