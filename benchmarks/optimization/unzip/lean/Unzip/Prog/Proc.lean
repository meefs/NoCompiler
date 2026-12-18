import Unzip.Prog.Final
import Unzip.Prog.Frame
import Unzip.Prog.ProfSegs
open NoCompiler.ISA.RV64
open NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Typed

/-!
# unzip, the whole process

The two processes run on the hardware machine (`NoCompiler.ISA.AArch64.HwStep svc`: fetch from memory, upstream's
evaluator, the kernel's `svc`), with everything but crc32's bytes shared: ld.so, libc, the
kernel, the start-up code. In `.text` (from `main`) the machine is the lowered step of the context
proof (`Main.lean`): memory holds the program there (`CodeIn`: the files' words, `Loaded.lean`),
and no instruction writes it (W^X, `Frame.lean`). Outside `.text` both processes run the same
bytes; that their excursions there (calls into libc, the start-up, the exit) end related is the
environment's hypothesis H-libc.

Result (`unzip_proc`): every finished run of the original process (it stops: exit, fault, halt) is
matched by one of the patched process, the two ends the same but x9, x10 and crc32's bytes
(`PRel`).
-/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.Machine NoCompiler.Core NoCompiler.Rel.Replacement NoCompiler.Unzip
open NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Typed NoCompiler.ISA.AArch64.Adequacy NoCompiler.Deployment NoCompiler.Unzip.Elf
open NoCompiler.ISA.AArch64.Lowering (view)

attribute [local instance] IsaLowering.decR

/-! ## `.text` in memory -/

/-- Memory holds program `c`: at each of its pcs (4-byte aligned) the word of its instruction,
    executable. -/
def CodeIn (c : Word → Option Arm64.Instr) (m : Arm64.Memory) : Prop :=
  ∀ p i, c p = some i → p.toNat % 4 = 0 ∧ m.canExec p 4 = true ∧ Arm64.decode (m.read32 p) = some i

theorem codeIn_of {c : Code} {m : Arm64.Memory} (hl : c.LoadedA m) {p : Word} {i : Arm64.Instr}
    (h : NoCompiler.ISA.AArch64.instrAt c p = some i) :
    p.toNat % 4 = 0 ∧ m.canExec p 4 = true ∧ Arm64.decode (m.read32 p) = some i := by
  unfold NoCompiler.ISA.AArch64.instrAt at h
  cases hf : c.fetch p with
  | none => rw [hf] at h; cases h
  | some w =>
    rw [hf] at h
    obtain ⟨hr, hx⟩ := hl.2 p w hf
    exact ⟨fetch_aligned hl.1 hf, hx, by rw [hr]; exact h⟩

/-- Memory holding the original file holds the original's `.text`. -/
theorem cWL_codeIn (hbd : HBind) {m : Arm64.Memory} (h : NoCompiler.Deployment.Binding.Holds Orig.image 0 (NoCompiler.ISA.AArch64.Rel.view m))
    (hx : NoCompiler.Deployment.Binding.HoldsExec Orig.image 0 m) : CodeIn cWL m := by
  intro p i hc
  unfold cWL at hc
  split at hc
  · rename_i s k hf
    have ⟨⟨⟨ws, hcode, hb⟩, _⟩, _⟩ := NoCompiler.Rel.Replacement.STree.find_some hbd hf
    have hl := NoCompiler.Deployment.Binding.a64Bind_loaded hb h hx (by simp)
    rw [hcode] at hc
    exact codeIn_of hl hc
  · cases hc

/-- Memory holding the patched file holds the patched `.text`. -/
theorem cWR_codeIn (hbd : HBind) {m : Arm64.Memory} (h : NoCompiler.Deployment.Binding.Holds Patched.image 0 (NoCompiler.ISA.AArch64.Rel.view m))
    (hx : NoCompiler.Deployment.Binding.HoldsExec Patched.image 0 m) : CodeIn cWR m := by
  intro p i hc
  unfold cWR at hc
  split at hc
  · rename_i s k hf
    have ⟨⟨_, ⟨ws, hcode, hb⟩⟩, _⟩ := NoCompiler.Rel.Replacement.STree.find_some hbd hf
    have hl := NoCompiler.Deployment.Binding.a64Bind_loaded hb h hx (by simp)
    rw [hcode] at hc
    exact codeIn_of hl hc
  · cases hc

theorem canExec_one {m : Arm64.Memory} {p : Word} {n k : Nat} (h : m.canExec p n = true) (hk : k < n) :
    m.canExec (p + BitVec.ofNat 64 k) 1 = true := by
  have := allPerm_at h k hk
  simpa [Arm64.Memory.canExec, Arm64.Memory.allPerm] using this

/-- What keeps the executable bytes keeps the program. -/
theorem CodeIn.keep {c : Word → Option Arm64.Instr} {m m' : Arm64.Memory} (hc : CodeIn c m)
    (hk : KeepX m m') : CodeIn c m' := by
  intro p i h
  obtain ⟨ha, hx, hd⟩ := hc p i h
  refine ⟨ha, by rw [canExec_congr hk.2]; exact hx, ?_⟩
  have k : ∀ k, k < 4 → m'.read8 (p + BitVec.ofNat 64 k) = m.read8 (p + BitVec.ofNat 64 k) :=
    fun k hk' => hk.1 _ (canExec_one hx hk')
  have e : m'.read32 p = m.read32 p := by
    clear hd hx h
    unfold Arm64.Memory.read32
    have := k 0 (by decide); have := k 1 (by decide); have := k 2 (by decide); have := k 3 (by decide)
    simp_all
  rw [e]; exact hd

/-! ## On `.text`, the machine is the lowered step -/

variable {svc : Arm64.State → Arm64.State}

theorem fetchMem_of {c : Word → Option Arm64.Instr} {m : Arm64.Memory} (hc : CodeIn c m) {p : Word}
    {i : Arm64.Instr} (h : c p = some i) : NoCompiler.ISA.AArch64.fetchMem m p = some i := by
  obtain ⟨ha, hx, hd⟩ := hc p i h
  unfold NoCompiler.ISA.AArch64.fetchMem
  rw [if_neg (fun e => e ha), hx]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact hd

theorem fetchExt_of {c : Word → Option Arm64.Instr} {m : Arm64.Memory} (hc : CodeIn c m) {p : Word}
    {i : Arm64.Instr} (h : c p = some i) : NoCompiler.ISA.AArch64.fetchExt m p = none := by
  obtain ⟨ha, hx, hd⟩ := hc p i h
  unfold NoCompiler.ISA.AArch64.fetchExt
  rw [if_neg (fun e => e ha), hx]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact decodeAll_up hd

theorem access_of_ok {P : Machine.Perm 64} {i : Arm64.Instr} {s : Arm64.State} (hok : NoCompiler.ISA.AArch64.InstrOk P i s) :
    access i s ≠ .none := by
  intro e; unfold NoCompiler.ISA.AArch64.InstrOk at hok; rw [e] at hok; exact hok

/-- A lowered step is a machine step, where memory holds the program. -/
theorem hw_of_ctx {c : Word → Option Arm64.Instr} {P : Machine.Perm 64} {s t : Arm64.State}
    (hc : CodeIn c s.mem) (h : NoCompiler.Rel.Replacement.Ctx.step L c P s t) : NoCompiler.ISA.AArch64.HwStep svc s t := by
  obtain ⟨i, hi, hok, he⟩ := h
  change c s.pc = some i at hi
  change NoCompiler.ISA.AArch64.InstrOk P i s at hok
  change NoCompiler.ISA.AArch64.Lowering.execute i s = some t at he
  unfold NoCompiler.ISA.AArch64.Lowering.execute at he
  split at he
  · rename_i ok
    cases he
    have := NoCompiler.ISA.AArch64.HwStep.decoded (svc := svc) ok.1 (fetchMem_of hc hi)
    rwa [exec_svc (access_of_ok hok)] at this
  · cases he

/-- Where the lowered step can step, the machine's step is that step. -/
theorem ctx_of_hw {c : Word → Option Arm64.Instr} {P : Machine.Perm 64} {s t₁ t : Arm64.State}
    (hc : CodeIn c s.mem) (h₁ : NoCompiler.Rel.Replacement.Ctx.step L c P s t₁) (h : NoCompiler.ISA.AArch64.HwStep svc s t) : NoCompiler.Rel.Replacement.Ctx.step L c P s t := by
  have : t = t₁ := by
    obtain ⟨i, hi, hok, he⟩ := h₁
    change c s.pc = some i at hi
    change NoCompiler.ISA.AArch64.InstrOk P i s at hok
    change NoCompiler.ISA.AArch64.Lowering.execute i s = some t₁ at he
    unfold NoCompiler.ISA.AArch64.Lowering.execute at he
    split at he
    · cases he
      cases h with
      | decoded _ hf => rw [fetchMem_of hc hi] at hf; cases hf; exact exec_svc (access_of_ok hok) svc
      | halt _ hf _ => rw [fetchMem_of hc hi] at hf; cases hf
      | ext _ hf => rw [fetchExt_of hc hi] at hf; cases hf
    · cases he
  subst this; exact h₁

/-- A lowered step keeps the executable bytes (W^X). -/
theorem ctx_keepX {c : Word → Option Arm64.Instr} {P : Machine.Perm 64} {s t : Arm64.State}
    (h : NoCompiler.Rel.Replacement.Ctx.step L c P s t) : KeepX s.mem t.mem := by
  obtain ⟨i, _, hok, he⟩ := h
  change NoCompiler.ISA.AArch64.InstrOk P i s at hok
  change NoCompiler.ISA.AArch64.Lowering.execute i s = some t at he
  unfold NoCompiler.ISA.AArch64.Lowering.execute at he
  split at he
  · cases he; exact exec_keepX (access_of_ok hok)
  · cases he

/-! ## The processes -/

/-- The states the original process reaches from `l0`. -/
inductive PReached (svc : Arm64.State → Arm64.State) (l0 : Arm64.State) : Arm64.State → Prop
  | start : PReached svc l0 l0
  | step {l l' : Arm64.State} : PReached svc l0 l → NoCompiler.ISA.AArch64.HwStep svc l l' → PReached svc l0 l'

theorem PReached.run {l0 l l' : Arm64.State} {D : Arm64.State → Prop} (h : PReached svc l0 l)
    (run : Run (NoCompiler.ISA.AArch64.HwStep svc) D l l') : PReached svc l0 l' := by
  induction run with
  | done => exact h
  | step _ hs _ ih => exact ih (h.step hs)

/-- The original's states the context proof is over: reached by the process, with its `.text`
    in memory. -/
abbrev G (svc : Arm64.State → Arm64.State) (l0 : Arm64.State) (l : Arm64.State) : Prop :=
  PReached svc l0 l ∧ CodeIn cWL l.mem

theorem G.closed (l0 : Arm64.State) : Closed (G svc l0) := fun _ _ g hs =>
  ⟨g.1.step (hw_of_ctx g.2 hs), g.2.keep (ctx_keepX hs)⟩

abbrev running (s : Arm64.State) : Prop := s.status = .Running

/-- Outside `.text`, running: the environment (ld.so, libc, the start-up code, the PLT). -/
abbrev Env (s : Arm64.State) : Prop := running s ∧ inText s.pc = false

/-- The two processes outside `.text`: the same but x9, x10 and crc32's bytes. -/
abbrev Out (l r : Arm64.State) : Prop := MAgree (dec x9x10).1 allF Zc (view l) (view r)

/-- **The obligations**, with their classes. -/
structure PHyps (svc : Arm64.State → Arm64.State) (l0 : Arm64.State) : Prop where
  /-- `.text`'s obligations (`Rel.lean`: H-miss, H-exit, H-cfi, H-crc-loop) over the states the
      process reaches. -/
  text : Hyps (G svc l0)
  /-- H-nofault (original): in `.text` the original's machine step does not fault (its status
      stays `Running`). That every word there is an instruction of the profile is checked by the
      kernel (`prof_text`). -/
  nofault : ∀ l l', G svc l0 l → inL l → NoCompiler.ISA.AArch64.HwStep svc l l' → l'.status = .Running
  /-- H-libc (environment): an excursion outside `.text` from two states the same but x9, x10
      and crc32's bytes ends in two such states, with both `.text`s still in memory. -/
  env : ∀ l r, G svc l0 l → Env l → Out l r → CodeIn cWR r.mem →
    ∀ l', Run (NoCompiler.ISA.AArch64.HwStep svc) Env l l' → ∃ r', Run (NoCompiler.ISA.AArch64.HwStep svc) Env r r' ∧ Out l' r' ∧
      CodeIn cWL l'.mem ∧ CodeIn cWR r'.mem
  /-- H-reenter (CFI): the environment enters `.text` only at a declared point (`reentry`: a
      return site of a call into libc, a function libc calls back). -/
  reenter : ∀ l l', PReached svc l0 l → inText l.pc = false → NoCompiler.ISA.AArch64.HwStep svc l l' →
    inText l'.pc = true → l'.pc ∈ reentry

/-- The relation between the two processes: in `.text`, the context's (`Rel`); outside, `Out`;
    the patched `.text` in the patched process's memory. -/
def PRel (svc : Arm64.State → Arm64.State) (l0 : Arm64.State) (l r : Arm64.State) : Prop :=
  CodeIn cWR r.mem ∧
    ((inText l.pc = true ∧ Rel (G svc l0) l r) ∨ (inText l.pc = false ∧ G svc l0 l ∧ Out l r))

/-- Every declared re-entry point is a row where only x9 and x10 may differ. -/
theorem reentry_rows : reentry.all (fun q => decide (T.row q = some 1536) && NoCompiler.Rel.Replacement.Ctx.okPt C q) = true := by
  decide +kernel

theorem status_eq {l r : Arm64.State} {V : NoCompiler.ISA.AArch64.Lowering.Slot → Bool} {F : FlagBit → Bool}
    {Z : Word → Prop} (ag : MAgree V F Z (view l) (view r)) : l.status = r.status := by
  have := congrArg (fun s : Arm64.State => s.status) ag.aux
  simpa only [view] using this

theorem inL_iff {l : Arm64.State} : inL l ↔ inText l.pc = true ∧ running l := by
  change (inText l.pc = true ∧ decide (l.status = .Running) = true) ↔ _
  simp

theorem instrOk_top {i : Arm64.Instr} {s : Arm64.State} (h : NoCompiler.ISA.AArch64.access i s ≠ .none) :
    NoCompiler.ISA.AArch64.InstrOk (Machine.Perm.top 64) i s := by
  unfold NoCompiler.ISA.AArch64.InstrOk
  split
  · rename_i e; exact h e
  · trivial
  · exact Machine.Perm.top_canRead _ _
  · exact Machine.Perm.top_canWrite _ _

/-- In `.text`, a machine step that does not fault is the original's lowered step: the word is an
    instruction of the profile (`prof_text`), in memory (`CodeIn`). -/
theorem sw_of_hw {l l' : Arm64.State} (hc : CodeIn cWL l.mem) (hin : inL l)
    (hs : NoCompiler.ISA.AArch64.HwStep svc l l') (hr : l'.status = .Running) : SW l l' := by
  obtain ⟨ht, hrun⟩ := inL_iff.mp hin
  by_cases ha : l.pc.toNat % 4 = 0
  · obtain ⟨i, hi, hp⟩ := prof_text ht ha
    have hne := access_ne_of_prof hp l
    have he : l' = NoCompiler.ISA.AArch64.exec i l := by
      cases hs with
      | decoded _ hf => rw [fetchMem_of hc hi] at hf; cases hf; exact exec_svc hne svc
      | halt _ hf _ => rw [fetchMem_of hc hi] at hf; cases hf
      | ext _ hf => rw [fetchExt_of hc hi] at hf; cases hf
    subst he
    refine ⟨i, hi, instrOk_top hne, ?_⟩
    change NoCompiler.ISA.AArch64.Lowering.execute i l = some (NoCompiler.ISA.AArch64.exec i l)
    unfold NoCompiler.ISA.AArch64.Lowering.execute
    rw [if_pos ⟨hrun, hr⟩]
  · exfalso
    cases hs with
    | decoded _ hf => simp [NoCompiler.ISA.AArch64.fetchMem, ha] at hf
    | halt _ _ _ => simp at hr
    | ext _ hf => simp [NoCompiler.ISA.AArch64.fetchExt, ha] at hf

/-- A machine run inside a context segment is a lowered run (H-nofault). -/
theorem runL {l0 : Arm64.State} (h : PHyps svc l0) {DL : Arm64.State → Prop}
    (sub : ∀ u, DL u → inL u) {l l' : Arm64.State} (run : Run (NoCompiler.ISA.AArch64.HwStep svc) DL l l') :
    G svc l0 l → Run SW DL l l' := by
  induction run with
  | done hn => intro _; exact .done hn
  | step hin hs _ ih =>
    intro g
    have hs' := sw_of_hw g.2 (sub _ hin) hs (h.nofault _ _ g (sub _ hin) hs)
    exact .step hin hs' (ih (G.closed l0 _ _ g hs'))

/-- A lowered run of the patched program is a machine run, `.text` staying in memory. -/
theorem runR {DR : Arm64.State → Prop} {r r' : Arm64.State} (run : Run SWR DR r r') :
    CodeIn cWR r.mem → Run (NoCompiler.ISA.AArch64.HwStep svc) DR r r' ∧ CodeIn cWR r'.mem := by
  induction run with
  | done hn => intro hc; exact ⟨.done hn, hc⟩
  | step hin hs _ ih =>
    intro hc
    obtain ⟨rr, hc'⟩ := ih (hc.keep (ctx_keepX hs))
    exact ⟨.step hin (hw_of_ctx hc hs) rr, hc'⟩

/-- Where an excursion enters `.text`, it is at a declared point. -/
theorem env_entry {l0 : Arm64.State} (h : PHyps svc l0) {l l' : Arm64.State}
    (run : Run (NoCompiler.ISA.AArch64.HwStep svc) Env l l') : PReached svc l0 l → Env l → inText l'.pc = true →
    l'.pc ∈ reentry := by
  induction run with
  | done hn => intro _ he; exact absurd he hn
  | @step u u1 _ hin hs rest ih =>
    intro g _ ht
    by_cases he : Env u1
    · exact ih (g.step hs) he ht
    · cases rest with
      | done _ => exact h.reenter u u1 g hin.2 hs ht
      | step hin' _ _ => exact absurd hin' he

theorem rel_entry {l0 l r : Arm64.State} (g : G svc l0 l) (hq : l.pc ∈ reentry) (ag : Out l r) :
    Rel (G svc l0) l r := by
  have := List.all_eq_true.mp reentry_rows _ hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact rel_of g this.1 this.2 (kv_reentry hq) ag

/-- **The two processes simulate each other** (`Core.RelSim` on the machine). -/
theorem proc_relSim (l0 : Arm64.State) (h : PHyps svc l0) :
    RelSim (NoCompiler.ISA.AArch64.HwStep svc) (NoCompiler.ISA.AArch64.HwStep svc) running running (PRel svc l0) (PRel svc l0) where
  dom := fun l r ⟨_, hrel⟩ => by
    rcases hrel with ⟨_, inv⟩ | ⟨_, _, ag⟩
    · show l.status = .Running ↔ r.status = .Running
      rw [status_eq inv.2.1]
    · show l.status = .Running ↔ r.status = .Running
      rw [status_eq ag]
  final := fun _ _ h _ => h
  seg := fun l r ⟨hcR, hrel⟩ hrun => by
    rcases hrel with ⟨ht, inv⟩ | ⟨ht, g, ag⟩
    · -- `.text`: a segment of the context proof
      obtain ⟨DL, DR, hDL, subL, subR, mt⟩ :=
        (prog_relSim (G svc l0) (G.closed l0) h.text).seg l r inv (inL_iff.mpr ⟨ht, hrun⟩)
      refine ⟨DL, DR, hDL, fun u hu => (inL_iff.mp (subL u hu)).2,
        fun u hu => (inL_iff.mp (subR u hu)).2, fun l' run => ?_⟩
      obtain ⟨r', rR, inv'⟩ := mt l' (runL h subL run inv.1)
      obtain ⟨rH, hc'⟩ := runR rR hcR
      refine ⟨r', rH, hc', ?_⟩
      cases ht' : inText l'.pc
      · exact .inr ⟨rfl, inv'.1, rel_out inv' ht'⟩
      · exact .inl ⟨rfl, inv'⟩
    · -- outside: an excursion of the environment (H-libc)
      refine ⟨Env, Env, ⟨hrun, ht⟩, fun u hu => hu.1, fun u hu => hu.1, fun l' run => ?_⟩
      obtain ⟨r', rR, ag', hcL', hcR'⟩ := h.env l r g ⟨hrun, ht⟩ ag hcR l' run
      have g' : G svc l0 l' := ⟨g.1.run run, hcL'⟩
      refine ⟨r', rR, hcR', ?_⟩
      cases ht' : inText l'.pc
      · exact .inr ⟨rfl, g', ag'⟩
      · exact .inl ⟨rfl, rel_entry g' (env_entry h run g.1 ⟨hrun, ht⟩ ht') ag'⟩

/-- **unzip, the whole process.** From two processes the same but crc32's bytes, outside `.text`
    (e.g. at ld.so's entry), each with its file's `.text` in memory: every finished run of the
    original process is matched by a finished run of the patched process, the two ends related
    (`PRel`: the same but x9, x10 and crc32's bytes where they are allowed to differ). Under the
    obligations `PHyps`. -/
theorem unzip_proc (l0 : Arm64.State) (m : Arm64.Memory) (h : PHyps svc l0)
    (hout : inText l0.pc = false) (hm : MemZ Zc l0.mem m) (hL : CodeIn cWL l0.mem)
    (hR : CodeIn cWR m) :
    ∀ l', Run (NoCompiler.ISA.AArch64.HwStep svc) running l0 l' →
      ∃ r', Run (NoCompiler.ISA.AArch64.HwStep svc) running { l0 with mem := m } r' ∧ PRel svc l0 l' r' := by
  intro l' run
  have start : PRel svc l0 l0 { l0 with mem := m } := by
    refine ⟨hR, .inr ⟨hout, ⟨.start, hL⟩, ?_⟩⟩
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun a ha => (hm.bytes a ha).symm, rfl, ?_⟩
    simp only [view, hm.perms]
  exact (proc_relSim l0 h).match_finished_run start run

/-- At the end (both processes stopped), the two states are the same but x9, x10 and crc32's
    bytes, where it stops outside `.text` (`exit`, a fault in libc); in `.text`, but the registers
    the context lets differ there. -/
theorem prel_out {l0 l r : Arm64.State} (h : PRel svc l0 l r) (ho : inText l.pc = false) : Out l r := by
  rcases h.2 with ⟨ht, _⟩ | ⟨_, _, ag⟩
  · rw [ho] at ht; cases ht
  · exact ag

end NoCompiler.Unzip.Prog

namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.Core NoCompiler.Deployment NoCompiler.Unzip.Elf

/-- **unzip, the whole process, from the files.** Both files parse and differ only in crc32's
    bytes; two processes whose memories hold the two files' images (the loader's job) and are
    otherwise the same, started outside `.text`, are related as `unzip_proc` says. -/
theorem unzip_proc_elf (hbd : HBind) :
    NoCompiler.Deployment.ELF.Image.parse Orig.bytes = some Orig.image ∧ NoCompiler.Deployment.ELF.Image.parse Patched.bytes = some Patched.image ∧
    (∀ i, (i < 0xcb0c ∨ 0xcc30 ≤ i) → Orig.bytes.data[i]? = Patched.bytes.data[i]?) ∧
    ∀ (svc : Arm64.State → Arm64.State) (l0 : Arm64.State) (m : Arm64.Memory),
      NoCompiler.Deployment.Binding.Holds Orig.image 0 (NoCompiler.ISA.AArch64.Rel.view l0.mem) → NoCompiler.Deployment.Binding.HoldsExec Orig.image 0 l0.mem →
      NoCompiler.Deployment.Binding.Holds Patched.image 0 (NoCompiler.ISA.AArch64.Rel.view m) → NoCompiler.Deployment.Binding.HoldsExec Patched.image 0 m →
      MemZ Zc l0.mem m → inText l0.pc = false → PHyps svc l0 →
      ∀ l', Core.Run (NoCompiler.ISA.AArch64.HwStep svc) running l0 l' →
        ∃ r', Core.Run (NoCompiler.ISA.AArch64.HwStep svc) running { l0 with mem := m } r' ∧ PRel svc l0 l' r' :=
  ⟨Orig.parsed, Patched.parsed, same_outside,
   fun _ l0 m hL hLx hR hRx hm hout h =>
     unzip_proc l0 m h hout hm (cWL_codeIn hbd hL hLx) (cWR_codeIn hbd hR hRx)⟩

end NoCompiler.Unzip.Prog
