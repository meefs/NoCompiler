import NoCompiler.Rel.Symbolic.Arithmetic.BitCount
import NoCompiler.Machine.Bytes.Packed
open NoCompiler NoCompiler.Rel NoCompiler.Rel.BitCount

private def popOneTest (t : Tm) : Tm :=
  .br .beq (.rop .add (.rop .and (.lit 255) (countWordTerm t 31)) (.lit (-1))) (.lit 0)

private def clearOneTest (t : Tm) : Tm :=
  .br .beq (.rop .and (.lit 0xffffffff) (.rop .and t (.rop .add t (.lit (-1))))) (.lit 0)

private def classify (test : Tm) : Tm :=
  .rop .and (.lit 0xffffffff) (.rop .add (.b2w (.bnot test)) (.lit 1))

private def compareTests (p q : Tm) : Tm :=
  .br .beq (.rop .add (classify p)
    (.rop .mul (.lit (-1)) (classify q))) (.lit 0)

private def compareClassifications (t : Tm) : Tm :=
  compareTests (popOneTest t) (clearOneTest t)

private theorem popOneTest_B (ρ : Env) (t : Tm) :
    (popOneTest t).B ρ = ((255#64 &&& rawPopSum (t.W ρ)) + (-1#64) == 0#64) := by
  unfold popOneTest
  rw [Tm.B_br, Tm.W_rop, Tm.W_rop, countWordTerm32_W]
  rfl

private theorem clearOneTest_B (ρ : Env) (t : Tm) :
    (clearOneTest t).B ρ = ((4294967295#64 &&& (t.W ρ &&& (t.W ρ + (-1#64)))) == 0#64) := rfl

private theorem classify_W (ρ : Env) (test : Tm) :
    (classify test).W ρ = (4294967295#64 &&& (bool64 (!(test.B ρ)) + 1#64)) := rfl


private theorem testsAgree (ρ : Env) (t : Tm)
    (nonzero : (t.W ρ == 0#64) = false) (bounded : (4294967295#64).ult (t.W ρ) = false) :
    (popOneTest t).B ρ = (clearOneTest t).B ρ :=
  (popOneTest_B ρ t).trans ((branchMatches (t.W ρ) nonzero bounded).trans (clearOneTest_B ρ t).symm)

private def classWord (b : Bool) : Word := 4294967295#64 &&& (bool64 (!b) + 1#64)
private def diffClass (a b : Bool) : Bool :=
  (classWord a + (-1 : Word) * classWord b == (0 : Word))
private theorem compareMeaning (ρ : Env) (p q : Tm) :
    (compareTests p q).B ρ = diffClass (p.B ρ) (q.B ρ) := by
  unfold compareTests diffClass classWord
  simp only [Tm.B_br, Tm.W_rop, Tm.W_lit, evalR, evalBr, classify_W]

private theorem diffClassEq (a b : Bool) (h : a = b) : diffClass a b = true := by
  subst b
  exact NoCompiler.Machine.Bytes.Packed.sumCancel (classWord a)

private theorem compareClassifications_B (ρ : Env) (t : Tm)
    (nonzero : (t.W ρ == 0#64) = false) (bounded : (4294967295#64).ult (t.W ρ) = false) :
    (compareClassifications t).B ρ = true :=
  (compareMeaning ρ (popOneTest t) (clearOneTest t)).trans
    (diffClassEq _ _ (testsAgree ρ t nonzero bounded))

theorem voxelOneHot : HandGoal [
    (compareClassifications (.var 0), false),
    (.br .beq (.var 0) (.lit 0), false),
    (.br .bltu (.lit 0xffffffff) (.var 0), false)] := by
  intro ρ h
  have differing := h (compareClassifications (.var 0), false) (List.mem_cons_self ..)
  have nonzero : ((Tm.var 0).W ρ == 0#64) = false :=
    h (.br .beq (.var 0) (.lit 0), false) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have bounded : (4294967295#64).ult ((Tm.var 0).W ρ) = false :=
    h (.br .bltu (.lit 0xffffffff) (.var 0), false)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  exact Bool.false_ne_true (differing.symm.trans (compareClassifications_B ρ (.var 0) nonzero bounded))
