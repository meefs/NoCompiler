import NoCompiler.Rel.Symbolic.HandGoal

/-! Bit sums in symbolic terms and one-hot tests on the low 32 bits. -/
namespace NoCompiler.Rel.BitCount

def countBitTerm (t : Tm) : Nat → Tm
  | 0 => .rop .and t (.lit 1)
  | n + 1 => .rop .and (.lit 1) (.sh .srli t (n + 1))

def countWordTerm (t : Tm) : Nat → Tm
  | 0 => countBitTerm t 0
  | n + 1 => .rop .add (countWordTerm t n) (countBitTerm t (n + 1))

def countBitWord (x : Word) : Nat → Word
  | 0 => x &&& 1
  | n + 1 => 1 &&& (x >>> (n + 1))

def countWord (x : Word) : Nat → Word
  | 0 => countBitWord x 0
  | n + 1 => countWord x n + countBitWord x (n + 1)

theorem countBitTerm_W (ρ : Env) (t : Tm) (n : Nat) :
    (countBitTerm t n).W ρ = countBitWord (t.W ρ) n := by
  cases n <;> rfl

theorem countWordTerm_W (ρ : Env) (t : Tm) (n : Nat) :
    (countWordTerm t n).W ρ = countWord (t.W ρ) n := by
  induction n with
  | zero => exact countBitTerm_W ρ t 0
  | succ n ih =>
    simp only [countWordTerm, countWord, Tm.W_rop, evalR, ih, countBitTerm_W]

def rawPopSum (x : Word) : Word := countWord x 31

theorem countWordTerm32_W (ρ : Env) (t : Tm) :
    (countWordTerm t 31).W ρ = rawPopSum (t.W ρ) := countWordTerm_W ρ t 31

theorem rawPopSum8 (x : Word) :
    (rawPopSum x).setWidth 8 = (x.setWidth 32).cpop.setWidth 8 := by
  simp only [rawPopSum, countWord, countBitWord, fun (a b : Word) => BitVec.setWidth_add (i := 8) a b (by decide)]
  bv_decide (config := { timeout := 45 })

theorem oneHot32 (x : BitVec 32) (h : x ≠ 0) :
    (x.cpop == 1#32) = ((x &&& (x - 1#32)) == 0#32) := by
  bv_decide

theorem byteIsOne (x : Word) :
    ((255#64 &&& x) + 18446744073709551615#64 == 0#64) = (x.setWidth 8 == 1#8) := by
  bv_decide

theorem cpopIsOne (x : BitVec 32) : (x.cpop.setWidth 8 == 1#8) = (x.cpop == 1#32) := by
  bv_decide

theorem clearLowest (x : Word) :
    ((4294967295#64 &&& (x &&& (x + 18446744073709551615#64))) == 0#64) =
      ((x.setWidth 32 &&& (x.setWidth 32 - 1#32)) == 0#32) := by
  bv_decide

theorem branchMatches (x : Word) (hnz : (x == 0#64) = false)
    (hwide : (4294967295#64).ult x = false) :
    ((255#64 &&& rawPopSum x) + 18446744073709551615#64 == 0#64) =
      ((4294967295#64 &&& (x &&& (x + 18446744073709551615#64))) == 0#64) := by
  have hnz32 : x.setWidth 32 ≠ 0 := by bv_decide
  rw [byteIsOne, rawPopSum8, cpopIsOne, oneHot32 _ hnz32, clearLowest]

end NoCompiler.Rel.BitCount
