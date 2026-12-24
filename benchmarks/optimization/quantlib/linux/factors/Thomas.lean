import Std

/- Values are bit patterns. Arithmetic operations are opaque deterministic
   functions, allowing rounded operations (including FMA) without any
   associativity, reciprocal or real-arithmetic assumptions. Rows are in
   traversal order, so an indirect traversal is handled by the same proof. -/
namespace Thomas

abbrev Word := BitVec 64

structure Row where
  upperPrev : Word
  lower : Word
  diag : Word

structure Factor where
  beta : Word
  temp : Word

structure Ops where
  -- The fixed a, b and FP controls are captured in these operations.
  -- None corresponds to a rejected pivot.
  first : Word → Option Word
  scale : Word → Word → Word
  temp : Word → Word → Word
  pivot : Word → Word → Word → Option Word
  update : Word → Word → Word → Word → Word
  back : Word → Word → Word → Word

abbrev RHS := Nat → Word
abbrev Sweep := List Factor × List Word

-- Original forward sweep, recording temp and the reciprocal for each row.
def forward (op : Ops) (rhs : RHS) : List Row → Nat → Word → Word → Option Sweep
  | [], _, _, _ => some ([], [])
  | row :: rows, j, prevBeta, prevValue => do
    let t := op.temp row.upperPrev prevBeta
    let b ← op.pivot row.diag t row.lower
    let v := op.update (rhs j) row.lower prevValue b
    let (fs, vs) ← forward op rhs rows (j+1) b v
    return (⟨b,t⟩ :: fs, v :: vs)

def replay (op : Ops) (rhs : RHS) : List Row → Nat → Word → List Factor → List Word
  | row :: rows, j, prevValue, f :: fs =>
    let v := op.update (rhs j) row.lower prevValue f.beta
    v :: replay op rhs rows (j+1) v fs
  | _, _, _, _ => []

-- Success of a fill for one RHS implies a hit works for every new RHS,
-- including arbitrary changes to the incoming solution element.
theorem reuse (op : Ops) (old new : RHS) (rows : List Row)
    (j : Nat) (b x y : Word) (fs : List Factor) (vs : List Word)
    (ok : forward op old rows j b x = some (fs, vs)) :
    forward op new rows j b y = some (fs, replay op new rows j y fs) := by
  induction rows generalizing j b x y fs vs with
  | nil =>
    simp [forward] at ok
    simp [forward, ← ok.1, replay]
  | cons r rs ih =>
    simp only [forward] at ok ⊢
    cases hp : op.pivot r.diag (op.temp r.upperPrev b) r.lower with
    | none => simp [hp] at ok
    | some beta =>
      let v := op.update (old j) r.lower x beta
      cases ht : forward op old rs (j+1) beta v with
      | none => unfold v at ht; simp [hp, ht] at ok
      | some pair =>
        obtain ⟨tailF, tailV⟩ := pair
        have he := ih (j+1) beta v (op.update (new j) r.lower y beta) tailF tailV ht
        unfold v at ht
        simp [hp, ht] at ok
        rw [← ok.1]
        simp [he, replay]

def back (op : Ops) : Word → List Factor → List Word → List Word
  | v, f :: fs, w :: ws =>
    let tail := back op w fs ws
    op.back v f.temp (tail.headD w) :: tail
  | v, _, _ => [v]

-- Return all solution words and the scratch multipliers. The equality
-- includes the first pivot and backward substitution in both directions.
def solve (op : Ops) (diag : Word) (rows : List Row) (rhs : RHS) :
    Option (List Word × List Word) := do
  let beta ← op.first diag
  let x := op.scale (rhs 0) beta
  let (fs, vs) ← forward op rhs rows 1 beta x
  return (back op x fs vs, fs.map Factor.temp)

theorem whole (op : Ops) (diag : Word) (rows : List Row) (old new : RHS)
    (beta : Word) (fs : List Factor) (vs : List Word)
    (init : op.first diag = some beta)
    (fill : forward op old rows 1 beta (op.scale (old 0) beta) = some (fs, vs)) :
    let y := op.scale (new 0) beta
    solve op diag rows new =
      some (back op y fs (replay op new rows 1 y fs), fs.map Factor.temp) := by
  have h := reuse op old new rows 1 beta _ (op.scale (new 0) beta) fs vs fill
  simp [solve, init, h]

#print axioms whole
end Thomas
