import NoCompiler.Rel.Symbolic.DecSound
import NoCompiler.Logic.Integer.Search

/-
Conditions decided by arithmetic: a path's literals as Presburger constraints over the
integers, refuted by the type checker's decision procedure (`Logic.Query.decide`, whose
answers are checked cutting-plane certificates: `Query.decide_sound`).

Every word atom `a` of the literals' operands (Rel/Norm.lean's linear forms) is an integer
variable `X_a = a.toNat ∈ [0, 2^64)`; an operand `c + Σ k·a` is the integer `E = c + Σ k·X_a`,
equal to the word modulo 2^64. For an operand compared unsigned or signed, variables
`Y = toNat`, `Z = toInt` with `Y ≡ Z ≡ E (mod 2^64)` and their ranges. Then
* `x = y` is `2^64 ∣ E_x − E_y`,
* `x <ᵤ y` is `Y_x < Y_y`, `x < y` is `Z_x < Z_y`.
A condition is decided `true` when the path and its negation are refuted, `false` when the
path and the condition are.
-/
namespace NoCompiler.Rel
open NoCompiler.Logic

def two64 : Int := 2 ^ 64

/-- The operands of a condition (through disjunctions `ite c true d` and conjunctions
    `ite c false d`, `ite c a false`). -/
def opsT : Tm → List Tm
  | .br _ x y => [x, y]
  | .ite c (.blit true) d => opsT c ++ opsT d
  | .ite c (.blit false) d => opsT c ++ opsT d
  | .ite c a (.blit false) => opsT c ++ opsT a
  | .bnot c => opsT c
  | _ => []

/-- The operands of a literal. -/
def opsOf (q : Tm × Bool) : List Tm := opsT q.1

def atomsOf (t : Tm) : List Tm := (lin t).ts.map (·.2)

/-- The summands of a linear form as integer terms, through the atom table `A`. -/
def encTs (A : List Tm) : List (Word × Tm) → Option (List (Int × Nat))
  | [] => some []
  | (k, a) :: r =>
    match A.idxOf? a, encTs A r with
    | some j, some r' => some ((k.toInt, j) :: r')
    | _, _ => none

def encE (A : List Tm) (t : Tm) : Option IExpr :=
  (encTs A (lin t).ts).map fun ts => ⟨(lin t).c.toInt, ts⟩

/-- The tables of a list of literals: atoms, then operands. -/
structure Tables where
  A : List Tm
  T : List Tm

/-- The operand inside a sign extension or low-bit mask (whose atoms also get variables). -/
def inner : Tm → List Tm
  | .rwop .addw u (.lit 0) => atomsOf u
  | .rop .and u (.lit _) | .rop .and (.lit _) u => atomsOf u
  | _ => []

def tables (L : List (Tm × Bool)) : Tables :=
  let T := (L.flatMap opsOf).eraseDups
  let A0 := (T.flatMap atomsOf).eraseDups
  let A1 := (A0 ++ A0.flatMap inner).eraseDups
  ⟨(A1 ++ A1.flatMap inner).eraseDups, T⟩

/-- The first index past the unsigned/signed operand variables; then one signed variable per
    atom (`W_j`, for the sign extensions). -/
def Tables.base (K : Tables) : Nat := K.A.length + 2 * K.T.length
def Tables.size (K : Tables) : Nat := K.base + K.A.length

/-- `Y` (unsigned) and `Z` (signed) variables of operand `t`. -/
def yIdx (K : Tables) (t : Tm) : Option Nat := (K.T.idxOf? t).map fun j => K.A.length + 2 * j
def zIdx (K : Tables) (t : Tm) : Option Nat := (K.T.idxOf? t).map fun j => K.A.length + 2 * j + 1

def cLe (a b : IExpr) : Constr := .le a b
def cLt (a b : IExpr) : Constr := .le (a.add (.lit 1)) b
def cDvd (e : IExpr) : Constr := .dvd (2 ^ 64) e

def defU (e : IExpr) (i : Nat) : Constr :=
  .and (cLe (.lit 0) (.var i)) (.and (cLe (.var i) (.lit (two64 - 1))) (cDvd (e.sub (.var i))))
def defS (e : IExpr) (i : Nat) : Constr :=
  .and (cLe (.lit (-2 ^ 63)) (.var i)) (.and (cLe (.var i) (.lit (2 ^ 63 - 1))) (cDvd (e.sub (.var i))))

/-- One literal as constraints (none for a literal it does not understand). -/
def encLit (K : Tables) : Tm × Bool → List Constr
  | (.br .beq x y, b) =>
    match encE K.A x, encE K.A y with
    | some ex, some ey => [if b then cDvd (ex.sub ey) else .not (cDvd (ex.sub ey))]
    | _, _ => []
  | (.br .bltu x y, b) =>
    match encE K.A x, encE K.A y, yIdx K x, yIdx K y with
    | some ex, some ey, some ix, some iy =>
      [defU ex ix, defU ey iy, if b then cLt (.var ix) (.var iy) else cLe (.var iy) (.var ix)]
    | _, _, _, _ => []
  | (.br .blt x y, b) =>
    match encE K.A x, encE K.A y, zIdx K x, zIdx K y with
    | some ex, some ey, some ix, some iy =>
      [defS ex ix, defS ey iy, if b then cLt (.var ix) (.var iy) else cLe (.var iy) (.var ix)]
    | _, _, _, _ => []
  | _ => []

/-- A literal as constraints, disjunctions `ite c true d` included (`c ∨ d`, and its negation
    `¬c ∧ ¬d`), and conjunctions `ite c false d` (`¬c ∧ d`, and its negation `c ∨ ¬d`; a value
    none of a list, as after a jump table's bound check) and `ite c a false` (`c ∧ a`, as a
    frame's disjointness fact `Gen.disjT`); an assumption `ite c true false` (`Gen.addFact`) is
    `c`. -/
def encF (K : Tables) : Tm → Bool → List Constr
  | .ite c a d, b =>
    if a = .blit true ∧ d = .blit false then encF K c b
    else if a = .blit true then
      if b then [.or (Constr.all (encF K c true)) (Constr.all (encF K d true))]
      else encF K c false ++ encF K d false
    else if a = .blit false then
      if b then encF K c false ++ encF K d true
      else [.or (Constr.all (encF K c true)) (Constr.all (encF K d false))]
    else if d = .blit false then
      if b then encF K c true ++ encF K a true
      else [.or (Constr.all (encF K c false)) (Constr.all (encF K a false))]
    else []
  | .bnot c, b => encF K c (!b)
  | t, b => encLit K (t, b)

def ranges (K : Tables) : List Constr :=
  (List.range K.A.length).map fun j => .and (cLe (.lit 0) (.var j)) (cLe (.var j) (.lit (two64 - 1)))

/-- `k` when `m = 2^k − 1` (`1 ≤ k ≤ 32`): `u & m` is `u` modulo `2^k`. -/
def maskBits (m : Word) : Option Nat :=
  (List.range 33).find? fun k => decide (0 < k) && m == BitVec.ofNat 64 (2 ^ k - 1)

/-- What an atom's own form says: `sext32 u` is `u`'s low 32 bits as a signed value, a mask
    `u & (2^k − 1)` is `u` modulo `2^k`. -/
def extOf (K : Tables) (a : Tm) (j : Nat) : List Constr :=
  let w := K.base + j
  let mask := fun (u : Tm) (m : Word) =>
    match maskBits m, encE K.A u with
    | some k, some eu => [cLe (.var j) (.lit (2 ^ k - 1)), .dvd (2 ^ k) (eu.sub (.var j))]
    | _, _ => []
  match a with
  | .rwop .addw u (.lit 0) =>
    match encE K.A u with
    | some eu => [cLe (.lit (-2 ^ 31)) (.var w), cLe (.var w) (.lit (2 ^ 31 - 1)),
        .dvd (2 ^ 32) (eu.sub (.var w)), cDvd ((IExpr.var j).sub (.var w))]
    | none => []
  | .rop .and u (.lit m) => mask u m
  | .rop .and (.lit m) u => mask u m
  | _ => []

def exts (K : Tables) : List Constr := K.A.zipIdx.flatMap fun (a, j) => extOf K a j

/-- The Presburger query refuting a list of literals. -/
def refuteQuery (L : List (Tm × Bool)) : Query :=
  let K := tables L
  ⟨ranges K ++ exts K ++ L.flatMap (fun q => encF K q.1 q.2), .ff⟩

/-! ### The extended query

Facts about atoms the linear encoding leaves opaque, given their operands: a product of two
32-bit signed values (its range, and the corner `(−2^31)·(−2^31)`), shifts right by a constant
(the quotient by `2^n`, rounded down), the 32-bit operations (32-bit signed results), a mask
`u & ~m`, conditionals and `b2w` (one case per value of the condition), and zero tests of
`or`/`xor`. Tried only when the linear query fails and such an atom occurs: the facts add
variables and case splits. -/

def i32lo : Int := -2 ^ 31
def i32hi : Int := 2 ^ 31 - 1

/-- The 32-bit operations whose result is a sign-extended 32-bit value. -/
def w32Op : RWOp → Bool
  | .adduw | .sh1adduw | .sh2adduw | .sh3adduw => false
  | _ => true

/-- Atoms the extended query has facts for. -/
def xKind : Tm → Bool
  | .sh .srai _ _ | .sh .srli _ _ | .shw .sraiw _ _ | .rop .mul _ _ | .ite .. | .b2w _ => true
  | .shw .srliw _ n => decide (0 < n)
  | .rwop op _ _ => w32Op op
  | .rop .andn _ (.lit _) => true
  | _ => false

/-- The operands an atom's facts are about (they get `Y`/`Z` variables). -/
def xOps : Tm → List Tm
  | .sh .srai u _ | .sh .srli u _ => [u]
  | .rop .mul a b => [a, b]
  | .ite c _ _ | .b2w c => opsT c
  | _ => []

/-- The atoms an atom's facts need: helpers (a sign extension, a 32-bit mask) and the atoms of
    the terms they encode. -/
def xAtoms : Tm → List Tm
  | .shw .sraiw u _ => [.rwop .addw u (.lit 0)]
  | .rwop .sraw u (.lit _) => [.rwop .addw u (.lit 0)]
  | .shw .srliw u _ => [.rop .and u (.lit 0xffffffff)]
  | .rop .andn u (.lit _) => atomsOf u
  | .ite _ a b => atomsOf a ++ atomsOf b
  | _ => []

def xStep (K : Tables) : Tables :=
  let T := (K.T ++ K.A.flatMap xOps).eraseDups
  let A0 := (K.A ++ T.flatMap atomsOf ++ K.A.flatMap xAtoms).eraseDups
  ⟨(A0 ++ A0.flatMap inner).eraseDups, T⟩

def xClose : Nat → Tables → Tables
  | 0, K => K
  | n + 1, K => xClose n (xStep K)

/-- The tables closed under the atoms' operands (six levels of nesting). -/
def tablesX (L : List (Tm × Bool)) : Tables := xClose 6 (tables L)

/-- `w` is the signed value of the word `j` is the unsigned value of. -/
def sgnC (j w : Nat) : List Constr :=
  [cLe (.lit (-2 ^ 63)) (.var w), cLe (.var w) (.lit (2 ^ 63 - 1)), cDvd ((IExpr.var j).sub (.var w))]

/-- `q` is `v` divided by `2^n`, rounded down. -/
def divC (q v n : Nat) : List Constr :=
  [cLe ((IExpr.var q).smul (2 ^ n)) (.var v),
   cLe (.var v) (((IExpr.var q).smul (2 ^ n)).add (.lit (2 ^ n - 1)))]

def eqC (a b : IExpr) : Constr := .and (cLe a b) (cLe b a)

/-- The product `w` of two values `za`, `zb`: when both are 32-bit signed, between
    `(−2^31)(2^31−1)` and `2^62`, and at most `(−2^31)(−2^31+1)` unless both are `−2^31`. -/
def mulC (za zb w : Nat) : Constr :=
  let out := Constr.or (cLt (.var za) (.lit i32lo)) (.or (cLt (.lit i32hi) (.var za))
    (.or (cLt (.var zb) (.lit i32lo)) (cLt (.lit i32hi) (.var zb))))
  .or out (.or
    (.and (cLe (.lit (i32lo * i32hi)) (.var w)) (cLe (.var w) (.lit (i32lo * (i32lo + 1)))))
    (.and (eqC (.var za) (.lit i32lo)) (.and (eqC (.var zb) (.lit i32lo)) (eqC (.var w) (.lit (i32lo * i32lo))))))

/-- What the extended query knows of atom `a` (index `j`, signed variable `w`) from its form. -/
def xBody (K : Tables) (a : Tm) (j : Nat) : List Constr :=
  let w := K.base + j
  match a with
  | .sh .srai u n =>
    match encE K.A u, zIdx K u with
    | some eu, some z => defS eu z :: divC w z n
    | _, _ => []
  | .sh .srli u n =>
    match encE K.A u, yIdx K u with
    | some eu, some y => defU eu y :: divC j y n
    | _, _ => []
  | .shw .sraiw u n =>
    match K.A.idxOf? (.rwop .addw u (.lit 0)) with
    | some i => divC w (K.base + i) n
    | none => []
  | .rwop .sraw u (.lit k) =>
    match K.A.idxOf? (.rwop .addw u (.lit 0)) with
    | some i => divC w (K.base + i) (k.toNat % 32)
    | none => []
  | .shw .srliw u n =>
    match K.A.idxOf? (.rop .and u (.lit 0xffffffff)) with
    | some i => if 0 < n then divC w i n else []
    | none => []
  | .rop .mul x y =>
    match encE K.A x, zIdx K x, encE K.A y, zIdx K y with
    | some ex, some zx, some ey, some zy => [defS ex zx, defS ey zy, mulC zx zy w]
    | _, _, _, _ => []
  | .rop .andn u (.lit m) =>
    if ~~~m = 0 then [eqC (.var j) (.lit 0)] else
    match maskBits (~~~m), encE K.A u with
    | some k, some eu => [cLe (.var j) (.lit (2 ^ k - 1)), .dvd (2 ^ k) (eu.sub (.var j))]
    | _, _ => []
  | .ite c x y =>
    match encE K.A x, encE K.A y with
    | some ex, some ey =>
      [.or (.and (Constr.all (encF K c true)) (cDvd ((IExpr.var j).sub ex)))
           (.and (Constr.all (encF K c false)) (cDvd ((IExpr.var j).sub ey)))]
    | _, _ => []
  | .b2w c =>
    [.or (.and (Constr.all (encF K c true)) (eqC (.var j) (.lit 1)))
         (.and (Constr.all (encF K c false)) (eqC (.var j) (.lit 0)))]
  | _ => []

/-- A 32-bit signed result. -/
def w32C (a : Tm) (w : Nat) : List Constr :=
  let r := [cLe (.lit i32lo) (.var w), cLe (.var w) (.lit i32hi)]
  match a with
  | .rwop op _ _ => if w32Op op then r else []
  | .shw .sraiw .. => r
  | _ => []

/-- What the extended query knows of atom `a` (index `j`). -/
def extX (K : Tables) (a : Tm) (j : Nat) : List Constr :=
  if xKind a then sgnC j (K.base + j) ++ w32C a (K.base + j) ++ xBody K a j else []

def extsX (K : Tables) : List Constr := K.A.zipIdx.flatMap fun (a, j) => extX K a j

def orV : Tm → Option (Tm × Tm)
  | .rop .or u v => some (u, v)
  | _ => none
def xorV : Tm → Option (Tm × Tm)
  | .rop .xor u v => some (u, v)
  | _ => none

/-- `t = 0` as a constraint, an `xor` as its operands' equality. -/
def zeroB (K : Tables) (t : Tm) : Option Constr :=
  match xorV t with
  | some (u, v) =>
    match encE K.A u, encE K.A v with
    | some eu, some ev => some (cDvd (eu.sub ev))
    | _, _ => none
  | none => (encE K.A t).map cDvd

/-- `t = 0` as a constraint, through `or` (both zero) and `xor` (equal operands). -/
def zeroC (K : Tables) : Nat → Tm → Option Constr
  | 0, t => zeroB K t
  | n + 1, t =>
    match orV t with
    | some (u, v) =>
      match zeroC K n u, zeroC K n v with
      | some cu, some cv => some (.and cu cv)
      | _, _ => none
    | none => zeroB K t

/-- A zero test of an `or`/`xor` as constraints. -/
def zeroLit (K : Tables) (q : Tm × Bool) : List Constr :=
  match q.1 with
  | .br .beq t z =>
    if z == .lit 0 && ((orV t).isSome || (xorV t).isSome) then
      match zeroC K 4 t with
      | some c => [if q.2 then c else .not c]
      | none => []
    else []
  | _ => []

def refuteQueryX (L : List (Tm × Bool)) : Query :=
  let K := tablesX L
  ⟨ranges K ++ exts K ++ extsX K ++ L.flatMap (fun q => encF K q.1 q.2 ++ zeroLit K q), .ff⟩

/-- The extended query applies: some atom has facts. -/
def needX (L : List (Tm × Bool)) : Bool := (tables L).A.any xKind

/-- The first literal (the goal, as `decArith1` asks) is an equality: the extended query is
    tried for equalities of values only (a failed search costs much more than a linear one, and
    branch conditions are mostly undecided). -/
def eqGoal (L : List (Tm × Bool)) : Bool :=
  match L with
  | (.br .beq _ _, _) :: _ => true
  | _ => false

/-- The atoms under an atom of the extended kinds (its operands' atoms). -/
def xSub : Tm → List Tm
  | .sh _ u _ | .shw _ u _ => atomsOf u
  | .rop _ u v | .rwop _ u v => atomsOf u ++ atomsOf v
  | _ => []

/-- A comparison of a variable with a constant. -/
def varBound : Tm → Bool
  | .br _ (.var _) (.lit _) | .br _ (.lit _) (.var _) => true
  | _ => false

/-- The goal (first literal) mentions an atom of the extended kinds, or an atom under one, or a
    mask: a branch condition the extended facts can decide (e.g. the parity of a count halved by
    `srli` at a k:1 loop exit). -/
def xGoal (L : List (Tm × Bool)) : Bool :=
  match L with
  | q :: _ =>
    -- a bound on a variable (a shift amount the case split probes, an `ite` condition) is linear:
    -- the extended query is not tried for it
    !varBound q.1 &&
    let X := (tables L).A.filter xKind
    let S := X.flatMap xSub
    (opsOf q).flatMap atomsOf |>.any fun a =>
      xKind a || S.contains a || (inner a).length > 0
  | [] => false

/-- The literals are contradictory (checked by the Presburger procedure). -/
def refutes (L : List (Tm × Bool)) : Bool :=
  Query.decide (refuteQuery L) ||
    ((eqGoal L || xGoal L) && needX L && Query.decide (refuteQueryX L))

/-- A table entry's marker for a refutation by the extended query (a literal that always
    holds). -/
def xMark : Tm × Bool := (.blit true, true)

/-- A table entry's certificates checked against its query. -/
def refCheck (L : List (Tm × Bool)) (cs : List Cert) : Bool :=
  if L.contains xMark then (refuteQueryX L).check cs else (refuteQuery L).check cs

/-- The entry's literals are among `L`'s (the marker aside). -/
def entryIn (e : List (Tm × Bool)) (L : List (Tm × Bool)) : Bool :=
  e.all fun q => q == xMark || L.contains q

/-- Certificates found beforehand (untrusted): the literals refuted and one cutting-plane
    certificate per branch of the query. -/
abbrev RefTable := List (List (Tm × Bool) × List Cert)

/-- A refutation by a certificate from the table, else by the search. The kernel then checks
    certificates instead of running the search. -/
def refutesT (tbl : RefTable) (search : Bool) (L : List (Tm × Bool)) : Bool :=
  -- an entry refutes some of the literals (then all of them are contradictory)
  match tbl.find? (fun e => entryIn e.1 L) with
  | some e => refCheck e.1 e.2
  | none => search && refutes L

/-- The atoms of a literal's operands, and the atoms inside their masks and sign extensions (so
    `a1 = 0` is relevant to `a1 & 3 = 0`). -/
def litAtoms (q : Tm × Bool) : List Tm :=
  let as := (opsOf q).flatMap atomsOf
  as ++ as.flatMap inner

/-- The atoms connected to `as` through the literals of `P` (`n` rounds). -/
def closeAtoms (P : Path) : Nat → List Tm → List Tm
  | 0, as => as
  | n + 1, as =>
    closeAtoms P n (as ++ (P.filter fun q => (litAtoms q).any (as.contains ·)).flatMap litAtoms)

/-- The path literals connected to the goal through shared atoms. -/
def relevant (P : Path) (g : Tm × Bool) : Path :=
  let as := closeAtoms P P.length (litAtoms g)
  P.filter fun q => (litAtoms q).any (as.contains ·)

/-! ## Linear algebra modulo 2^64 -/

/-- The 2-adic valuation (64 for zero). -/
def val2 (x : Word) : Nat := if x = 0 then 64 else (List.range 64).find? (fun i => x.getLsbD i) |>.getD 64

/-- The inverse of an odd word (Newton's iteration). -/
def invOdd (u : Word) : Word := Id.run do
  let mut x := u
  for _ in [0:7] do x := x * (2 - u * x)
  return x

/-- Solve `A x = b` over ℤ/2^64: some solution, or none. Rows are `coeffs ++ [rhs]`. -/
def solveMod (n : Nat) (rows : List (Array Word)) : Option (Array Word) := Id.run do
  let mut rs := rows.toArray
  let mut piv : Array (Nat × Nat) := #[]   -- (row, column)
  let mut r := 0
  for c in [0:n] do
    -- the remaining row with the least valuation in column c
    let mut best : Option Nat := none
    for i in [r:rs.size] do
      let v := val2 (rs[i]!.getD c 0)
      if v < 64 then
        match best with
        | none => best := some i
        | some j => if v < val2 (rs[j]!.getD c 0) then best := some i
    match best with
    | none => pure ()
    | some i =>
      let tmp := rs[i]!; rs := (rs.set! i rs[r]!).set! r tmp
      let p := rs[r]!.getD c 0
      let v := val2 p
      let u := invOdd (p >>> v)
      for j in [0:rs.size] do
        if j != r then
          let e := rs[j]!.getD c 0
          if e != 0 then
            let f := (e >>> v) * u
            rs := rs.set! j ((rs[j]!.zip rs[r]!).map fun (a, b) => a - f * b)
      piv := piv.push (r, c)
      r := r + 1
  -- consistency: zero rows have zero right-hand side
  for i in [r:rs.size] do
    if rs[i]!.getD n 0 != 0 then return none
  let mut x : Array Word := Array.replicate n 0
  for (i, c) in piv.reverse do
    let row := rs[i]!
    let mut rhs := row.getD n 0
    for c' in [c+1:n] do rhs := rhs - row.getD c' 0 * x[c']!
    let p := row.getD c 0
    let v := val2 p
    if v > 0 && rhs.toNat % 2 ^ v != 0 then return none
    x := x.set! c ((rhs >>> v) * invOdd (p >>> v))
  return some x

/-- The linear forms of a register in the samples, as coefficient rows over a common atom list. -/
def coeffOf (l : LinW) (a : Option Tm) : Word :=
  match a with
  | none => l.c
  | some t => ((l.ts.find? (·.2 == t)).map (·.1)).getD 0

/-! ## Equalities modulo 2^64 -/

/-- The equalities (`x = y` as `x − y`) and disequalities of a path. -/
def eqsOf (P : Path) : List LinW := P.filterMap fun q =>
  match q with
  | (.br .beq x y, true) => some ((lin x).sub (lin y))
  | _ => none
def neqsOf (P : Path) : List LinW := P.filterMap fun q =>
  match q with
  | (.br .beq x y, false) => some ((lin x).sub (lin y))
  | _ => none

/-- `Σ c_i · e_i`. -/
def combine (es : List LinW) (cs : List Word) : LinW :=
  (es.zip cs).foldl (fun acc ec => acc.add (ec.1.smul ec.2)) (.lit 0)

/-- `p` is the combination (checked by normal forms). -/
def spanCheck (es : List LinW) (cs : List Word) (p : LinW) : Bool :=
  ((combine es cs).sub p).const? == some 0

/-- Coefficients expressing `p` through `es` (untrusted: `spanCheck` checks them). -/
def inSpan (es : List LinW) (p : LinW) : Option (List Word) := do
  let atoms : List (Option Tm) := none :: ((p :: es).flatMap fun l => l.ts.map (some ·.2)).eraseDups
  let rows := atoms.map fun a => (es.map (coeffOf · a) ++ [coeffOf p a]).toArray
  let x ← solveMod es.length rows
  pure x.toList

def spans (es : List LinW) (p : LinW) : Bool :=
  match inSpan es p with
  | some cs => spanCheck es cs p
  | none => false

/-- An equality decided by the path's equalities modulo 2^64: it follows from them, or with them
    it makes one of the path's disequalities fail. -/
def decLin (P : Path) (c : Tm) : Option Bool :=
  let l := litOf c
  match l.1 with
  | .br .beq x y =>
    let d := (lin x).sub (lin y)
    let es := eqsOf P
    if spans es d then some l.2
    else if (neqsOf P).any (spans (d :: es)) then some (!l.2)
    else none
  | _ => none

/-- A literal whose encoding is a disjunction (`ite c true d`, or its negation). -/
def isDisj (q : Tm × Bool) : Bool :=
  match q.1 with
  | .ite .. => true
  | _ => false

/-- The hypotheses tried in turn: without the disjunctive literals, with one of them, and with
    all of them only when there are at most `allDisj` (each disjunction multiplies the branches a
    refutation needs: a frame's disjointness fact per store, all sharing `sp`, made every undecided
    query on a long path refute with all of them at once). -/
def allDisj : Nat := 2

def hypSets (R : Path) : List Path :=
  let nd := R.filter (!isDisj ·)
  let ds := R.filter isDisj
  if ds.isEmpty then [R] else nd :: ds.map (fun d => nd ++ [d]) ++ (if ds.length ≤ allDisj then [R] else [])

theorem hypSets_sub (R : Path) : ∀ R' ∈ hypSets R, ∀ q ∈ R', q ∈ R := by
  intro R' hR' q hq
  by_cases hds : (R.filter isDisj).isEmpty = true
  · simp only [hypSets, hds, if_true, List.mem_singleton] at hR'; subst hR'; exact hq
  · simp only [hypSets, hds, Bool.false_eq_true, if_false, List.mem_cons, List.mem_append,
      List.mem_map] at hR'
    rcases hR' with (rfl | ⟨d, hd, rfl⟩) | hall
    · exact (List.mem_filter.1 hq).1
    · rcases List.mem_append.1 hq with hq | hq
      · exact (List.mem_filter.1 hq).1
      · simp only [List.mem_singleton] at hq; subst hq; exact (List.mem_filter.1 hd).1
    · split at hall
      · simp only [List.mem_singleton] at hall; subst hall; exact hq
      · simp at hall

/-- A frame's disjointness fact as `Gen.disjT` builds it (three unsigned comparisons in nested
    conjunctions), not a branch condition joined with one. -/
def isFrameFact (q : Tm × Bool) : Bool :=
  match q.1 with
  | .ite (.bnot (.br .bltu _ _)) (.ite (.bnot (.br .bltu _ _)) _ (.blit false)) (.blit false) => q.2
  | _ => false

/-- The relevant literals with the frame facts apart: they are not bridges of the closure (each
    joins a store's base to sp, and would bring every literal on sp to every goal on the base). -/
def relF (P : Path) (l : Tm × Bool) : Path :=
  relevant (P.filter (!isFrameFact ·)) l ++ P.filter isFrameFact

/-- The hypotheses a goal is refuted with: the literals relevant through the operands' atoms;
    with atoms the extended query has facts about (relevance does not follow their operands),
    the whole path too. -/
def hypLists (P : Path) (l : Tm × Bool) : List Path :=
  let R := relF P l
  let Rs := if needX [l] && R.length < P.length then [R, P] else [R]
  -- a frame's disjointness fact (`Gen.disjT`, one per store, on every path) only for a goal that
  -- names all its atoms (the store's base and sp), and the relevant literals without the
  -- disjunctive ones tried first: each disjunction multiplies the cases of a refutation, and most
  -- goals do not need them (q7_to_q15's Stage 1, the same queries: 92 s in the entry segment and
  -- over 1500 s in all with the facts in every refutation; 50 s and 508 s with this and `relF`,
  -- 37 s and 440 s before the facts were on the path)
  let as := litAtoms l
  let keep := fun q => !isFrameFact q || (litAtoms q).all (as.contains ·)
  let Rs := Rs.map (·.filter keep)
  if R.any (fun q => isDisj q && keep q) then R.filter (!isDisj ·) :: Rs else Rs

/-- Arithmetic decision: the syntactic lookup first, then refutation. -/
def decArith1Using (linSearch : Bool) (ref : List (Tm × Bool) → Bool)
    (P : Path) (c : Tm) : Option Bool :=
  match Path.lookup P c with
  | some b => some b
  | none =>
  match (if linSearch then decLin P c else none) with
  | some b => some b
  | none =>
    let l := litOf c
    if (opsOf l).isEmpty then none else
    -- one query with the relevant literals (the table keeps minimal cores of them, which the
    -- kernel's lookup `refutesV` accepts for any superset)
    let Rs := hypLists P l
    if Rs.any (fun R => ref ((l.1, !l.2) :: R)) then some true
    else if Rs.any (fun R => ref ((l.1, l.2) :: R)) then some false
    else none

abbrev decArith1 := decArith1Using true

/-! ## Case split on a shift amount

A shift by a variable amount is not Presburger; when the path bounds the amount's variable to
a few values (at most 65), each value is decided apart: the variable replaced by the constant
and the terms normalised (the shifts become shifts by constants, whose facts the extended
query has). Every case must give the same answer; a case whose path normalises to a false
literal is impossible and gives none. -/

/-- Substitute a constant for a word variable. -/
def substVar (v : Nat) (k : Word) : Tm → Tm
  | .var i => if i = v then .lit k else .var i
  | .rop op a b => .rop op (substVar v k a) (substVar v k b)
  | .rwop op a b => .rwop op (substVar v k a) (substVar v k b)
  | .uop op a => .uop op (substVar v k a)
  | .sh op a n => .sh op (substVar v k a) n
  | .shw op a n => .shw op (substVar v k a) n
  | .ld op m a => .ld op (substVar v k m) (substVar v k a)
  | .b2w c => .b2w (substVar v k c)
  | .br op a b => .br op (substVar v k a) (substVar v k b)
  | .bnot c => .bnot (substVar v k c)
  | .ite c a b => .ite (substVar v k c) (substVar v k a) (substVar v k b)
  | .st w m a x => .st w (substVar v k m) (substVar v k a) (substVar v k x)
  | .uf f a b c => .uf f (substVar v k a) (substVar v k b) (substVar v k c)
  | t => t

def tmVars : Tm → List Nat
  | .var i => [i]
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => tmVars a ++ tmVars b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => tmVars a
  | .st _ m a x | .ite m a x | .uf _ m a x => tmVars m ++ tmVars a ++ tmVars x
  | _ => []

/-- The variables of the shift amounts that are not constants. -/
def amtVars : Tm → List Nat
  | .rop op a b =>
    (match op, b with
     | .sll, .lit _ | .srl, .lit _ | .sra, .lit _ => []
     | .sll, _ | .srl, _ | .sra, _ => tmVars b
     | _, _ => []) ++ amtVars a ++ amtVars b
  | .rwop op a b =>
    (match op, b with
     | .sllw, .lit _ | .srlw, .lit _ | .sraw, .lit _ => []
     | .sllw, _ | .srlw, _ | .sraw, _ => tmVars b
     | _, _ => []) ++ amtVars a ++ amtVars b
  | .br _ a b | .ld _ a b => amtVars a ++ amtVars b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => amtVars a
  | .st _ m a x | .ite m a x | .uf _ m a x => amtVars m ++ amtVars a ++ amtVars x
  | _ => []

def litInts : Tm → List Int
  | .lit k => [k.toInt]
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => litInts a ++ litInts b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => litInts a
  | .st _ m a x | .ite m a x | .uf _ m a x => litInts m ++ litInts a ++ litInts x
  | _ => []

/-- Candidate bounds: the path's small constants (and their neighbours), and the shift widths. -/
def bndCands (P : Path) : List Int :=
  let ks := (P.flatMap fun q => litInts q.1).filter fun k => -64 ≤ k && k ≤ 64
  (ks.flatMap (fun k => [k - 1, k, k + 1]) ++ [0, 31, -31, 32, -32, 63, -63, 64, -64]).eraseDups

def smallInt (k : Int) : Bool := -66 ≤ k && k ≤ 66

/-- Insertion sort, structural: the kernel reduces it (`List.mergeSort` is well-founded
    recursion, on which `decide +kernel` gets stuck). The candidate lists are short. -/
def isort (le : Int → Int → Bool) : List Int → List Int
  | [] => []
  | x :: xs =>
    let rec ins : List Int → List Int
      | [] => [x]
      | y :: ys => if le x y then x :: y :: ys else y :: ins ys
    ins (isort le xs)

/-- The greatest candidate the variable is shown to be at least. -/
def lowerOf (dec : Path → Tm → Option Bool) (P : Path) (v : Nat) : Option Int :=
  (isort (fun a b => b ≤ a) (bndCands P)).find? fun k =>
    smallInt k && dec P (.br .blt (.var v) (.lit (BitVec.ofInt 64 k))) == some false

/-- The least candidate the variable is shown to be at most. -/
def upperOf (dec : Path → Tm → Option Bool) (P : Path) (v : Nat) : Option Int :=
  (isort (fun a b => a ≤ b) (bndCands P)).find? fun k =>
    smallInt k && dec P (.br .blt (.lit (BitVec.ofInt 64 k)) (.var v)) == some false

/-- A literal normalised to the constant it is not. -/
def falseLit (q : Tm × Bool) : Bool :=
  match q.1 with
  | .blit x => x != q.2
  | _ => false

/-- One case: `none` if undecided, `some none` if impossible, `some (some b)` if decided `b`. -/
def caseRes (dec : Path → Tm → Option Bool) (P : Path) (c : Tm) (v : Nat) (k : Int) :
    Option (Option Bool) :=
  let w := BitVec.ofInt 64 k
  let P' := P.map fun q => (norm (substVar v w q.1), q.2)
  if P'.any falseLit then some none
  else (dec P' (norm (substVar v w c))).map some

/-- The cases in turn: the first decided one gives the answer, which the others agree with. -/
def splitGo (dec : Path → Tm → Option Bool) (P : Path) (c : Tm) (v : Nat) :
    List Int → Option Bool → Option Bool
  | [], r => r
  | k :: ks, r =>
    match caseRes dec P c v k with
    | none => none
    | some none => splitGo dec P c v ks r
    | some (some b) =>
      match r with
      | none => splitGo dec P c v ks (some b)
      | some b' => if b == b' then splitGo dec P c v ks r else none

def splitOn (dec : Path → Tm → Option Bool) (P : Path) (c : Tm) (v : Nat) : Option Bool :=
  match lowerOf dec P v, upperOf dec P v with
  | some lo, some hi =>
    if hi < lo || 64 < hi - lo then none
    else splitGo dec P c v ((List.range ((hi - lo).toNat + 1)).map fun (i : Nat) => lo + (i : Int)) none
  | _, _ => none

/-- Split on the first shift-amount variable of the condition that gives an answer. -/
def decSplit (dec : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option Bool :=
  (amtVars c).eraseDups.findSome? (splitOn dec P c)

/-- Replace `ite c a b` by `a` (`v` true) or `b` (`v` false) for the condition `c`. -/
def iteFix (c : Tm) (v : Bool) : Tm → Tm
  | .ite d a b =>
    if d == c then (if v then iteFix c v a else iteFix c v b)
    else .ite (iteFix c v d) (iteFix c v a) (iteFix c v b)
  | .rop op a b => .rop op (iteFix c v a) (iteFix c v b)
  | .rwop op a b => .rwop op (iteFix c v a) (iteFix c v b)
  | .uop op a => .uop op (iteFix c v a)
  | .sh op a n => .sh op (iteFix c v a) n
  | .shw op a n => .shw op (iteFix c v a) n
  | .ld op m a => .ld op (iteFix c v m) (iteFix c v a)
  | .b2w d => if d == c then .lit (bool64 v) else .b2w (iteFix c v d)
  | .br op a b => .br op (iteFix c v a) (iteFix c v b)
  | .bnot d => .bnot (iteFix c v d)
  | .st w m a x => .st w (iteFix c v m) (iteFix c v a) (iteFix c v x)
  | .uf f a b d => .uf f (iteFix c v a) (iteFix c v b) (iteFix c v d)
  | t => t

/-- The conditions of the `ite`s and `b2w`s in a term. -/
def itesOf : Tm → List Tm
  | .ite d a b => d :: (itesOf d ++ itesOf a ++ itesOf b)
  | .b2w d => d :: itesOf d
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => itesOf a ++ itesOf b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .bnot a => itesOf a
  | .st _ m a x | .uf _ m a x => itesOf m ++ itesOf a ++ itesOf x
  | _ => []

/-- Fix the `ite`s whose conditions the path decides (so that a term the path has simplified, say
    `sllw x s` under `0 < s`, and its unsimplified copy `sllw x (max s 0)` become one atom). -/
def iteSimp (dec : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option (Path × Tm) :=
  let ds := ((c :: P.map (·.1)).flatMap itesOf).eraseDups
  let fx := ds.filterMap fun d => (dec P d).map (d, ·)
  if fx.isEmpty then none else
  let f := fun t => norm (fx.foldl (fun t dv => iteFix dv.1 dv.2 t) t)
  some (P.map fun q => (f q.1, q.2), f c)

/-- Replace the term `t0` (an `ite`) by `r` wherever it occurs. -/
def iteTo (t0 r : Tm) (t : Tm) : Tm :=
  if t = t0 then r else
  match t with
  | .ite d a b => .ite (iteTo t0 r d) (iteTo t0 r a) (iteTo t0 r b)
  | .rop op a b => .rop op (iteTo t0 r a) (iteTo t0 r b)
  | .rwop op a b => .rwop op (iteTo t0 r a) (iteTo t0 r b)
  | .uop op a => .uop op (iteTo t0 r a)
  | .sh op a n => .sh op (iteTo t0 r a) n
  | .shw op a n => .shw op (iteTo t0 r a) n
  | .ld op m a => .ld op (iteTo t0 r m) (iteTo t0 r a)
  | .b2w d => .b2w (iteTo t0 r d)
  | .br op a b => .br op (iteTo t0 r a) (iteTo t0 r b)
  | .bnot d => .bnot (iteTo t0 r d)
  | .st w m a x => .st w (iteTo t0 r m) (iteTo t0 r a) (iteTo t0 r x)
  | .uf f a b d => .uf f (iteTo t0 r a) (iteTo t0 r b) (iteTo t0 r d)
  | t => t

/-- The `ite` terms in a term. -/
def itesT : Tm → List Tm
  | .ite d a b => .ite d a b :: (itesT d ++ itesT a ++ itesT b)
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => itesT a ++ itesT b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => itesT a
  | .st _ m a x | .uf _ m a x => itesT m ++ itesT a ++ itesT x
  | _ => []

/-- An `ite` of two words that the path shows equal where the condition does not pick the first
    (then the `ite` is the first), or where it does (then the second): `max s 0` under `s ≤ 0`. -/
def collOf (dec : Path → Tm → Option Bool) (P : Path) : Tm → Option (Tm × Tm)
  | .ite d a b =>
    if a.isW && b.isW then
      if dec (P ++ [(d, false)]) (.br .beq a b) == some true then some (.ite d a b, a)
      else if dec (P ++ [(d, true)]) (.br .beq a b) == some true then some (.ite d a b, b)
      else none
    else none
  | _ => none

/-- Collapse the `ite`s whose branches the path shows equal where it matters. -/
def iteColl (dec : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option (Path × Tm) :=
  let rs := ((c :: P.map (·.1)).flatMap itesT).eraseDups.filterMap (collOf dec P)
  if rs.isEmpty then none else
  let f := fun t => norm (rs.foldl (fun t tr => iteTo tr.1 tr.2 t) t)
  some (P.map fun q => (f q.1, q.2), f c)

/-- `iteSimp`, then `iteColl`. -/
def itePrep (dec : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option (Path × Tm) :=
  match iteSimp dec P c with
  | some (P1, c1) =>
    match iteColl dec P1 c1 with
    | some r => some r
    | none => some (P1, c1)
  | none => iteColl dec P c

/-- Past this many `ite` occurrences in a query, `decArithWith` skips the `ite` preparation. -/
def iteLimit : Nat := 128

/-- Arithmetic decision: the `ite`s the path decides fixed and those it collapses replaced
    first, then with the case split on shift amounts. -/
def decArithCore (ref : List (Tm × Bool) → Bool) (P : Path) (c : Tm) : Option Bool :=
  let plain := fun (P : Path) (c : Tm) =>
    match decArith1 ref P c with
    | some b => some b
    | none => decSplit (decArith1 ref) P c
  -- with `ite`s, the simplified goal first (the unsimplified one is weaker and, when the extended
  -- query fails on it, costly)
  if ((c :: P.map (·.1)).flatMap itesOf).isEmpty then plain P c else
  -- many `ite`s (a cmp/csel min or max chain, a tree that doubles per step): the preparation
  -- decides each one against the whole path, so its cost grows with the tree; skip it
  if ((c :: P.map (·.1)).flatMap itesOf).length > iteLimit then plain P c else
  match itePrep (decArith1 ref) P c with
  -- the path's disjunctive literals kept as they are (an assumption such as a frame's
  -- disjointness fact, whose prepared form the encoding may no longer read), those whose atoms
  -- all occur in the goal: a frame fact per store (`b + k` against sp) would otherwise join every
  -- query on `b`, each doubling the cases of an undecided one (q7_to_q15's entry segment: 229 s,
  -- 90 s without them)
  | some (P', c') =>
    let as := litAtoms (litOf c')
    plain (P' ++ P.filter (fun q => isDisj q && (litAtoms q).all (as.contains ·))) c'
  | none => plain P c

/-- A path literal that equates a word term with a constant: `a == k`, or its normal form
    `u + c == 0` (`u` is `-c`). -/
def eqOf : Tm × Bool → Option (Tm × Word)
  | (.br .beq a (.lit k), true) =>
    match a with
    | .lit _ => none
    | .rop .add u (.lit c) =>
      if k = 0 ∧ u.isW then some (u, 0 - c) else if a.isW then some (a, k) else none
    | a => if a.isW then some (a, k) else none
  | _ => none

/-- The condition with every term the path equates with a constant replaced by it (a bitwise
    form of a value the path fixes, as a jump table's case leaves, folds to a constant). -/
def substEqs (P : Path) (c : Tm) : Tm :=
  norm ((P.filterMap eqOf).foldl (fun t e => replaceTm e.1 (.lit e.2) t) c)

/-- `decArithCore`, then, if it is undecided, on the condition with the path's equalities
    substituted. -/
def decArithWith (ref : List (Tm × Bool) → Bool) (P : Path) (c : Tm) : Option Bool :=
  match decArithCore ref P c with
  | some b => some b
  | none =>
    let c' := substEqs P c
    if c' = c then none else decArithCore ref P c'

/-- The cheap tier: the path's literal, its equalities (`decLin`), then one refutation of the
    goal's negation, but no case split (`decSplit`) and no `ite` preparation. For an explorer's
    forks and alias checks, where `none` only costs a path. -/
def decFast : Path → Tm → Option Bool := decArith1 refutes

def decArith : Path → Tm → Option Bool := decArithWith refutes

/-! ## Soundness -/

/-- The integer valuation of the tables under `ρ`; variables past the tables take `fb`'s values
    (shifted down), so other constraints can be added above them. -/
def ival (ρ : Env) (K : Tables) (fb : Val) : Val := fun v =>
  if v < K.A.length then
    match K.A[v]? with | some a => ((a.W ρ).toNat : Int) | none => 0
  else if v < K.base then
    match K.T[(v - K.A.length) / 2]? with
    | some t => if (v - K.A.length) % 2 = 0 then ((t.W ρ).toNat : Int) else (t.W ρ).toInt
    | none => 0
  else if v < K.size then
    match K.A[v - K.base]? with | some a => (a.W ρ).toInt | none => 0
  else fb (v - K.size)

def sumN (ρ : Env) : List (Word × Tm) → Nat
  | [] => 0
  | (k, a) :: r => k.toNat * (a.W ρ).toNat + sumN ρ r

theorem evalT_toNat (ρ : Env) : ∀ ts : List (Word × Tm),
    (LinW.evalT ρ ts).toNat = sumN ρ ts % 2 ^ 64
  | [] => by simp [LinW.evalT, sumN]
  | (k, a) :: r => by
    simp only [LinW.evalT, sumN, BitVec.toNat_add, BitVec.toNat_mul, evalT_toNat ρ r]
    rw [Nat.add_mod_mod, Nat.mod_add_mod]

theorem idx_get {A : List Tm} {a : Tm} {j : Nat} (h : A.idxOf? a = some j) : A[j]? = some a := by
  obtain ⟨hj, e, _⟩ := List.idxOf?_eq_some_iff.1 h
  rw [List.getElem?_eq_getElem hj, e]

theorem idx_lt {A : List Tm} {a : Tm} {j : Nat} (h : A.idxOf? a = some j) : j < A.length := by
  obtain ⟨hj, _, _⟩ := List.idxOf?_eq_some_iff.1 h; exact hj

/-- A word's signed value differs from its unsigned one by a multiple of 2^64 (coefficients and
    constants are encoded signed: `−8`, not `2^64 − 8`, which keeps the search's numbers small). -/
theorem toInt_toNat (k : Word) : ∃ c : Int, k.toInt = (k.toNat : Int) - two64 * c := by
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · exact ⟨0, by simp⟩
  · exact ⟨1, by unfold two64; simp⟩

theorem encTs_eval (ρ : Env) {fb : Val} (K : Tables) : ∀ (ts : List (Word × Tm)) (r : List (Int × Nat)),
    encTs K.A ts = some r →
      ∃ c : Int, (r.map fun t => t.1 * ival ρ K fb t.2).sum = (sumN ρ ts : Int) + two64 * c
  | [], r, h => by simp [encTs] at h; subst h; exact ⟨0, by simp [sumN]⟩
  | (k, a) :: ts, r, h => by
    simp only [encTs] at h
    split at h
    · rename_i j r' hj hr
      cases h
      have hv : ival ρ K fb j = ((a.W ρ).toNat : Int) := by
        simp only [ival, idx_lt hj, if_true, idx_get hj]
      obtain ⟨c, hc⟩ := encTs_eval ρ (fb := fb) K ts r' hr
      obtain ⟨c0, hc0⟩ := toInt_toNat k
      refine ⟨c - c0 * ((a.W ρ).toNat : Int), ?_⟩
      simp only [List.map_cons, List.sum_cons, hv, hc, hc0, sumN]
      push_cast; grind
    · cases h

theorem encE_eval (ρ : Env) {fb : Val} (K : Tables) {t : Tm} {e : IExpr} (h : encE K.A t = some e) :
    e.eval (ival ρ K fb) % two64 = ((t.W ρ).toNat : Int) % two64 := by
  unfold encE at h
  cases hts : encTs K.A (lin t).ts with
  | none => rw [hts] at h; cases h
  | some r =>
    rw [hts] at h; cases h
    obtain ⟨c, hc⟩ := encTs_eval ρ (fb := fb) K _ r hts
    obtain ⟨c0, hc0⟩ := toInt_toNat (lin t).c
    have h1 : IExpr.eval (ival ρ K fb) ⟨(lin t).c.toInt, r⟩ =
        (((lin t).c.toNat + sumN ρ (lin t).ts : Nat) : Int) + two64 * (c - c0) := by
      unfold IExpr.eval; rw [hc, hc0]; push_cast; grind
    have h2 : (t.W ρ).toNat = ((lin t).c.toNat + sumN ρ (lin t).ts) % 2 ^ 64 := by
      rw [← lin_eval, LinW.eval, BitVec.toNat_add, evalT_toNat, Nat.add_mod_mod]
    rw [h1, h2, Int.add_mul_emod_self_left, Int.natCast_emod]; unfold two64
    rw [show ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ 64 from rfl, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]

theorem idx_T {K : Tables} {t : Tm} {j : Nat} (h : K.T.idxOf? t = some j) : K.T[j]? = some t :=
  idx_get h

theorem yIdx_val (ρ : Env) {fb : Val} {K : Tables} {t : Tm} {i : Nat} (h : yIdx K t = some i) :
    ival ρ K fb i = ((t.W ρ).toNat : Int) := by
  unfold yIdx at h
  cases hj : K.T.idxOf? t with
  | none => rw [hj] at h; cases h
  | some j =>
    rw [hj] at h; cases h
    have e1 : (K.A.length + 2 * j - K.A.length) / 2 = j := by omega
    have e2 : (K.A.length + 2 * j - K.A.length) % 2 = 0 := by omega
    have hn : ¬ (K.A.length + 2 * j < K.A.length) := by omega
    have hb : K.A.length + 2 * j < K.base := by have := idx_lt hj; unfold Tables.base; omega
    simp only [ival, hn, if_false, hb, e1, e2, idx_T hj, if_true]

theorem zIdx_val (ρ : Env) {fb : Val} {K : Tables} {t : Tm} {i : Nat} (h : zIdx K t = some i) :
    ival ρ K fb i = (t.W ρ).toInt := by
  unfold zIdx at h
  cases hj : K.T.idxOf? t with
  | none => rw [hj] at h; cases h
  | some j =>
    rw [hj] at h; cases h
    have e1 : (K.A.length + 2 * j + 1 - K.A.length) / 2 = j := by omega
    have e2 : (K.A.length + 2 * j + 1 - K.A.length) % 2 = 1 := by omega
    have hn : ¬ (K.A.length + 2 * j + 1 < K.A.length) := by omega
    have hb : K.A.length + 2 * j + 1 < K.base := by have := idx_lt hj; unfold Tables.base; omega
    simp only [ival, hn, if_false, hb, if_true, e1, e2, idx_T hj]; rfl

theorem dvd_ev (ι : Val) (e : IExpr) : (cDvd e).holds ι ↔ e.eval ι % two64 = 0 := by
  unfold cDvd Constr.holds Constr.eval two64
  rw [decide_eq_true_iff]; rfl
theorem le_ev (ι : Val) (a b : IExpr) : (cLe a b).holds ι ↔ a.eval ι ≤ b.eval ι := by
  unfold cLe Constr.holds Constr.eval
  rw [decide_eq_true_iff]
theorem lt_ev (ι : Val) (a b : IExpr) : (cLt a b).holds ι ↔ a.eval ι < b.eval ι := by
  unfold cLt Constr.holds Constr.eval
  rw [decide_eq_true_iff, IExpr.eval_add, IExpr.eval_lit]; omega
theorem and_ev (ι : Val) (a b : Constr) : (Constr.and a b).holds ι ↔ a.holds ι ∧ b.holds ι := by
  unfold Constr.holds; simp only [Constr.eval, Bool.and_eq_true]
theorem not_ev (ι : Val) (a : Constr) : (Constr.not a).holds ι ↔ ¬ a.holds ι := by
  unfold Constr.holds; simp only [Constr.eval, Bool.not_eq_true']; cases a.eval ι <;> simp

theorem defU_holds (ρ : Env) {fb : Val} {K : Tables} {t : Tm} {e : IExpr} {i : Nat} (he : encE K.A t = some e)
    (hi : yIdx K t = some i) : (defU e i).holds (ival ρ K fb) := by
  have h1 := encE_eval ρ (fb := fb) K he
  have h2 := yIdx_val ρ (fb := fb) hi
  have hl := (t.W ρ).isLt
  unfold defU
  rw [and_ev, and_ev, le_ev, le_ev, dvd_ev, IExpr.eval_sub, IExpr.eval_var, IExpr.eval_lit,
    IExpr.eval_lit, h2]
  unfold two64 at *
  refine ⟨by omega, by omega, by omega⟩

theorem defS_holds (ρ : Env) {fb : Val} {K : Tables} {t : Tm} {e : IExpr} {i : Nat} (he : encE K.A t = some e)
    (hi : zIdx K t = some i) : (defS e i).holds (ival ρ K fb) := by
  have h1 := encE_eval ρ (fb := fb) K he
  have h2 := zIdx_val ρ (fb := fb) hi
  have hl := (t.W ρ).isLt
  have hz := BitVec.toInt_eq_toNat_cond (t.W ρ)
  unfold defS
  rw [and_ev, and_ev, le_ev, le_ev, dvd_ev, IExpr.eval_sub, IExpr.eval_var, IExpr.eval_lit,
    IExpr.eval_lit, h2]
  unfold two64 at *
  split at hz <;> (refine ⟨by omega, by omega, by omega⟩)

theorem word_eq_iff (x y : Word) : x = y ↔ ((x.toNat : Int) - y.toNat) % two64 = 0 := by
  have := x.isLt; have := y.isLt
  unfold two64
  constructor
  · intro h; subst h; simp
  · intro h; apply BitVec.eq_of_toNat_eq; omega

theorem encLit_holds (ρ : Env) {fb : Val} (K : Tables) (q : Tm × Bool) (hq : q.1.B ρ = q.2) :
    ∀ p ∈ encLit K q, p.holds (ival ρ K fb) := by
  intro p hp
  rcases q with ⟨t, b⟩
  cases t with
  | br op x y =>
    simp only [Tm.B_br] at hq
    cases op with
    | beq =>
      simp only [encLit] at hp
      cases hx : encE K.A x with
      | none => simp [hx] at hp
      | some ex =>
      cases hy : encE K.A y with
      | none => simp [hx, hy] at hp
      | some ey =>
      simp only [hx, hy, List.mem_singleton] at hp; subst hp
      have h1 := encE_eval ρ (fb := fb) K hx; have h2 := encE_eval ρ (fb := fb) K hy
      simp only [evalBr] at hq
      have key : (x.W ρ = y.W ρ) ↔ (cDvd (ex.sub ey)).holds (ival ρ K fb) := by
        rw [word_eq_iff, dvd_ev, IExpr.eval_sub]; unfold two64 at *; omega
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        rw [not_ev, ← key]; intro hc; simp [hc] at hq
      · simp only [ite_true]
        rw [← key]; simpa using hq
    | bltu =>
      simp only [encLit] at hp
      cases hx : encE K.A x with
      | none => simp [hx] at hp
      | some ex =>
      cases hy : encE K.A y with
      | none => simp [hx, hy] at hp
      | some ey =>
      cases hix : yIdx K x with
      | none => simp [hx, hy, hix] at hp
      | some ix =>
      cases hiy : yIdx K y with
      | none => simp [hx, hy, hix, hiy] at hp
      | some iy =>
      simp only [hx, hy, hix, hiy, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact defU_holds ρ hx hix
      · exact defU_holds ρ hy hiy
      · simp only [evalBr] at hq
        have vx := yIdx_val ρ (fb := fb) hix; have vy := yIdx_val ρ (fb := fb) hiy
        cases b
        · simp only [Bool.false_eq_true, ite_false]
          rw [le_ev, IExpr.eval_var, IExpr.eval_var, vx, vy]
          simp [BitVec.ult] at hq; omega
        · simp only [ite_true]
          rw [lt_ev, IExpr.eval_var, IExpr.eval_var, vx, vy]
          simp [BitVec.ult] at hq; omega
    | blt =>
      simp only [encLit] at hp
      cases hx : encE K.A x with
      | none => simp [hx] at hp
      | some ex =>
      cases hy : encE K.A y with
      | none => simp [hx, hy] at hp
      | some ey =>
      cases hix : zIdx K x with
      | none => simp [hx, hy, hix] at hp
      | some ix =>
      cases hiy : zIdx K y with
      | none => simp [hx, hy, hix, hiy] at hp
      | some iy =>
      simp only [hx, hy, hix, hiy, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact defS_holds ρ hx hix
      · exact defS_holds ρ hy hiy
      · simp only [evalBr] at hq
        have vx := zIdx_val ρ (fb := fb) hix; have vy := zIdx_val ρ (fb := fb) hiy
        cases b
        · simp only [Bool.false_eq_true, ite_false]
          rw [le_ev, IExpr.eval_var, IExpr.eval_var, vx, vy]
          simp [BitVec.slt] at hq; omega
        · simp only [ite_true]
          rw [lt_ev, IExpr.eval_var, IExpr.eval_var, vx, vy]
          simp [BitVec.slt] at hq; omega
    | _ => simp [encLit] at hp
  | _ => simp [encLit] at hp

theorem encF_holds (ρ : Env) {fb : Val} (K : Tables) :
    ∀ (t : Tm) (b : Bool), t.B ρ = b → ∀ p ∈ encF K t b, p.holds (ival ρ K fb) := by
  intro t
  induction t with
  | ite c a d ic ia id =>
    intro b hb p hp
    simp only [encF] at hp
    split at hp
    · rename_i had; obtain ⟨rfl, rfl⟩ := had
      have hv : (Tm.ite c (.blit true) (.blit false)).B ρ = c.B ρ := by
        unfold Tm.B; simp only [Tm.eval]; split
        · rename_i h; rw [h]; rfl
        · rename_i h; simp only [Bool.not_eq_true] at h; rw [h]; rfl
      rw [hv] at hb
      exact ic b hb p hp
    split at hp
    · rename_i ha; subst ha
      have hv : (Tm.ite c (.blit true) d).B ρ = (c.B ρ || d.B ρ) := by
        unfold Tm.B; simp only [Tm.eval]; split
        · rename_i h; rw [h]; rfl
        · rename_i h; simp only [Bool.not_eq_true] at h; rw [h]; rfl
      rw [hv] at hb
      cases b
      · simp only [Bool.false_eq_true, ite_false, List.mem_append] at hp
        simp only [Bool.or_eq_false_iff] at hb
        rcases hp with hp | hp
        · exact ic false hb.1 p hp
        · exact id false hb.2 p hp
      · simp only [ite_true, List.mem_singleton] at hp; subst hp
        unfold Constr.holds; simp only [Constr.eval, Bool.or_eq_true]
        rcases Bool.or_eq_true_iff.1 hb with h | h
        · exact .inl (Query.all_holds (ic true h))
        · exact .inr (Query.all_holds (id true h))
    · split at hp
      · rename_i _ ha; subst ha
        have hv : (Tm.ite c (.blit false) d).B ρ = (!c.B ρ && d.B ρ) := by
          unfold Tm.B; simp only [Tm.eval]; split
          · rename_i h; rw [h]; rfl
          · rename_i h; simp only [Bool.not_eq_true] at h; rw [h]; rfl
        rw [hv] at hb
        cases b
        · simp only [Bool.false_eq_true, ite_false, List.mem_singleton] at hp; subst hp
          unfold Constr.holds; simp only [Constr.eval, Bool.or_eq_true]
          cases hc : c.B ρ
          · rw [hc] at hb; simp only [Bool.not_false, Bool.true_and] at hb
            exact .inr (Query.all_holds (id false hb))
          · exact .inl (Query.all_holds (ic true hc))
        · simp only [ite_true, List.mem_append] at hp
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
          rcases hp with hp | hp
          · exact ic false hb.1 p hp
          · exact id true hb.2 p hp
      · split at hp
        · rename_i _ _ hd; subst hd
          have hv : (Tm.ite c a (.blit false)).B ρ = (c.B ρ && a.B ρ) := by
            unfold Tm.B; simp only [Tm.eval]; split
            · rename_i h; rw [h]; rfl
            · rename_i h; simp only [Bool.not_eq_true] at h; rw [h]; rfl
          rw [hv] at hb
          cases b
          · simp only [Bool.false_eq_true, ite_false, List.mem_singleton] at hp; subst hp
            unfold Constr.holds; simp only [Constr.eval, Bool.or_eq_true]
            cases hc : c.B ρ
            · exact .inl (Query.all_holds (ic false hc))
            · rw [hc] at hb; simp only [Bool.true_and] at hb
              exact .inr (Query.all_holds (ia false hb))
          · simp only [ite_true, List.mem_append] at hp
            simp only [Bool.and_eq_true] at hb
            rcases hp with hp | hp
            · exact ic true hb.1 p hp
            · exact ia true hb.2 p hp
        · simp at hp
  | bnot c ic =>
    intro b hb p hp
    simp only [encF] at hp
    exact ic (!b) (by simp only [Tm.B_bnot] at hb; rw [← hb]; simp) p hp
  | _ => intro b hb p hp; simp only [encF] at hp; exact encLit_holds ρ K (_, b) hb p hp

theorem ranges_holds (ρ : Env) {fb : Val} (K : Tables) : ∀ p ∈ ranges K, p.holds (ival ρ K fb) := by
  intro p hp
  simp only [ranges, List.mem_map, List.mem_range] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  have hv : ival ρ K fb j = ((K.A[j].W ρ).toNat : Int) := by
    simp only [ival, hj, if_true, List.getElem?_eq_getElem hj]
  have := (K.A[j].W ρ).isLt
  rw [and_ev, le_ev, le_ev, IExpr.eval_var, IExpr.eval_lit, IExpr.eval_lit, hv]
  unfold two64; omega

theorem sext_toInt (u : Word) :
    (evalRW .addw u 0).toInt = ((u.toNat : Int)).bmod (2 ^ 32) := by
  simp only [evalRW, w32]
  rw [BitVec.toInt_signExtend_of_le (by omega)]
  simp [BitVec.toInt_setWidth]

theorem extOf_holds (ρ : Env) {fb : Val} (K : Tables) (a : Tm) (j : Nat) (hj : K.A[j]? = some a) :
    ∀ p ∈ extOf K a j, p.holds (ival ρ K fb) := by
  have hjl : j < K.A.length := by
    rcases Nat.lt_or_ge j K.A.length with h | h
    · exact h
    · rw [List.getElem?_eq_none_iff.2 h] at hj; cases hj
  have ea : K.A[j] = a := by simpa [List.getElem?_eq_getElem hjl] using hj
  have hX : ival ρ K fb j = ((a.W ρ).toNat : Int) := by simp [ival, hjl, ea]
  have hWv : ival ρ K fb (K.base + j) = (a.W ρ).toInt := by
    have h1 : ¬ (K.base + j < K.A.length) := by unfold Tables.base; omega
    have h2 : ¬ (K.base + j < K.base) := by omega
    have h3 : K.base + j < K.size := by unfold Tables.size; omega
    have e4 : K.base + j - K.base = j := by omega
    simp [ival, h1, h2, h3, e4, hj]
  have hmask : ∀ u m, a = .rop .and u (.lit m) ∨ a = .rop .and (.lit m) u →
      ∀ p ∈ (match maskBits m, encE K.A u with
        | some k, some eu => [cLe (.var j) (.lit (2 ^ k - 1)), .dvd (2 ^ k) (eu.sub (.var j))]
        | _, _ => []), p.holds (ival ρ K fb) := by
    intro u m ha p hp
    have hval : a.W ρ = u.W ρ &&& m := by
      rcases ha with rfl | rfl
      · simp [evalR]
      · simp [evalR, BitVec.and_comm]
    cases hk : maskBits m with
    | none => simp [hk] at hp
    | some k =>
    cases he : encE K.A u with
    | none => simp [hk, he] at hp
    | some eu =>
    simp only [hk, he, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hm : m = BitVec.ofNat 64 (2 ^ k - 1) ∧ k ≤ 32 := by
      unfold maskBits at hk
      have h1 := List.find?_some hk
      have h2 := List.mem_of_find?_eq_some hk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      simp only [List.mem_range] at h2
      exact ⟨h1.2, by omega⟩
    obtain ⟨hm, hk32⟩ := hm
    have hand : (a.W ρ).toNat = (u.W ρ).toNat % 2 ^ k := by
      rw [hval, hm, BitVec.toNat_and, BitVec.toNat_ofNat]
      have : (2 ^ k - 1) % 2 ^ 64 = 2 ^ k - 1 := Nat.mod_eq_of_lt (by
        have : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hk32
        omega)
      rw [this, Nat.and_two_pow_sub_one_eq_mod]
    have h1 := encE_eval ρ (fb := fb) K he
    have hpos : (0 : Nat) < 2 ^ k := Nat.two_pow_pos k
    have hdv : (2 ^ k : Int) ∣ two64 := by
      unfold two64
      exact ⟨2 ^ (64 - k), by rw [← Int.pow_add]; congr 1; omega⟩
    rcases hp with rfl | rfl
    · rw [le_ev, IExpr.eval_var, IExpr.eval_lit, hX, hand]
      have := Nat.mod_lt (u.W ρ).toNat hpos
      push_cast; omega
    · unfold Constr.holds Constr.eval
      rw [decide_eq_true_iff, IExpr.eval_sub, IExpr.eval_var, hX, hand]
      have h2 : (IExpr.eval (ival ρ K fb) eu) % (2 ^ k : Int) = ((u.W ρ).toNat : Int) % (2 ^ k : Int) := by
        rw [← Int.emod_emod_of_dvd _ hdv, h1, Int.emod_emod_of_dvd _ hdv]
      push_cast
      rw [Int.sub_emod, h2, Int.emod_emod, Int.sub_self, Int.zero_emod]
  intro p hp
  unfold extOf at hp
  split at hp
  · rename_i u
    cases he : encE K.A u with
    | none => simp [he] at hp
    | some eu =>
    simp only [he, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hs : ((Tm.rwop .addw u (.lit 0#64)).W ρ).toInt = ((u.W ρ).toNat : Int).bmod (2 ^ 32) := by
      simp only [Tm.W_rwop, Tm.W_lit]; exact sext_toInt _
    have h1 := encE_eval ρ (fb := fb) K he
    have hlo2 := Int.le_bmod (x := ((u.W ρ).toNat : Int)) (m := 2 ^ 32) (by decide)
    have hlt := Int.bmod_lt (x := ((u.W ρ).toNat : Int)) (m := 2 ^ 32) (by decide)
    have hcong := (Int.bmod_emod (x := ((u.W ρ).toNat : Int)) (m := 2 ^ 32))
    have hz := BitVec.toInt_eq_toNat_cond ((Tm.rwop .addw u (.lit 0#64)).W ρ)
    have hdv : (2 ^ 32 : Int) ∣ two64 := ⟨2 ^ 32, by unfold two64; decide⟩
    rcases hp with rfl | rfl | rfl | rfl
    · rw [le_ev, IExpr.eval_var, IExpr.eval_lit, hWv, hs]
      generalize Int.bmod _ _ = B at *; omega
    · rw [le_ev, IExpr.eval_var, IExpr.eval_lit, hWv, hs]
      generalize Int.bmod _ _ = B at *; omega
    · unfold Constr.holds Constr.eval
      rw [decide_eq_true_iff, IExpr.eval_sub, IExpr.eval_var, hWv, hs]
      have h2 : (IExpr.eval (ival ρ K fb) eu) % (2 ^ 32 : Int) = ((u.W ρ).toNat : Int) % (2 ^ 32 : Int) := by
        rw [← Int.emod_emod_of_dvd _ hdv, h1, Int.emod_emod_of_dvd _ hdv]
      generalize Int.bmod _ _ = B at *
      generalize IExpr.eval (ival ρ K fb) eu = E at *
      omega
    · rw [dvd_ev, IExpr.eval_sub, IExpr.eval_var, IExpr.eval_var, hX, hWv]
      unfold two64; split at hz <;> omega
  · exact hmask _ _ (.inl rfl) p hp
  · exact hmask _ _ (.inr rfl) p hp
  · simp at hp

theorem exts_holds (ρ : Env) {fb : Val} (K : Tables) : ∀ p ∈ exts K, p.holds (ival ρ K fb) := by
  intro p hp
  simp only [exts, List.mem_flatMap] at hp
  obtain ⟨⟨a, j⟩, hm, hp⟩ := hp
  have : K.A[j]? = some a := by
    rw [List.mem_zipIdx_iff_getElem?] at hm; simpa using hm
  exact extOf_holds ρ K a j this p hp

/-! ### Soundness of the extended query -/

theorem sext32_range (z : BitVec 32) :
    -2 ^ 31 ≤ (z.signExtend 64).toInt ∧ (z.signExtend 64).toInt ≤ 2 ^ 31 - 1 := by
  rw [BitVec.toInt_signExtend_of_le (by omega)]
  have h1 := BitVec.toInt_lt (x := z)
  have h2 := BitVec.le_toInt (x := z)
  simp at h1 h2
  omega

theorem amt32 (k : Word) : (k.setWidth 32).toNat % 32 = k.toNat % 32 := by
  rw [BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide)]

theorem srliw_toInt (u : Word) (n : Nat) (hn : 0 < n) :
    ((u.setWidth 32 >>> n).signExtend 64).toInt = (((u.toNat % 2 ^ 32) / 2 ^ n : Nat) : Int) := by
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_eq_toNat_cond]
  have e : (u.setWidth 32 >>> n).toNat = (u.toNat % 2 ^ 32) / 2 ^ n := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth]
  rw [e]
  have : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have h1 : (u.toNat % 2 ^ 32) / 2 ^ n ≤ (u.toNat % 2 ^ 32) / 2 := Nat.div_le_div_left this (by decide)
  have h2 := Nat.mod_lt u.toNat (show 0 < 2 ^ 32 by decide)
  rw [if_pos (by omega)]

theorem mask32 (u : Word) : (u &&& 0xffffffff#64).toNat = u.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and]
  have : (0xffffffff#64).toNat = 2 ^ 32 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

theorem mul_toInt (x y : Word) (hx1 : -2 ^ 31 ≤ x.toInt) (hx2 : x.toInt ≤ 2 ^ 31)
    (hy1 : -2 ^ 31 ≤ y.toInt) (hy2 : y.toInt ≤ 2 ^ 31) : (x * y).toInt = x.toInt * y.toInt := by
  rw [BitVec.toInt_mul]
  have hpa : x.toInt.natAbs ≤ 2 ^ 31 := by omega
  have hpb : y.toInt.natAbs ≤ 2 ^ 31 := by omega
  have hm : (x.toInt * y.toInt).natAbs ≤ 2 ^ 62 := by
    rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul hpa hpb) (by decide)
  apply Int.bmod_eq_of_le <;> omega

theorem nat_prod (p q : Nat) (hp : p ≤ 2 ^ 31) (hq : q ≤ 2 ^ 31) :
    p * q ≤ 2 ^ 62 ∧ (p ≤ 2 ^ 31 - 1 → p * q ≤ (2 ^ 31 - 1) * 2 ^ 31) ∧
      (q ≤ 2 ^ 31 - 1 → p * q ≤ 2 ^ 31 * (2 ^ 31 - 1)) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · exact Nat.le_trans (Nat.mul_le_mul hp hq) (by decide)
  · exact Nat.mul_le_mul h hq
  · exact Nat.mul_le_mul hp h

/-- The product of two 32-bit signed values. -/
theorem int_prod (a b : Int) (ha1 : -2 ^ 31 ≤ a) (ha2 : a ≤ 2 ^ 31 - 1) (hb1 : -2 ^ 31 ≤ b)
    (hb2 : b ≤ 2 ^ 31 - 1) :
    (-2 ^ 31) * (2 ^ 31 - 1) ≤ a * b ∧ a * b ≤ 2 ^ 62 ∧
      (a * b ≤ 2 ^ 62 - 2 ^ 31 ∨ (a = -2 ^ 31 ∧ b = -2 ^ 31)) := by
  have hpa : a.natAbs ≤ 2 ^ 31 := by omega
  have hpb : b.natAbs ≤ 2 ^ 31 := by omega
  obtain ⟨n1, n2, n3⟩ := nat_prod _ _ hpa hpb
  have hab : (a * b).natAbs = a.natAbs * b.natAbs := Int.natAbs_mul a b
  generalize a.natAbs * b.natAbs = pq at *
  rcases Int.le_total 0 a with h0 | h0 <;> rcases Int.le_total 0 b with h1 | h1
  · have : 0 ≤ a * b := Int.mul_nonneg h0 h1
    have n4 := n2 (by omega)
    omega
  · have : a * b ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h0 h1
    have n4 := n2 (by omega)
    omega
  · have : a * b ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h0 h1
    have n4 := n3 (by omega)
    omega
  · have : 0 ≤ a * b := Int.mul_nonneg_of_nonpos_of_nonpos h0 h1
    by_cases e : a = -2 ^ 31 ∧ b = -2 ^ 31
    · omega
    · have : a.natAbs ≤ 2 ^ 31 - 1 ∨ b.natAbs ≤ 2 ^ 31 - 1 := by omega
      rcases this with h | h
      · have := n2 h; omega
      · have := n3 h; omega

theorem or_zero (u v : Word) : u ||| v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    constructor <;>
      (apply BitVec.eq_of_getLsbD_eq; intro i hi
       have := congrArg (·.getLsbD i) h; simp at this; simp [this])
  · rintro ⟨rfl, rfl⟩; simp

theorem xor_zero (u v : Word) : u ^^^ v = 0 ↔ u = v := by
  constructor
  · intro h; have := congrArg (· ^^^ v) h; simpa [BitVec.xor_assoc] using this
  · rintro rfl; simp

/-- Division by `2^n` rounding down, as the two bounds. -/
theorem div_bounds (x : Int) (n : Nat) :
    2 ^ n * (x / 2 ^ n) ≤ x ∧ x ≤ 2 ^ n * (x / 2 ^ n) + 2 ^ n - 1 := by
  have hp : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  have h1 := Int.mul_ediv_add_emod x (2 ^ n)
  have h2 := Int.emod_nonneg x (Int.ne_of_gt hp)
  have h3 := Int.emod_lt_of_pos x hp
  constructor <;> omega

theorem sshift_toInt (x : BitVec w) (n : Nat) : (x.sshiftRight n).toInt = x.toInt / 2 ^ n := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; push_cast; rfl

theorem xIdx_val (ρ : Env) {fb : Val} {K : Tables} {a : Tm} {j : Nat} (hj : K.A[j]? = some a) :
    ival ρ K fb j = ((a.W ρ).toNat : Int) := by
  have hjl : j < K.A.length := by
    rcases Nat.lt_or_ge j K.A.length with h | h
    · exact h
    · rw [List.getElem?_eq_none_iff.2 h] at hj; cases hj
  have ea : K.A[j] = a := by simpa [List.getElem?_eq_getElem hjl] using hj
  simp [ival, hjl, ea]

theorem wIdx_val (ρ : Env) {fb : Val} {K : Tables} {a : Tm} {j : Nat} (hj : K.A[j]? = some a) :
    ival ρ K fb (K.base + j) = (a.W ρ).toInt := by
  have hjl : j < K.A.length := by
    rcases Nat.lt_or_ge j K.A.length with h | h
    · exact h
    · rw [List.getElem?_eq_none_iff.2 h] at hj; cases hj
  have h1 : ¬ (K.base + j < K.A.length) := by unfold Tables.base; omega
  have h2 : ¬ (K.base + j < K.base) := by omega
  have h3 : K.base + j < K.size := by unfold Tables.size; omega
  have e4 : K.base + j - K.base = j := by omega
  simp [ival, h1, h2, h3, e4, hj]

theorem divC_holds {ι : Val} {q v n : Nat} (h : 2 ^ n * ι q ≤ ι v ∧ ι v ≤ 2 ^ n * ι q + 2 ^ n - 1) :
    ∀ p ∈ divC q v n, p.holds ι := by
  intro p hp
  simp only [divC, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · rw [le_ev, IExpr.eval_smul, IExpr.eval_var, IExpr.eval_var]; push_cast; omega
  · rw [le_ev, IExpr.eval_add, IExpr.eval_smul, IExpr.eval_var, IExpr.eval_var, IExpr.eval_lit]
    push_cast; omega

theorem eqC_ev (ι : Val) (a b : IExpr) : (eqC a b).holds ι ↔ a.eval ι = b.eval ι := by
  unfold eqC; rw [and_ev, le_ev, le_ev]; omega

theorem or_ev (ι : Val) (a b : Constr) : (Constr.or a b).holds ι ↔ a.holds ι ∨ b.holds ι := by
  unfold Constr.holds; simp only [Constr.eval, Bool.or_eq_true]

theorem sgnC_holds (ρ : Env) {fb : Val} {K : Tables} {a : Tm} {j : Nat} (hj : K.A[j]? = some a) :
    ∀ p ∈ sgnC j (K.base + j), p.holds (ival ρ K fb) := by
  have hX := xIdx_val ρ (fb := fb) hj
  have hW := wIdx_val ρ (fb := fb) hj
  have hz := BitVec.toInt_eq_toNat_cond (a.W ρ)
  have hl := (a.W ρ).isLt
  intro p hp
  simp only [sgnC, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · rw [le_ev, IExpr.eval_var, IExpr.eval_lit, hW]; split at hz <;> omega
  · rw [le_ev, IExpr.eval_var, IExpr.eval_lit, hW]; split at hz <;> omega
  · rw [dvd_ev, IExpr.eval_sub, IExpr.eval_var, IExpr.eval_var, hX, hW]
    unfold two64; split at hz <;> omega

theorem w32_sext (op : RWOp) (h : w32Op op = true) (x y : Word) :
    ∃ z : BitVec 32, evalRW op x y = z.signExtend 64 := by
  cases op <;> simp [w32Op] at h <;> exact ⟨_, rfl⟩

theorem w32C_holds (ρ : Env) {fb : Val} {K : Tables} {a : Tm} {j : Nat} (hj : K.A[j]? = some a) :
    ∀ p ∈ w32C a (K.base + j), p.holds (ival ρ K fb) := by
  have hW := wIdx_val ρ (fb := fb) hj
  have key : ∀ z : BitVec 32, a.W ρ = z.signExtend 64 →
      ∀ p ∈ [cLe (.lit i32lo) (.var (K.base + j)), cLe (.var (K.base + j)) (.lit i32hi)],
        p.holds (ival ρ K fb) := by
    intro z hz p hp
    have := sext32_range z
    rw [← hz] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      (rw [le_ev, IExpr.eval_var, IExpr.eval_lit, hW]; simp only [i32lo, i32hi]; omega)
  intro p hp
  unfold w32C at hp
  split at hp
  · rename_i op x y
    split at hp
    · rename_i h
      obtain ⟨z, hz⟩ := w32_sext op h (x.W ρ) (y.W ρ)
      exact key z hz p hp
    · simp at hp
  · rename_i u n
    exact key _ rfl p hp
  · simp at hp

theorem mask_holds (ρ : Env) {fb : Val} {K : Tables} {a u : Tm} {j : Nat} {m : Word} {k : Nat}
    {eu : IExpr} (hj : K.A[j]? = some a) (hval : a.W ρ = u.W ρ &&& m)
    (hk : maskBits m = some k) (he : encE K.A u = some eu) :
    ∀ p ∈ [cLe (.var j) (.lit (2 ^ k - 1)), Constr.dvd (2 ^ k) (eu.sub (.var j))],
      p.holds (ival ρ K fb) := by
  have hX := xIdx_val ρ (fb := fb) hj
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  have hm : m = BitVec.ofNat 64 (2 ^ k - 1) ∧ k ≤ 32 := by
    unfold maskBits at hk
    have h1 := List.find?_some hk
    have h2 := List.mem_of_find?_eq_some hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    simp only [List.mem_range] at h2
    exact ⟨h1.2, by omega⟩
  obtain ⟨hm, hk32⟩ := hm
  have hand : (a.W ρ).toNat = (u.W ρ).toNat % 2 ^ k := by
    rw [hval, hm, BitVec.toNat_and, BitVec.toNat_ofNat]
    have : (2 ^ k - 1) % 2 ^ 64 = 2 ^ k - 1 := Nat.mod_eq_of_lt (by
      have : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hk32
      omega)
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  have h1 := encE_eval ρ (fb := fb) K he
  have hpos : (0 : Nat) < 2 ^ k := Nat.two_pow_pos k
  have hdv : (2 ^ k : Int) ∣ two64 := by
    unfold two64
    exact ⟨2 ^ (64 - k), by rw [← Int.pow_add]; congr 1; omega⟩
  rcases hp with rfl | rfl
  · rw [le_ev, IExpr.eval_var, IExpr.eval_lit, hX, hand]
    have := Nat.mod_lt (u.W ρ).toNat hpos
    push_cast; omega
  · unfold Constr.holds Constr.eval
    rw [decide_eq_true_iff, IExpr.eval_sub, IExpr.eval_var, hX, hand]
    have h2 : (IExpr.eval (ival ρ K fb) eu) % (2 ^ k : Int) = ((u.W ρ).toNat : Int) % (2 ^ k : Int) := by
      rw [← Int.emod_emod_of_dvd _ hdv, h1, Int.emod_emod_of_dvd _ hdv]
    push_cast
    rw [Int.sub_emod, h2, Int.emod_emod, Int.sub_self, Int.zero_emod]

/-- `X_j ≡ e (mod 2^64)` when `a` is `t`'s value. -/
theorem congr_holds (ρ : Env) {fb : Val} {K : Tables} {a t : Tm} {j : Nat} {e : IExpr}
    (hj : K.A[j]? = some a) (he : encE K.A t = some e) (hv : a.W ρ = t.W ρ) :
    (cDvd ((IExpr.var j).sub e)).holds (ival ρ K fb) := by
  have hX := xIdx_val ρ (fb := fb) hj
  have h1 := encE_eval ρ (fb := fb) K he
  rw [dvd_ev, IExpr.eval_sub, IExpr.eval_var, hX, hv]
  rw [Int.sub_emod, h1, Int.sub_self, Int.zero_emod]

theorem addw0_toInt (u : Tm) (ρ : Env) :
    ((Tm.rwop .addw u (.lit 0)).W ρ).toInt = ((u.W ρ).setWidth 32).toInt := by
  show (evalRW .addw (u.W ρ) 0).toInt = _
  simp only [evalRW, w32]
  rw [BitVec.toInt_signExtend_of_le (by omega)]
  congr 1; simp

theorem xBody_holds (ρ : Env) {fb : Val} (K : Tables) (a : Tm) (j : Nat) (hj : K.A[j]? = some a) :
    ∀ p ∈ xBody K a j, p.holds (ival ρ K fb) := by
  have hX := xIdx_val ρ (fb := fb) hj
  have hW := wIdx_val ρ (fb := fb) hj
  intro p hp
  unfold xBody at hp
  split at hp
  · -- srai
    rename_i u n
    cases he : encE K.A u <;> cases hz : zIdx K u <;> simp only [he, hz, List.not_mem_nil] at hp
    rename_i eu z
    rcases List.mem_cons.1 hp with rfl | hp
    · exact defS_holds ρ he hz
    · apply divC_holds _ p hp
      have e : ((Tm.sh .srai u n).W ρ).toInt = (u.W ρ).toInt / 2 ^ n := sshift_toInt _ _
      rw [hW, zIdx_val ρ hz, e]; exact div_bounds _ n
  · -- srli
    rename_i u n
    cases he : encE K.A u <;> cases hy : yIdx K u <;> simp only [he, hy, List.not_mem_nil] at hp
    rename_i eu y
    rcases List.mem_cons.1 hp with rfl | hp
    · exact defU_holds ρ he hy
    · apply divC_holds _ p hp
      have e : (((Tm.sh .srli u n).W ρ).toNat : Int) = ((u.W ρ).toNat : Int) / 2 ^ n := by
        show ((((u.W ρ) >>> n).toNat : Nat) : Int) = _
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; push_cast; rfl
      rw [hX, yIdx_val ρ hy, e]; exact div_bounds _ n
  · -- sraiw
    rename_i u n
    cases hi : K.A.idxOf? (.rwop .addw u (.lit 0)) <;> simp only [hi, List.not_mem_nil] at hp
    rename_i i
    apply divC_holds _ p hp
    have e1 : ((Tm.shw .sraiw u n).W ρ).toInt = ((u.W ρ).setWidth 32).toInt / 2 ^ n := by
      show ((((u.W ρ).setWidth 32).sshiftRight n).signExtend 64).toInt = _
      rw [BitVec.toInt_signExtend_of_le (by omega), sshift_toInt]
    rw [hW, wIdx_val ρ (idx_get hi), e1, addw0_toInt]
    exact div_bounds _ n
  · -- sraw by a constant
    rename_i u k
    cases hi : K.A.idxOf? (.rwop .addw u (.lit 0)) <;> simp only [hi, List.not_mem_nil] at hp
    rename_i i
    apply divC_holds _ p hp
    have e1 : ((Tm.rwop .sraw u (.lit k)).W ρ).toInt =
        ((u.W ρ).setWidth 32).toInt / 2 ^ (k.toNat % 32) := by
      show (evalRW .sraw (u.W ρ) k).toInt = _
      simp only [evalRW, w32]
      rw [BitVec.toInt_signExtend_of_le (by omega), sshift_toInt, amt32]
    rw [hW, wIdx_val ρ (idx_get hi), e1, addw0_toInt]
    exact div_bounds _ _
  · -- srliw
    rename_i u n
    split at hp
    · rename_i i hi
      split at hp
      · rename_i hn
        apply divC_holds _ p hp
        have e1 : ((Tm.shw .srliw u n).W ρ).toInt = ((((u.W ρ).toNat % 2 ^ 32 : Nat) : Int)) / 2 ^ n := by
          show (((u.W ρ).setWidth 32 >>> n).signExtend 64).toInt = _
          rw [srliw_toInt _ _ hn, Int.natCast_ediv, Int.natCast_pow]; rfl
        have e2 : (((Tm.rop .and u (.lit 0xffffffff)).W ρ).toNat : Int) =
            (((u.W ρ).toNat % 2 ^ 32 : Nat) : Int) := by
          show ((((u.W ρ) &&& 0xffffffff#64).toNat : Nat) : Int) = _
          rw [mask32]
        rw [hW, xIdx_val ρ (idx_get hi), e1, e2]
        exact div_bounds _ n
      · cases hp
    · cases hp
  · -- mul
    rename_i x y
    cases hex : encE K.A x <;> cases hzx : zIdx K x <;> cases hey : encE K.A y <;>
      cases hzy : zIdx K y <;> simp only [hex, hzx, hey, hzy, List.not_mem_nil] at hp
    rename_i ex zx ey zy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact defS_holds ρ hex hzx
    · exact defS_holds ρ hey hzy
    · have vx := zIdx_val ρ (fb := fb) hzx
      have vy := zIdx_val ρ (fb := fb) hzy
      have hv : (Tm.rop .mul x y).W ρ = x.W ρ * y.W ρ := rfl
      unfold mulC
      simp only [or_ev, and_ev, lt_ev, le_ev, eqC_ev, IExpr.eval_var, IExpr.eval_lit, vx, vy, hW, hv]
      unfold i32lo i32hi
      by_cases hin : -2 ^ 31 ≤ (x.W ρ).toInt ∧ (x.W ρ).toInt ≤ 2 ^ 31 - 1 ∧
          -2 ^ 31 ≤ (y.W ρ).toInt ∧ (y.W ρ).toInt ≤ 2 ^ 31 - 1
      · obtain ⟨h1, h2, h3, h4⟩ := hin
        rw [mul_toInt _ _ h1 (by omega) h3 (by omega)]
        obtain ⟨p1, p2, p3⟩ := int_prod _ _ h1 h2 h3 h4
        right
        rcases p3 with p3 | ⟨e1, e2⟩
        · left; constructor <;> omega
        · right; rw [e1, e2]; decide
      · left; omega
  · -- andn with a constant
    rename_i u m
    split at hp
    · rename_i h0
      simp only [List.mem_singleton] at hp; subst hp
      rw [eqC_ev, IExpr.eval_var, IExpr.eval_lit, hX]
      show (((u.W ρ &&& ~~~m).toNat : Nat) : Int) = 0
      rw [h0]; simp
    cases hk : maskBits (~~~m) <;> cases he : encE K.A u <;> simp only [hk, he, List.not_mem_nil] at hp
    exact mask_holds ρ hj (show (Tm.rop .andn u (.lit m)).W ρ = u.W ρ &&& ~~~m from rfl) hk he p hp
  · -- ite
    rename_i c x y
    cases hex : encE K.A x <;> cases hey : encE K.A y <;> simp only [hex, hey, List.not_mem_nil] at hp
    rename_i ex ey
    simp only [List.mem_singleton] at hp; subst hp
    have hv : (Tm.ite c x y).W ρ = if c.B ρ then x.W ρ else y.W ρ := by
      unfold Tm.W Tm.B; simp only [Tm.eval]; split <;> rfl
    rw [or_ev, and_ev, and_ev]
    cases hc : c.B ρ
    · right; refine ⟨Query.all_holds (encF_holds ρ K c false hc), ?_⟩
      subst_vars; exact congr_holds ρ hj hey (by rw [hv, hc]; rfl)
    · left; refine ⟨Query.all_holds (encF_holds ρ K c true hc), ?_⟩
      subst_vars; exact congr_holds ρ hj hex (by rw [hv, hc]; rfl)
  · -- b2w
    rename_i c
    simp only [List.mem_singleton] at hp; subst hp
    have hv : (Tm.b2w c).W ρ = bool64 (c.B ρ) := rfl
    rw [or_ev, and_ev, and_ev, eqC_ev, eqC_ev, IExpr.eval_var, IExpr.eval_lit, IExpr.eval_lit]
    subst_vars
    rw [hX, hv]
    cases hc : c.B ρ
    · right; exact ⟨Query.all_holds (encF_holds ρ K c false hc), rfl⟩
    · left; exact ⟨Query.all_holds (encF_holds ρ K c true hc), rfl⟩
  · simp at hp

theorem extX_holds (ρ : Env) {fb : Val} (K : Tables) (a : Tm) (j : Nat) (hj : K.A[j]? = some a) :
    ∀ p ∈ extX K a j, p.holds (ival ρ K fb) := by
  intro p hp
  unfold extX at hp
  split at hp
  · rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp
      · exact sgnC_holds ρ hj p hp
      · exact w32C_holds ρ hj p hp
    · exact xBody_holds ρ K a j hj p hp
  · simp at hp

theorem extsX_holds (ρ : Env) {fb : Val} (K : Tables) : ∀ p ∈ extsX K, p.holds (ival ρ K fb) := by
  intro p hp
  simp only [extsX, List.mem_flatMap] at hp
  obtain ⟨⟨a, j⟩, hm, hp⟩ := hp
  have : K.A[j]? = some a := by
    rw [List.mem_zipIdx_iff_getElem?] at hm; simpa using hm
  exact extX_holds ρ K a j this p hp

theorem eqv_iff (ρ : Env) {fb : Val} (K : Tables) {u v : Tm} {eu ev : IExpr}
    (hu : encE K.A u = some eu) (hv : encE K.A v = some ev) :
    (cDvd (eu.sub ev)).holds (ival ρ K fb) ↔ u.W ρ = v.W ρ := by
  rw [dvd_ev, IExpr.eval_sub, Int.sub_emod, encE_eval ρ K hu, encE_eval ρ K hv, ← Int.sub_emod,
    word_eq_iff]

theorem orV_eq {t u v : Tm} (h : orV t = some (u, v)) : t = .rop .or u v := by
  unfold orV at h; split at h <;> simp_all
theorem xorV_eq {t u v : Tm} (h : xorV t = some (u, v)) : t = .rop .xor u v := by
  unfold xorV at h; split at h <;> simp_all

theorem zeroB_iff (ρ : Env) {fb : Val} (K : Tables) (t : Tm) (c : Constr) (h : zeroB K t = some c) :
    c.holds (ival ρ K fb) ↔ t.W ρ = 0 := by
  unfold zeroB at h
  cases hx : xorV t with
  | some uv =>
    obtain ⟨u, v⟩ := uv
    rw [hx] at h
    cases hu : encE K.A u <;> cases hv : encE K.A v <;> simp only [hu, hv, reduceCtorEq,
      Option.some.injEq] at h
    subst h
    rw [eqv_iff ρ K hu hv, xorV_eq hx]
    exact (xor_zero _ _).symm
  | none =>
    rw [hx] at h
    cases he : encE K.A t <;> simp only [he, Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at h
    subst h
    have := eqv_iff ρ (fb := fb) K he (show encE K.A (.lit 0) = some ⟨0, []⟩ by rfl)
    rw [show ∀ e : IExpr, e.sub ⟨0, []⟩ = e from fun e => by
      cases e; simp [IExpr.sub, IExpr.add, IExpr.smul]] at this
    exact this

theorem zeroC_iff (ρ : Env) {fb : Val} (K : Tables) :
    ∀ (n : Nat) (t : Tm) (c : Constr), zeroC K n t = some c →
      (c.holds (ival ρ K fb) ↔ t.W ρ = 0) := by
  intro n
  induction n with
  | zero => intro t c h; exact zeroB_iff ρ K t c h
  | succ n ih =>
    intro t c h
    unfold zeroC at h
    cases ho : orV t with
    | none => rw [ho] at h; exact zeroB_iff ρ K t c h
    | some uv =>
      obtain ⟨u, v⟩ := uv
      rw [ho] at h
      cases hu : zeroC K n u <;> cases hv : zeroC K n v <;> simp only [hu, hv, reduceCtorEq,
        Option.some.injEq] at h
      subst h
      rw [and_ev, ih u _ hu, ih v _ hv, orV_eq ho]
      exact (or_zero _ _).symm

theorem zeroLit_holds (ρ : Env) {fb : Val} (K : Tables) (q : Tm × Bool) (hq : q.1.B ρ = q.2) :
    ∀ p ∈ zeroLit K q, p.holds (ival ρ K fb) := by
  intro p hp
  unfold zeroLit at hp
  split at hp
  · rename_i t z hq1
    split at hp
    · rename_i hz
      have hz : z = .lit 0 := by simpa using (Bool.and_eq_true_iff.1 hz).1
      subst hz
      have hb : (t.W ρ == 0) = q.2 := by rw [← hq, hq1]; rfl
      cases hc : zeroC K 4 t <;> rw [hc] at hp
      · cases hp
      · simp only [List.mem_singleton] at hp
        subst hp
        rename_i c
        have := zeroC_iff ρ (fb := fb) K 4 t c hc
        cases hq2 : q.2 <;> rw [hq2] at hb
        · simp only [Bool.false_eq_true, ite_false]; rw [not_ev, this]; simpa using hb
        · simp only [ite_true]; rw [this]; simpa using hb
    · cases hp
  · cases hp

/-- The query's hypotheses hold when the literals do. -/
theorem refuteQuery_hyps {L : List (Tm × Bool)} (ρ : Env) (hL : ∀ q ∈ L, q.1.B ρ = q.2) :
    ∀ p ∈ (refuteQuery L).hyps, p.holds (ival ρ (tables L) (fun _ => 0)) := by
    intro p hp
    simp only [refuteQuery] at hp
    rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp
      · exact ranges_holds ρ _ p hp
      · exact exts_holds ρ _ p hp
    · obtain ⟨q, hq, hp⟩ := List.mem_flatMap.1 hp
      exact encF_holds ρ _ q.1 q.2 (hL q hq) p hp

/-- A refuter is sound: what it refutes never holds. -/
def RefSound (ref : List (Tm × Bool) → Bool) : Prop :=
  ∀ L, ref L = true → ∀ ρ : Env, (∀ q ∈ L, q.1.B ρ = q.2) → False

theorem refuteQueryX_hyps {L : List (Tm × Bool)} (ρ : Env) (hL : ∀ q ∈ L, q.1.B ρ = q.2) :
    ∀ p ∈ (refuteQueryX L).hyps, p.holds (ival ρ (tablesX L) (fun _ => 0)) := by
  intro p hp
  simp only [refuteQueryX] at hp
  rcases List.mem_append.1 hp with hp | hp
  · rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp
      · exact ranges_holds ρ _ p hp
      · exact exts_holds ρ _ p hp
    · exact extsX_holds ρ _ p hp
  · obtain ⟨q, hq, hp⟩ := List.mem_flatMap.1 hp
    rcases List.mem_append.1 hp with hp | hp
    · exact encF_holds ρ _ q.1 q.2 (hL q hq) p hp
    · exact zeroLit_holds ρ _ q (hL q hq) p hp

theorem refutes_sound' : RefSound refutes := by
  intro L h ρ hL
  rcases Bool.or_eq_true_iff.1 h with h | h
  · have := Query.decide_sound h (ival ρ (tables L) (fun _ => 0)) (refuteQuery_hyps ρ hL)
    simp [refuteQuery, Constr.holds, Constr.eval] at this
  · have := Query.decide_sound (Bool.and_eq_true_iff.1 h).2 (ival ρ (tablesX L) (fun _ => 0))
      (refuteQueryX_hyps ρ hL)
    simp [refuteQueryX, Constr.holds, Constr.eval] at this

theorem refCheck_sound {L : List (Tm × Bool)} {cs : List Cert} (h : refCheck L cs = true) (ρ : Env)
    (hL : ∀ q ∈ L, q.1.B ρ = q.2) : False := by
  unfold refCheck at h
  split at h
  · have := Query.check_sound h (ival ρ (tablesX L) (fun _ => 0)) (refuteQueryX_hyps ρ hL)
    simp [refuteQueryX, Constr.holds, Constr.eval] at this
  · have := Query.check_sound h (ival ρ (tables L) (fun _ => 0)) (refuteQuery_hyps ρ hL)
    simp [refuteQuery, Constr.holds, Constr.eval] at this

theorem entryIn_holds {e L : List (Tm × Bool)} (h : entryIn e L = true) (ρ : Env)
    (hL : ∀ q ∈ L, q.1.B ρ = q.2) : ∀ q ∈ e, q.1.B ρ = q.2 := by
  intro q hq
  have := List.all_eq_true.1 h q hq
  rcases Bool.or_eq_true_iff.1 this with hm | hm
  · have : q = xMark := by simpa using hm
    subst this; rfl
  · exact hL q (by simpa using hm)

theorem refutesT_sound (tbl : RefTable) (search : Bool) : RefSound (refutesT tbl search) := by
  intro L h ρ hL
  unfold refutesT at h
  split at h
  · rename_i e he
    exact refCheck_sound h ρ (entryIn_holds (e := e.1) (by simpa using List.find?_some he) ρ hL)
  · simp only [Bool.and_eq_true] at h; exact refutes_sound' L h.2 ρ hL

/-- Refutation by a table whose entries are checked separately (`TableOk`, one theorem per
    entry, so the kernel's work on each is not kept for the others). -/
def refutesV (tbl : RefTable) (L : List (Tm × Bool)) : Bool :=
  tbl.any fun e => entryIn e.1 L

def TableOk : RefTable → Prop
  | [] => True
  | e :: t => refCheck e.1 e.2 = true ∧ TableOk t

theorem TableOk.mem : ∀ {tbl : RefTable}, TableOk tbl → ∀ e ∈ tbl, refCheck e.1 e.2 = true
  | [], _, _, he => by cases he
  | _ :: _, ⟨h1, h2⟩, _, he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact h1
    · exact TableOk.mem h2 _ he

theorem refutesV_sound {tbl : RefTable} (ht : TableOk tbl) : RefSound (refutesV tbl) := by
  intro L h ρ hL
  obtain ⟨e, he, hsub⟩ := List.any_eq_true.1 h
  exact refCheck_sound (ht.mem e he) ρ (entryIn_holds hsub ρ hL)

/-! ## Refutations proved by hand

A goal the search cannot decide, or decides too slowly, can be refuted by a Lean proof: a list of
literals no environment satisfies (`HandOk`). The checker then looks it up like a table entry. -/

/-- Literal lists proved contradictory, each by its own theorem. -/
abbrev HandRefs := List (List (Tm × Bool))

/-- Every listed literal list is contradictory. -/
def HandOk (hs : HandRefs) : Prop :=
  ∀ e ∈ hs, ∀ ρ : Env, (∀ q ∈ e, q.1.B ρ = q.2) → False

theorem HandOk.nil : HandOk [] := by
  intro e he; cases he

theorem HandOk.cons {e : List (Tm × Bool)} {hs : HandRefs}
    (h : ∀ ρ : Env, (∀ q ∈ e, q.1.B ρ = q.2) → False) (t : HandOk hs) : HandOk (e :: hs) := by
  intro e' he'
  rcases List.mem_cons.1 he' with rfl | he'
  · exact h
  · exact t e' he'

/-- The table, then the hand-proved refutations (an entry refutes any superset of it). -/
def refutesVH (tbl : RefTable) (hs : HandRefs) (L : List (Tm × Bool)) : Bool :=
  refutesV tbl L || hs.any fun e => entryIn e L

theorem refutesVH_sound {tbl : RefTable} {hs : HandRefs} (ht : TableOk tbl) (hh : HandOk hs) :
    RefSound (refutesVH tbl hs) := by
  intro L h ρ hL
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact refutesV_sound ht L h ρ hL
  · obtain ⟨e, he, hsub⟩ := List.any_eq_true.1 h
    exact hh e he ρ (entryIn_holds hsub ρ hL)

theorem refutes_sound {L : List (Tm × Bool)} (h : refutes L = true) (ρ : Env)
    (hL : ∀ q ∈ L, q.1.B ρ = q.2) : False := refutes_sound' L h ρ hL

theorem relevant_sub (P : Path) (g : Tm × Bool) : ∀ q ∈ relevant P g, q ∈ P := by
  intro q hq; exact (List.mem_filter.1 hq).1

theorem hypLists_sub (P : Path) (l : Tm × Bool) : ∀ R ∈ hypLists P l, ∀ q ∈ R, q ∈ P := by
  have relF_sub : ∀ q ∈ relF P l, q ∈ P := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact (List.mem_filter.1 (relevant_sub _ _ q hq)).1
    · exact (List.mem_filter.1 hq).1
  have base : ∀ R ∈ (if needX [l] && (relF P l).length < P.length then
      [relF P l, P] else [relF P l]), ∀ q ∈ R, q ∈ P := by
    intro R hR q hq
    split at hR
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl
      · exact relF_sub q hq
      · exact hq
    · simp only [List.mem_singleton] at hR; subst hR
      exact relF_sub q hq
  intro R hR q hq
  unfold hypLists at hR
  simp only at hR
  by_cases hd : (relF P l).any (fun q => isDisj q &&
      (!isFrameFact q || (litAtoms q).all ((litAtoms l).contains ·))) = true
  · rw [if_pos hd] at hR
    rcases List.mem_cons.1 hR with rfl | hR
    · exact relF_sub q (List.mem_filter.1 hq).1
    · obtain ⟨R0, hR0, rfl⟩ := List.mem_map.1 hR
      exact base R0 hR0 q (List.mem_filter.1 hq).1
  · rw [if_neg hd] at hR
    obtain ⟨R0, hR0, rfl⟩ := List.mem_map.1 hR
    exact base R0 hR0 q (List.mem_filter.1 hq).1

theorem combine_eval (ρ : Env) {es : List LinW} (h : ∀ e ∈ es, e.eval ρ = 0) (cs : List Word) :
    (combine es cs).eval ρ = 0 := by
  unfold combine
  have : ∀ (l : List (LinW × Word)) (acc : LinW), (∀ p ∈ l, p.1.eval ρ = 0) →
      (l.foldl (fun acc ec => acc.add (ec.1.smul ec.2)) acc).eval ρ = acc.eval ρ := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons p r ih =>
      intro acc hp
      simp only [List.foldl_cons]
      rw [ih _ (fun q hq => hp q (List.mem_cons_of_mem _ hq))]
      simp [hp p (List.mem_cons_self ..)]
  rw [this _ _ (fun p hp => h p.1 (List.of_mem_zip hp).1)]
  simp

theorem spans_sound (ρ : Env) {es : List LinW} {p : LinW} (h : spans es p = true)
    (he : ∀ e ∈ es, e.eval ρ = 0) : p.eval ρ = 0 := by
  unfold spans at h
  split at h
  · rename_i cs _
    unfold spanCheck at h
    simp only [beq_iff_eq] at h
    have := LinW.const?_eval ρ h
    rw [LinW.eval_sub, combine_eval ρ he] at this
    have : -(p.eval ρ) = 0 := by rw [← this]; simp
    simpa using this
  · cases h

theorem eqsOf_holds {ρ : Env} {P : Path} (hP : P.Holds ρ) : ∀ e ∈ eqsOf P, e.eval ρ = 0 := by
  intro e he
  simp only [eqsOf, List.mem_filterMap] at he
  obtain ⟨q, hq, hqe⟩ := he
  have := hP q hq
  split at hqe
  · rename_i x y; cases hqe
    simp only [Tm.B_br, evalBr, beq_iff_eq] at this
    simp [lin_eval, this]
  · cases hqe

theorem neqsOf_holds {ρ : Env} {P : Path} (hP : P.Holds ρ) : ∀ e ∈ neqsOf P, e.eval ρ ≠ 0 := by
  intro e he
  simp only [neqsOf, List.mem_filterMap] at he
  obtain ⟨q, hq, hqe⟩ := he
  have := hP q hq
  split at hqe
  · rename_i x y; cases hqe
    simp only [Tm.B_br, evalBr, beq_eq_false_iff_ne, ne_eq] at this
    simp only [LinW.eval_sub, lin_eval]
    intro h; exact this (by bv_omega)
  · cases hqe

theorem decLin_sound : DecSound decLin := by
  intro ρ P c b h hP
  have hl := litOf_B ρ c
  unfold decLin at h
  simp only at h
  split at h
  · rename_i x y hxy
    rw [hxy] at hl
    simp only [Tm.B_br, evalBr] at hl
    split at h
    · rename_i hs
      cases h
      have := spans_sound ρ hs (eqsOf_holds hP)
      simp only [LinW.eval_sub, lin_eval] at this
      have e : x.W ρ = y.W ρ := by bv_omega
      rw [hl, e]; simp
    · split at h
      · rename_i _ hn
        cases h
        obtain ⟨r, hr, hsp⟩ := List.any_eq_true.1 hn
        have hne := neqsOf_holds hP r hr
        have hxy' : x.W ρ ≠ y.W ρ := by
          intro e
          apply hne
          apply spans_sound ρ hsp
          intro e' he'
          rcases List.mem_cons.1 he' with rfl | he'
          · simp [lin_eval, e]
          · exact eqsOf_holds hP e' he'
        have hf : (x.W ρ == y.W ρ) = false := by simpa using hxy'
        rw [hl, hf]; cases (litOf c).2 <;> rfl
      · cases h
  · cases h

theorem decArith1Using_sound (linSearch : Bool) {ref : List (Tm × Bool) → Bool}
    (href : RefSound ref) : DecSound (decArith1Using linSearch ref) := by
  intro ρ P c b h hP
  unfold decArith1Using at h
  cases hlk : Path.lookup P c with
  | some bb => rw [hlk] at h; exact lookup_sound ρ P c b (hlk.trans h) hP
  | none =>
  rw [hlk] at h; simp only at h
  cases hdl : (if linSearch then decLin P c else none) with
  | some bb =>
    rw [hdl] at h
    cases linSearch <;> simp at hdl
    exact decLin_sound ρ P c b (hdl.trans h) hP
  | none =>
    rw [hdl] at h; simp only at h
    split at h
    · cases h
    · have hl := litOf_B ρ c
      have hR : ∀ R' ∈ hypLists P (litOf c), ∀ q ∈ R', q.1.B ρ = q.2 :=
        fun R' hR' q hq => hP q (hypLists_sub P _ R' hR' q hq)
      split at h
      · rename_i hr; cases h
        obtain ⟨R', hR', hr⟩ := List.any_eq_true.1 hr
        apply Classical.byContradiction; intro hc
        apply href _ hr ρ
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · simp only; revert hl hc; cases c.B ρ <;> cases (litOf c).1.B ρ <;> cases (litOf c).2 <;> simp
        · exact hR R' hR' q hq
      · split at h
        · rename_i hr; cases h
          obtain ⟨R', hR', hr⟩ := List.any_eq_true.1 hr
          apply Classical.byContradiction; intro hc
          apply href _ hr ρ
          intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · simp only; revert hl hc; cases c.B ρ <;> cases (litOf c).1.B ρ <;> cases (litOf c).2 <;> simp
          · exact hR R' hR' q hq
        · cases h

theorem decArith1_sound {ref : List (Tm × Bool) → Bool} (href : RefSound ref) :
    DecSound (decArith1 ref) :=
  decArith1Using_sound true href

theorem substVar_eval (ρ : Env) (v : Nat) (k : Word) (hv : ρ.w v = k) :
    ∀ t, (substVar v k t).eval ρ = t.eval ρ := by
  intro t
  induction t with
  | var i =>
    by_cases h : i = v
    · subst h; simp [substVar, Tm.eval, hv]
    · simp [substVar, h, Tm.eval]
  | hv => rfl
  | lit => rfl
  | blit => rfl
  | mvar => rfl
  | _ => simp_all [substVar, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M] <;> rfl

theorem small_toInt {k : Int} (h : smallInt k = true) : (BitVec.ofInt 64 k).toInt = k := by
  unfold smallInt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega

theorem lowerOf_sound {dec : Path → Tm → Option Bool} (hd : DecSound dec) {P : Path} {v : Nat}
    {lo : Int} (h : lowerOf dec P v = some lo) {ρ : Env} (hP : P.Holds ρ) : lo ≤ (ρ.w v).toInt := by
  have h1 := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  have h2 := hd ρ P _ false h1.2 hP
  have h3 : ¬ ((ρ.w v).slt (BitVec.ofInt 64 lo) = true) := by
    intro hc; rw [show (Tm.br .blt (.var v) (.lit (BitVec.ofInt 64 lo))).B ρ =
      (ρ.w v).slt (BitVec.ofInt 64 lo) from rfl, hc] at h2; cases h2
  rw [BitVec.slt_iff_toInt_lt, small_toInt h1.1] at h3
  omega

theorem upperOf_sound {dec : Path → Tm → Option Bool} (hd : DecSound dec) {P : Path} {v : Nat}
    {hi : Int} (h : upperOf dec P v = some hi) {ρ : Env} (hP : P.Holds ρ) : (ρ.w v).toInt ≤ hi := by
  have h1 := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  have h2 := hd ρ P _ false h1.2 hP
  have h3 : ¬ ((BitVec.ofInt 64 hi).slt (ρ.w v) = true) := by
    intro hc; rw [show (Tm.br .blt (.lit (BitVec.ofInt 64 hi)) (.var v)).B ρ =
      (BitVec.ofInt 64 hi).slt (ρ.w v) from rfl, hc] at h2; cases h2
  rw [BitVec.slt_iff_toInt_lt, small_toInt h1.1] at h3
  omega

/-- The case of the variable's own value decides the condition. -/
theorem caseRes_sound {dec : Path → Tm → Option Bool} (hd : DecSound dec) {P : Path} {c : Tm}
    {v : Nat} {ρ : Env} (hP : P.Holds ρ) {r : Option Bool}
    (h : caseRes dec P c v (ρ.w v).toInt = some r) : ∀ b, r = some b → c.B ρ = b := by
  have hw : ρ.w v = BitVec.ofInt 64 (ρ.w v).toInt := BitVec.ofInt_toInt.symm
  have hB : ∀ t, (norm (substVar v (BitVec.ofInt 64 (ρ.w v).toInt) t)).B ρ = t.B ρ := by
    intro t; rw [norm_B]; unfold Tm.B; rw [substVar_eval ρ v _ hw]
  have hP' : Path.Holds ρ (P.map fun q => (norm (substVar v (BitVec.ofInt 64 (ρ.w v).toInt) q.1), q.2)) := by
    intro q hq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
    simp only; rw [hB]; exact hP q0 hq0
  intro b hb
  subst hb
  unfold caseRes at h
  simp only at h
  split at h
  · rename_i hf
    exfalso
    obtain ⟨q, hq, hfq⟩ := List.any_eq_true.1 hf
    have := hP' q hq
    unfold falseLit at hfq
    split at hfq
    · rename_i x hx
      rw [hx] at this
      have : x = q.2 := this
      simp [this] at hfq
    · cases hfq
  · cases hdc : dec _ _ <;> rw [hdc] at h <;> simp only [Option.map_none, Option.map_some,
      reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [← hB c]; exact hd ρ _ _ _ hdc hP'

theorem splitGo_sound {dec : Path → Tm → Option Bool} {P : Path} {c : Tm} {v : Nat} :
    ∀ (ks : List Int) (r : Option Bool) (b : Bool), splitGo dec P c v ks r = some b →
      (r = none ∨ r = some b) ∧
        ∀ k ∈ ks, caseRes dec P c v k = some none ∨ caseRes dec P c v k = some (some b)
  | [], r, b, h => by simp only [splitGo] at h; subst h; exact ⟨.inr rfl, by simp⟩
  | k :: ks, r, b, h => by
    simp only [splitGo] at h
    split at h
    · cases h
    · rename_i hk
      obtain ⟨h1, h2⟩ := splitGo_sound ks r b h
      refine ⟨h1, fun k' hk' => ?_⟩
      rcases List.mem_cons.1 hk' with rfl | hk'
      · exact .inl hk
      · exact h2 k' hk'
    · rename_i b0 hk
      split at h
      · obtain ⟨h1, h2⟩ := splitGo_sound ks (some b0) b h
        have e : b0 = b := by simpa using h1
        subst e
        refine ⟨.inl rfl, fun k' hk' => ?_⟩
        rcases List.mem_cons.1 hk' with rfl | hk'
        · exact .inr hk
        · exact h2 k' hk'
      · rename_i b' 
        split at h
        · rename_i he
          obtain ⟨h1, h2⟩ := splitGo_sound ks (some b') b h
          have e : b' = b := by simpa using h1
          subst e
          have e2 : b0 = b' := by simpa using he
          subst e2
          refine ⟨h1, fun k' hk' => ?_⟩
          rcases List.mem_cons.1 hk' with rfl | hk'
          · exact .inr hk
          · exact h2 k' hk'
        · cases h

theorem splitOn_sound {dec : Path → Tm → Option Bool} (hd : DecSound dec) {P : Path} {c : Tm}
    {v : Nat} {b : Bool} (h : splitOn dec P c v = some b) {ρ : Env} (hP : P.Holds ρ) : c.B ρ = b := by
  unfold splitOn at h
  split at h
  · rename_i lo hi hlo hhi
    split at h
    · cases h
    · rename_i hr
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt] at hr
      have l1 := lowerOf_sound hd hlo hP
      have u1 := upperOf_sound hd hhi hP
      obtain ⟨_, h2⟩ := splitGo_sound _ none b h
      have hmem : (ρ.w v).toInt ∈ (List.range ((hi - lo).toNat + 1)).map fun (i : Nat) => lo + (i : Int) := by
        refine List.mem_map.2 ⟨((ρ.w v).toInt - lo).toNat, List.mem_range.2 (by omega), ?_⟩
        omega
      rcases h2 _ hmem with hc | hc
      · -- impossible: the case's path is false
        exfalso
        unfold caseRes at hc
        simp only at hc
        split at hc
        · rename_i hf
          have hw : ρ.w v = BitVec.ofInt 64 (ρ.w v).toInt := BitVec.ofInt_toInt.symm
          obtain ⟨q, hq, hfq⟩ := List.any_eq_true.1 hf
          obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
          have hh := hP q0 hq0
          unfold falseLit at hfq
          simp only at hfq
          split at hfq
          · rename_i x hx
            have : (norm (substVar v (BitVec.ofInt 64 (ρ.w v).toInt) q0.1)).B ρ = q0.1.B ρ := by
              rw [norm_B]; unfold Tm.B; rw [substVar_eval ρ v _ hw]
            rw [hx, hh] at this
            have : x = q0.2 := this
            simp [this] at hfq
          · cases hfq
        · cases hdc : dec _ _ <;> rw [hdc] at hc <;> simp at hc
      · exact caseRes_sound hd hP hc b rfl
  · cases h

theorem decSplit_sound {dec : Path → Tm → Option Bool} (hd : DecSound dec) : DecSound (decSplit dec) := by
  intro ρ P c b h hP
  obtain ⟨v, _, hv⟩ := List.exists_of_findSome?_eq_some h
  exact splitOn_sound hd hv hP

theorem iteFix_eval (ρ : Env) (c : Tm) (v : Bool) (hc : c.B ρ = v) :
    ∀ t, (iteFix c v t).eval ρ = t.eval ρ := by
  intro t
  induction t with
  | ite d a b ihd iha ihb =>
    unfold iteFix
    split
    · rename_i hd
      have hd : d = c := by simpa using hd
      subst hd
      have e : (Tm.ite d a b).eval ρ = if d.B ρ = true then a.eval ρ else b.eval ρ := rfl
      rw [e, hc]; cases v <;> simp [iha, ihb]
    · show (if (Tm.eval ρ (iteFix c v d)).B then _ else _) = (if (Tm.eval ρ d).B then _ else _)
      rw [ihd, iha, ihb]
  | b2w d ihd =>
    unfold iteFix
    split
    · rename_i hd
      have hd : d = c := by simpa using hd
      subst hd
      show V.w (bool64 v) = V.w (bool64 (d.B ρ))
      rw [hc]
    · show V.w (bool64 (Tm.eval ρ (iteFix c v d)).B) = V.w (bool64 (Tm.eval ρ d).B)
      rw [ihd]
  | hv => rfl
  | lit => rfl
  | blit => rfl
  | mvar => rfl
  | var => rfl
  | _ => simp_all [iteFix, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M] <;> rfl

theorem iteSimp_sound {dec : Path → Tm → Option Bool} (hd : DecSound dec) {P P' : Path} {c c' : Tm}
    (h : iteSimp dec P c = some (P', c')) {ρ : Env} (hP : P.Holds ρ) :
    P'.Holds ρ ∧ c'.B ρ = c.B ρ := by
  unfold iteSimp at h
  simp only at h
  split at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hfx : ∀ dv ∈ (((c :: P.map (·.1)).flatMap itesOf).eraseDups.filterMap
        fun d => (dec P d).map (d, ·)), dv.1.B ρ = dv.2 := by
      intro dv hdv
      obtain ⟨d, _, hdv⟩ := List.mem_filterMap.1 hdv
      cases hdd : dec P d <;> rw [hdd] at hdv <;> simp only [Option.map_none, Option.map_some,
        reduceCtorEq, Option.some.injEq] at hdv
      subst hdv
      exact hd ρ P d _ hdd hP
    have hf : ∀ (L : List (Tm × Bool)), (∀ dv ∈ L, dv.1.B ρ = dv.2) →
        ∀ t, (L.foldl (fun t dv => iteFix dv.1 dv.2 t) t).eval ρ = t.eval ρ := by
      intro L
      induction L with
      | nil => intro _ t; rfl
      | cons dv L ih =>
        intro hL t
        simp only [List.foldl_cons]
        rw [ih (fun e he => hL e (List.mem_cons_of_mem _ he)),
          iteFix_eval ρ dv.1 dv.2 (hL dv List.mem_cons_self)]
    have hB : ∀ t, (norm ((((c :: P.map (·.1)).flatMap itesOf).eraseDups.filterMap
        fun d => (dec P d).map (d, ·)).foldl (fun t dv => iteFix dv.1 dv.2 t) t)).B ρ = t.B ρ := by
      intro t; rw [norm_B]; unfold Tm.B; rw [hf _ hfx]
    refine ⟨?_, hB c⟩
    intro q hq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
    simp only; rw [hB]; exact hP q0 hq0

theorem iteTo_eval (ρ : Env) (t0 r : Tm) (h : t0.eval ρ = r.eval ρ) :
    ∀ t, (iteTo t0 r t).eval ρ = t.eval ρ := by
  intro t
  induction t with
  | ite d a b ihd iha ihb =>
    unfold iteTo
    split
    · rename_i he; subst he; exact h.symm
    · show (if (Tm.eval ρ (iteTo t0 r d)).B then _ else _) = (if (Tm.eval ρ d).B then _ else _)
      rw [ihd, iha, ihb]
  | _ =>
    unfold iteTo
    split
    · rename_i he; subst he; exact h.symm
    · simp_all [Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M] <;> rfl

theorem collOf_sound {dec : Path → Tm → Option Bool} (hd : DecSound dec) {P : Path} {t : Tm}
    {tr : Tm × Tm} (h : collOf dec P t = some tr) {ρ : Env} (hP : P.Holds ρ) :
    tr.1.eval ρ = tr.2.eval ρ := by
  cases t with
  | ite d a b =>
    have hext : ∀ v : Bool, d.B ρ = v → (P ++ [(d, v)]).Holds ρ := by
      intro v hv q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact hP q hq
      · simp only [List.mem_singleton] at hq; subst hq; exact hv
    have e : (Tm.ite d a b).eval ρ = if d.B ρ = true then a.eval ρ else b.eval ρ := rfl
    by_cases hw : (a.isW && b.isW) = true
    · have ha : a.isW = true := (Bool.and_eq_true_iff.1 hw).1
      have hb : b.isW = true := (Bool.and_eq_true_iff.1 hw).2
      have hab : ∀ v : Bool, d.B ρ = v → dec (P ++ [(d, v)]) (.br .beq a b) = some true →
          a.eval ρ = b.eval ρ := by
        intro v hv hq
        have := hd ρ _ _ _ hq (hext v hv)
        simp only [Tm.B_br, evalBr] at this
        exact Tm.eval_eq_of_W ha hb ρ (by simpa using this)
      by_cases h1 : dec (P ++ [(d, false)]) (.br .beq a b) = some true
      · have : collOf dec P (.ite d a b) = some (.ite d a b, a) := by
          simp [collOf, hw, h1]
        rw [this] at h; cases h
        show (Tm.ite d a b).eval ρ = a.eval ρ
        rw [e]
        cases hdv : d.B ρ
        · exact (hab false hdv h1).symm
        · rfl
      · by_cases h2 : dec (P ++ [(d, true)]) (.br .beq a b) = some true
        · have : collOf dec P (.ite d a b) = some (.ite d a b, b) := by
            simp [collOf, hw, h1, h2]
          rw [this] at h; cases h
          show (Tm.ite d a b).eval ρ = b.eval ρ
          rw [e]
          cases hdv : d.B ρ
          · rfl
          · exact hab true hdv h2
        · have : collOf dec P (.ite d a b) = none := by simp [collOf, hw, h1, h2]
          rw [this] at h; cases h
    · have : collOf dec P (.ite d a b) = none := by simp [collOf, hw]
      rw [this] at h; cases h
  | _ => simp [collOf] at h

theorem iteColl_sound {dec : Path → Tm → Option Bool} (hd : DecSound dec) {P P' : Path} {c c' : Tm}
    (h : iteColl dec P c = some (P', c')) {ρ : Env} (hP : P.Holds ρ) :
    P'.Holds ρ ∧ c'.B ρ = c.B ρ := by
  unfold iteColl at h
  simp only at h
  split at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hrs : ∀ tr ∈ (((c :: P.map (·.1)).flatMap itesT).eraseDups.filterMap (collOf dec P)),
        tr.1.eval ρ = tr.2.eval ρ := by
      intro tr htr
      obtain ⟨t, _, ht⟩ := List.mem_filterMap.1 htr
      exact collOf_sound hd ht hP
    have hf : ∀ (L : List (Tm × Tm)), (∀ tr ∈ L, tr.1.eval ρ = tr.2.eval ρ) →
        ∀ t, (L.foldl (fun t tr => iteTo tr.1 tr.2 t) t).eval ρ = t.eval ρ := by
      intro L
      induction L with
      | nil => intro _ t; rfl
      | cons tr L ih =>
        intro hL t
        simp only [List.foldl_cons]
        rw [ih (fun e he => hL e (List.mem_cons_of_mem _ he)),
          iteTo_eval ρ tr.1 tr.2 (hL tr List.mem_cons_self)]
    have hB : ∀ t, (norm ((((c :: P.map (·.1)).flatMap itesT).eraseDups.filterMap
        (collOf dec P)).foldl (fun t tr => iteTo tr.1 tr.2 t) t)).B ρ = t.B ρ := by
      intro t; rw [norm_B]; unfold Tm.B; rw [hf _ hrs]
    refine ⟨?_, hB c⟩
    intro q hq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
    simp only; rw [hB]; exact hP q0 hq0

theorem itePrep_sound {dec : Path → Tm → Option Bool} (hd : DecSound dec) {P P' : Path} {c c' : Tm}
    (h : itePrep dec P c = some (P', c')) {ρ : Env} (hP : P.Holds ρ) :
    P'.Holds ρ ∧ c'.B ρ = c.B ρ := by
  unfold itePrep at h
  split at h
  · rename_i P1 c1 h1
    obtain ⟨hP1, hc1⟩ := iteSimp_sound hd h1 hP
    split at h
    · rename_i r h2
      cases h
      obtain ⟨hP2, hc2⟩ := iteColl_sound hd h2 hP1
      exact ⟨hP2, hc2.trans hc1⟩
    · cases h; exact ⟨hP1, hc1⟩
  · exact iteColl_sound hd h hP

theorem decArithCore_sound {ref : List (Tm × Bool) → Bool} (href : RefSound ref) :
    DecSound (decArithCore ref) := by
  have hplain : ∀ ρ P c b, (match decArith1 ref P c with
      | some b => some b
      | none => decSplit (decArith1 ref) P c) = some b → P.Holds ρ → c.B ρ = b := by
    intro ρ P c b h hP
    split at h
    · rename_i b0 h0; cases h; exact decArith1_sound href ρ P c _ h0 hP
    · exact decSplit_sound (decArith1_sound href) ρ P c b h hP
  intro ρ P c b h hP
  unfold decArithCore at h
  simp only at h
  split at h
  · exact hplain ρ P c b h hP
  · split at h
    · exact hplain ρ P c b h hP
    · split at h
      · rename_i P' c' hs
        obtain ⟨hP', hc⟩ := itePrep_sound (decArith1_sound href) hs hP
        rw [← hc]
        refine hplain ρ _ c' b h ?_
        intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact hP' q hq
        · exact hP q (List.mem_filter.1 hq).1
      · exact hplain ρ P c b h hP

theorem eqOf_sound {ρ : Env} {q : Tm × Bool} {e : Tm × Word} (hq : q.1.B ρ = q.2)
    (h : eqOf q = some e) : e.1.eval ρ = (Tm.lit e.2).eval ρ := by
  unfold eqOf at h
  split at h
  · rename_i a k
    have hk : (a.W ρ == k) = true := hq
    have hk' : a.W ρ = k := beq_iff_eq.mp hk
    split at h
    · cases h
    · rename_i u c
      split at h
      · rename_i hc
        cases h
        have e1 : u.W ρ + c = k := hk'
        rw [Tm.eval_of_isW hc.2 ρ]
        show V.w (u.W ρ) = V.w (0 - c)
        rw [hc.1] at e1
        congr 1; bv_omega
      · split at h
        · rename_i ha
          cases h
          rw [Tm.eval_of_isW ha ρ]; show V.w _ = V.w k; rw [hk']
        · cases h
    · split at h
      · rename_i ha
        cases h
        rw [Tm.eval_of_isW ha ρ]; show V.w _ = V.w k; rw [hk']
      · cases h
  · cases h

theorem substEqs_B {ρ : Env} {P : Path} (hP : P.Holds ρ) (c : Tm) :
    (substEqs P c).B ρ = c.B ρ := by
  unfold substEqs
  rw [norm_B]
  have hall : ∀ e ∈ P.filterMap eqOf, e.1.eval ρ = (Tm.lit e.2).eval ρ := by
    intro e he
    obtain ⟨q, hq, hx⟩ := List.mem_filterMap.mp he
    exact eqOf_sound (hP q hq) hx
  suffices ∀ (es : List (Tm × Word)), (∀ e ∈ es, e.1.eval ρ = (Tm.lit e.2).eval ρ) → ∀ t : Tm,
      (es.foldl (fun t e => replaceTm e.1 (.lit e.2) t) t).B ρ = t.B ρ from this _ hall c
  intro es
  induction es with
  | nil => intro _ t; rfl
  | cons e es ih =>
    intro hes t
    simp only [List.foldl_cons]
    rw [ih (fun e' h => hes e' (List.mem_cons_of_mem _ h))]
    unfold Tm.B
    rw [replaceTm_eval ρ (hes e (List.mem_cons_self ..))]

theorem decArithWith_sound {ref : List (Tm × Bool) → Bool} (href : RefSound ref) :
    DecSound (decArithWith ref) := by
  intro ρ P c b h hP
  unfold decArithWith at h
  split at h
  · rename_i b0 h0; cases h; exact decArithCore_sound href ρ P c _ h0 hP
  · simp only at h
    split at h
    · cases h
    · rw [← substEqs_B hP c]
      exact decArithCore_sound href ρ P _ b h hP

theorem decFast_sound : DecSound decFast := decArith1_sound refutes_sound'

/-- Two tiers: `decFast` first, `dec` only where it is undecided. -/
def decTwo (dec : Path → Tm → Option Bool) : Path → Tm → Option Bool := fun P c =>
  match decFast P c with
  | some b => some b
  | none => dec P c

theorem decTwo_sound {dec : Path → Tm → Option Bool} (h : DecSound dec) : DecSound (decTwo dec) := by
  intro ρ P c b hd hP
  unfold decTwo at hd
  split at hd
  · rename_i b' hb; cases hd; exact decFast_sound ρ P c _ hb hP
  · exact h ρ P c b hd hP

theorem decArith_sound : DecSound decArith := decArithWith_sound refutes_sound'

/-! ## Hand-supplied lemmas and goals

A goal the checker cannot decide, or decides too slowly, is a list of literals: the path and the
condition, with the polarity the check needs (`(c, false) :: P` when it needs `c` true). A Lean
proof that no environment satisfies them (`HandGoal`) settles the condition before the search is
asked; an entry also settles any path that contains its literals, and each query of the search
(`ref`) that contains them. `prove` writes the goals it could not decide as such statements, with
`sorry` slots (docs/implementation/relational-checker.md, "Hand-supplied lemmas and goals"). -/

/-- No environment satisfies the literals. -/
abbrev HandGoal (e : List (Tm × Bool)) : Prop := ∀ ρ : Env, (∀ q ∈ e, q.1.B ρ = q.2) → False

/-- The facts the hand-proved goals give on a path: a goal `q :: W` whose other literals `W` are
    all on the path says that `q` does not hold, so `(q.1, !q.2)` does. -/
def handFacts (hs : HandRefs) (P : Path) : Path :=
  hs.filterMap fun e => match e with
    | q :: W => if W.all (P.contains ·) then some (q.1, !q.2) else none
    | [] => none

theorem handFacts_holds {hs : HandRefs} (hh : HandOk hs) {ρ : Env} {P : Path} (hP : P.Holds ρ) :
    (handFacts hs P).Holds ρ := by
  intro q hq
  obtain ⟨e, he, hq⟩ := List.mem_filterMap.1 hq
  match e, he, hq with
  | q' :: W, he, hq =>
    simp only at hq
    split at hq
    · rename_i hW
      cases hq
      cases hc : q'.1.B ρ <;> cases hb : q'.2 <;> simp only [Bool.not_true, Bool.not_false]
      all_goals first
        | rfl
        | (exfalso
           refine hh _ he ρ ?_
           intro r hr
           rcases List.mem_cons.1 hr with rfl | hr
           · rw [hc, hb]
           · exact hP r (List.contains_iff_mem.1 (List.all_eq_true.1 hW r hr)))
    · cases hq

/-- A condition settled by a hand-proved goal (either polarity), else by `dec` on the path with
    the goals' facts (`handFacts`). -/
def decHand (hs : HandRefs) (dec : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option Bool :=
  if hs.any (fun e => entryIn e ((c, false) :: P)) then some true
  else if hs.any (fun e => entryIn e ((c, true) :: P)) then some false
  else match handFacts hs P with
    | [] => dec P c
    | F => dec (P ++ F) c

theorem decHand_sound {hs : HandRefs} {dec : Path → Tm → Option Bool} (hh : HandOk hs)
    (hd : DecSound dec) : DecSound (decHand hs dec) := by
  intro ρ P c b h hP
  have hlit : ∀ v : Bool, hs.any (fun e => entryIn e ((c, v) :: P)) = true → c.B ρ = !v := by
    intro v hv
    obtain ⟨e, he, hsub⟩ := List.any_eq_true.1 hv
    cases hc : c.B ρ <;> cases v <;> try rfl
    all_goals
      exfalso
      refine hh e he ρ (entryIn_holds hsub ρ ?_)
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hc
      · exact hP q hq
  unfold decHand at h
  split at h
  · rename_i h1; cases h; exact hlit false h1
  · split at h
    · rename_i _ h2; cases h; exact hlit true h2
    · split at h
      · exact hd ρ P c b h hP
      · refine hd ρ _ c b h ?_
        intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact hP q hq
        · exact handFacts_holds hh hP q hq

/-- The decision with hand-proved goals: first as whole conditions, then inside each query. -/
def decH (hs : HandRefs) (ref : List (Tm × Bool) → Bool) : Path → Tm → Option Bool :=
  decHand hs (decArithWith fun L => ref L || hs.any fun e => entryIn e L)

theorem decH_sound {hs : HandRefs} {ref : List (Tm × Bool) → Bool} (hh : HandOk hs)
    (hr : RefSound ref) : DecSound (decH hs ref) := by
  refine decHand_sound hh (decArithWith_sound ?_)
  intro L h ρ hL
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact hr L h ρ hL
  · obtain ⟨e, he, hsub⟩ := List.any_eq_true.1 h
    exact hh e he ρ (entryIn_holds hsub ρ hL)

end NoCompiler.Rel
