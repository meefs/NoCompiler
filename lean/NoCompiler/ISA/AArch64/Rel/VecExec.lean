import NoCompiler.ISA.AArch64.Rel.VecDefs

/-
Symbolic execution of the integer AdvSIMD instructions (docs/specification/equivalence.md, "AArch64",
"Vector registers"): lanes as word terms (VecDefs.lean), each instruction's lanes built as
upstream's evaluator builds them (`Arm64.execInstWithSvc`), the lanes at the instruction's
arrangement. A register held at another lane size is read through a change of layout: smaller
lanes put together (`or` of shifted lanes), or a larger lane cut (shift and mask).

What a class does not cover is `none` (the step is unsupported). Soundness: SoundVec*.lean.
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel Arm64

/-- The lane sizes. -/
def okE (e : Nat) : Bool := e == 8 || e == 16 || e == 32 || e == 64

/-- The mask of an `e`-bit lane in a word. -/
def lmaskW (e : Nat) : Word := BitVec.ofNat 64 (2 ^ e - 1)

/-- A factor's low 32 bits: a masked word's are the word's. -/
def low32X : Tm → LinW
  | .rop .and u (.lit 0xffffffff) => lin u
  | .rop .and (.lit 0xffffffff) u => lin u
  | t => .atom t

/-- The low 32 bits of an atom as a linear form: `low32F`'s, and a product's from its factors'
    with their 32-bit masks dropped, so a 32-bit multiply-add's factors (`ldrsh w` loads,
    masked) meet a lane product's (sign-extended loads). -/
def low32M : Nat → Tm → LinW
  | n + 1, .rop .mul a b =>
    let a' := (stripWith low32X (lin a)).toTm
    let b' := (stripWith low32X (lin b)).toTm
    .atom (.rop .mul (order a' b').1 (order a' b').2)
  | n, t => low32F n t

/-- A linear form with the same low 32 bits, its atoms' 32-bit extensions removed, also inside
    products. -/
def strip32M (l : LinW) : LinW := stripWith (low32M 2) l

/-- The low `e` bits of a word term; at 32 bits with the operands' own 32-bit extensions
    dropped, as a w register's value (`zx32T`), so a lane meets the scalar code's register. -/
def mskT (e : Nat) (t : Tm) : Tm :=
  if e = 32 then nf (.rop .and (strip32M (lin t)).toTm (.lit (lmaskW 32)))
  else if e < 64 then nf (.rop .and t (.lit (lmaskW e))) else t

/-- The width a word term is sign-extended from, if it is a sign extension. -/
def sxFrom : Tm → Option Nat
  | .ld .lb _ _ => some 8
  | .ld .lh _ _ => some 16
  | .ld .lw _ _ => some 32
  | .uop .sextb _ => some 8
  | .uop .sexth _ => some 16
  | .rwop .addw _ (.lit 0) => some 32
  | _ => none

/-- A sign extension from at most `e` bits. -/
def sxWithin (e : Nat) (t : Tm) : Bool :=
  match sxFrom t with
  | some k => decide (k ≤ e)
  | none => false

/-- The signed load of an unsigned one. -/
def sLd : LdOp → Option (LdOp × Nat)
  | .lbu => some (.lb, 8) | .lhu => some (.lh, 16) | .lwu => some (.lw, 32) | _ => none

/-- An `e`-bit lane sign-extended to a word: an unsigned load of the lane's bytes becomes the
    signed load, and a sign extension from at most `e` bits (masked or not) is itself. -/
def sxT (e : Nat) (t : Tm) : Tm :=
  let dflt := if e = 8 then nf (.uop .sextb t) else if e = 16 then nf (.uop .sexth t)
    else if e = 32 then nf (.rwop .addw t (.lit 0)) else t
  if sxWithin e t then t else
  match t with
  | .ld op M a =>
    match sLd op with
    | some (op', k) => if k = e then .ld op' M a else dflt
    | none => dflt
  | .rop .and (.lit m) x => if m = lmaskW e ∧ sxWithin e x then x else dflt
  | .rop .and x (.lit m) => if m = lmaskW e ∧ sxWithin e x then x else dflt
  | _ => dflt

/-- `r` lanes of size `e0` from lane `b` on, put together. -/
def joinT (σ : Side) (j e0 b : Nat) : Nat → Tm
  | 0 => .lit 0
  | k + 1 => nf (.rop .or (joinT σ j e0 b k) (nfSh .slli (σ.regs (vS j (b + k))) (e0 * k)))

/-- A load whose value is its bytes zero-extended. -/
def zxLd : LdOp → Bool
  | .ld | .lwu | .lhu | .lbu => true
  | _ => false

/-- The mask `m` keeps bits `e·k … e·k+e-1` of a word. -/
def keepsT (m : Word) (e k : Nat) : Bool := (m >>> (e * k)) &&& lmaskW e == lmaskW e

/-- Bits `e·k … e·k+e-1` of the load `op M a`: the load of those bytes when the load is unsigned
    and the bits are within it, else `dflt`. -/
def cutLd (e : Nat) (op : LdOp) (M a : Tm) (k : Nat) (dflt : Tm) : Tm :=
  if zxLd op && decide (e * (k + 1) ≤ 8 * op.width) then .ld (ldOfWidth (e / 8)) M (nf (.rop .add a (.lit (BitVec.ofNat 64 (k * (e / 8))))))
  else dflt

/-- Bits `e·k … e·k+e-1` of a word term: of an unsigned load, also under a mask that keeps those
    bits (a lane `ld1r`/`ld1 {…}[i]` loaded, `mskT`), the load of those bytes (so a register loaded
    whole or by lanes meets the same bytes loaded lane by lane), else a shift and a mask. -/
def cutT (e : Nat) (t : Tm) (k : Nat) : Tm :=
  match t with
  | .ld op M a => cutLd e op M a k (mskT e (nfSh .srli t (e * k)))
  | .rop .and (.lit m) (.ld op M a) =>
    if keepsT m e k then cutLd e op M a k (mskT e (nfSh .srli t (e * k)))
    else mskT e (nfSh .srli t (e * k))
  | .rop .and (.ld op M a) (.lit m) =>
    if keepsT m e k then cutLd e op M a k (mskT e (nfSh .srli t (e * k)))
    else mskT e (nfSh .srli t (e * k))
  | _ => mskT e (nfSh .srli t (e * k))

/-- Lane `i` of size `e` of `vj` (`e` one of the lane sizes, `i < 128 / e`). -/
def rdL (σ : Side) (j e i : Nat) : Tm :=
  let e0 := esOf (σ.regs (vL j))
  if e0 = e then σ.regs (vS j i)
  else if e0 < e then joinT σ j e0 (i * (e / e0)) (e / e0)
  else cutT e (σ.regs (vS j (i / (e0 / e)))) (i % (e0 / e))

/-- `vj` set to the lanes `f` of size `e`. -/
def wrV (σ : Side) (j e : Nat) (f : Nat → Tm) : Side :=
  { σ with regs := fun x =>
      if x = vL j then .lit (BitVec.ofNat 64 e)
      else if vS j 0 ≤ x ∧ x < vS j 16 then f (x - vS j 0) else σ.regs x }

/-- A 64-bit operation's lanes: those past the low 64 bits are zero. -/
def lowQ (q : Bool) (e : Nat) (f : Nat → Tm) : Nat → Tm :=
  fun i => if q || i < 64 / e then f i else .lit 0

/-! ## Three registers of the same arrangement -/

/-- `and`, `bic`, `orr`, `orn`, `eor` (opcode `00011`), lane by lane at `vn`'s layout. -/
def vlogicT (u : Bool) (size : BitVec 2) (e : Nat) (a b : Tm) : Option Tm :=
  let nb := mskT e (nf (.rop .xor b (.lit (-1))))
  match u, size.toNat with
  | false, 0 => some (nf (.rop .and a b))
  | false, 1 => some (nf (.rop .and a nb))
  | false, 2 => some (nf (.rop .or a b))
  | false, 3 => some (nf (.rop .or a nb))
  | true, 0 => some (nf (.rop .xor a b))
  | _, _ => none

/-- An arithmetic three-same lane: `add`/`sub` (`10000`), `mla`/`mls` (`10010`), `mul`
    (`10011`, `u = 0`). -/
def varith3T (u : Bool) (opc : Nat) (e : Nat) (d a b : Tm) : Option Tm :=
  if opc = 0b10000 then some (mskT e (nf (.rop (if u then .sub else .add) a b)))
  else if opc = 0b10010 then
    some (mskT e (nf (.rop (if u then .sub else .add) d (nf (.rop .mul a b)))))
  else if opc = 0b10011 ∧ u = false then some (mskT e (nf (.rop .mul a b)))
  else none

def vThreeSame (σ : Side) (q u : Bool) (size : BitVec 2) (rm : VReg) (opc : BitVec 5)
    (rn rd : VReg) : Option Side :=
  if opc = 0b00011#5 then
    let e := esOf (σ.regs (vL rn.toNat))
    match vlogicT u size e (.lit 0) (.lit 0) with
    | none => none
    | some _ =>
      some (wrV σ rd.toNat e (lowQ q e fun i =>
        (vlogicT u size e (rdL σ rn.toNat e i) (rdL σ rm.toNat e i)).getD (.lit 0)))
  else if size = 3#2 ∧ (q = false ∨ opc ≠ 0b10000#5) then none
  else
    let e := 8 <<< size.toNat
    match varith3T u opc.toNat e (.lit 0) (.lit 0) (.lit 0) with
    | none => none
    | some _ =>
      some (wrV σ rd.toNat e (lowQ q e fun i =>
        (varith3T u opc.toNat e (rdL σ rd.toNat e i) (rdL σ rn.toNat e i)
          (rdL σ rm.toNat e i)).getD (.lit 0)))

/-! ## Three registers of different arrangements -/

/-- A widening lane: `saddl`/`uaddl` (`0000`), `saddw` (`0001`), `ssubl` (`0010`), `ssubw`
    (`0011`), `smlal` (`1000`), `smlsl` (`1010`), `smull` (`1100`), and their unsigned forms. -/
def diffT (opc : Nat) (d w n m : Tm) : Option Tm :=
  match opc with
  | 0 => some (nf (.rop .add n m))
  | 1 => some (nf (.rop .add w m))
  | 2 => some (nf (.rop .sub n m))
  | 3 => some (nf (.rop .sub w m))
  | 8 => some (nf (.rop .add d (nf (.rop .mul n m))))
  | 10 => some (nf (.rop .sub d (nf (.rop .mul n m))))
  | 12 => some (nf (.rop .mul n m))
  | _ => none

def vThreeDiff (σ : Side) (q u : Bool) (size : BitVec 2) (rm : VReg) (opc : BitVec 4)
    (rn rd : VReg) : Option Side :=
  if size = 3#2 then none else
  let e := 8 <<< size.toNat
  let w := 2 * e
  let off := if q then 64 / e else 0
  let ext := fun t => if u then t else sxT e t
  let wext := fun t => if u then t else sxT w t
  match diffT opc.toNat (.lit 0) (.lit 0) (.lit 0) (.lit 0) with
  | none => none
  | some _ =>
    some (wrV σ rd.toNat w fun i => mskT w ((diffT opc.toNat (wext (rdL σ rd.toNat w i))
      (wext (rdL σ rn.toNat w i)) (ext (rdL σ rn.toNat e (i + off)))
      (ext (rdL σ rm.toNat e (i + off)))).getD (.lit 0)))

/-! ## Across lanes -/

/-- The sum of lanes `0 … k-1`. -/
def lsumT (f : Nat → Tm) : Nat → Tm
  | 0 => .lit 0
  | k + 1 => nf (.rop .add (lsumT f k) (f k))

/-- `addv` (`u = 0`, opcode `11011`), `saddlv`/`uaddlv` (opcode `00011`): the sum in lane 0. -/
def vAcross (σ : Side) (q u : Bool) (size : BitVec 2) (opc : BitVec 5) (rn rd : VReg) : Option Side :=
  if size = 3#2 ∨ (size = 2#2 ∧ q = false) then none else
  let e := 8 <<< size.toNat
  let long := decide (opc = 0b00011#5)
  if long = false ∧ ¬ (u = false ∧ opc = 0b11011#5) then none else
  let o := if long then 2 * e else e
  let S := lsumT (fun i => if long && !u then sxT e (rdL σ rn.toNat e i) else rdL σ rn.toNat e i)
    ((if q then 128 else 64) / e)
  some (wrV σ rd.toNat o fun i => if i = 0 then mskT o S else .lit 0)

/-! ## Shifts by an immediate -/

/-- The lane size of a shift by an immediate, as upstream computes it. -/
def shE (immh : BitVec 4) (immb : BitVec 3) : Nat :=
  if (immh ++ immb).toNat >= 64 then 64 else if (immh ++ immb).toNat >= 32 then 32
  else if (immh ++ immb).toNat >= 16 then 16 else 8

/-- `movi`'s 64-bit value for cmode 1110, as upstream computes it: the byte repeated (`op = 0`),
    or each bit of the byte as a byte of ones or zeros (`op = 1`). -/
def movD (op : Bool) (imm8 : BitVec 8) : BitVec 64 :=
  if !op then imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8
  else
    let b (i : Nat) : BitVec 8 := if imm8.getLsbD i then 0xff#8 else 0x00#8
    b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0

/-- `shl` (`0` `01010`), `ushr`/`sshr` (`1`/`0` `00000`), `ushll`/`sshll` (`1`/`0` `10100`, the
    widening `uxtl`/`sxtl` with a zero shift), `usra`/`ssra` (`1`/`0` `00010`). -/
def vImmShift (σ : Side) (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5)
    (rn rd : VReg) : Option Side :=
  if immh = 0#4 then
    -- `movi` with cmode 1110: a byte repeated, or bytes of all ones or zeros (`movi v.2d, #0`)
    if opc.getLsbD 0 = false ∧ opc.extractLsb' 1 4 = 0b1110#4 then
      let D := movD op (immb ++ rn)
      some (wrV σ rd.toNat 64 fun i => if i = 0 then .lit D else if i = 1 ∧ q = true then .lit D else .lit 0)
    else none
  else
  let e := shE immh immb
  let shl := (immh ++ immb).toNat - e
  let shr := 2 * e - (immh ++ immb).toNat
  let off := if q then 64 / e else 0
  if op = false ∧ opc = 0b01010#5 ∧ ¬ (immh.getLsbD 3 = true ∧ q = false) then
    some (wrV σ rd.toNat e (lowQ q e fun i => mskT e (nf (.rop .mul (rdL σ rn.toNat e i)
      (.lit (BitVec.ofNat 64 (2 ^ shl)))))))
  else if op = true ∧ opc = 0b10100#5 ∧ immh.getLsbD 3 = false then
    some (wrV σ rd.toNat (2 * e) fun i => if shl = 0 then rdL σ rn.toNat e (i + off) else
      mskT (2 * e) (nf (.rop .mul (rdL σ rn.toNat e (i + off))
      (.lit (BitVec.ofNat 64 (2 ^ shl))))))
  else if op = true ∧ opc = 0#5 ∧ ¬ (immh.getLsbD 3 = true ∧ q = false) then
    some (wrV σ rd.toNat e (lowQ q e fun i => nfSh .srli (rdL σ rn.toNat e i) shr))
  else if op = false ∧ opc = 0#5 ∧ ¬ (immh.getLsbD 3 = true ∧ q = false) then
    some (wrV σ rd.toNat e (lowQ q e fun i => mskT e (nfSh .srai (sxT e (rdL σ rn.toNat e i)) shr)))
  else if op = false ∧ opc = 0b10100#5 ∧ immh.getLsbD 3 = false then
    some (wrV σ rd.toNat (2 * e) fun i => mskT (2 * e) (nf (.rop .mul (sxT e (rdL σ rn.toNat e (i + off)))
      (.lit (BitVec.ofNat 64 (2 ^ shl))))))
  else if opc = 0b00010#5 ∧ ¬ (immh.getLsbD 3 = true ∧ q = false) then
    -- `usra`/`ssra`: the shifted lane added to the destination's
    some (wrV σ rd.toNat e (lowQ q e fun i => mskT e (nf (.rop .add (rdL σ rd.toNat e i)
      (if op then nfSh .srli (rdL σ rn.toNat e i) shr
       else nfSh .srai (sxT e (rdL σ rn.toNat e i)) shr)))))
  else none

/-! ## Saturating and narrowing lanes

Each such lane is an interpreted function of the lane words (`Tm.uf`, tag 9 of `fpU`,
SoundStep.lean): `vlaneU f` is upstream's lane function, so equal operations on equal lanes are
equal, and the soundness proof reads the lane off upstream's evaluator (SoundVecSat.lean). -/

/-- One step of upstream's `smaxv`/`umaxv`/`sminv`/`uminv` loop: the lane replaces the best so far
    when it is greater (smaller for `isMin`), signed unless `u`. -/
def bestStep (isMin u : Bool) (e : Nat) (cur lane : BitVec 128) : BitVec 128 :=
  let signBit : BitVec 128 := 1#128 <<< (e - 1)
  let key (x : BitVec 128) : BitVec 128 := if u then x else x ^^^ signBit
  if (if isMin then BitVec.ult (key lane) (key cur) else BitVec.ult (key cur) (key lane)) then lane
  else cur

/-- The lane functions tag 9 stands for, on 128-bit lanes: `e` the result lane size, `sh` a
    shift. Narrowing operations (`op` 0–10) read one lane of size `2 e`. -/
def vlaneR (op e sh : Nat) (A B : BitVec 128) : BitVec 128 :=
  match op with
  | 0 => aslSignedSat e (simdLaneSInt (2 * e) A)
  | 1 => aslUnsignedSat e (simdLaneUInt (2 * e) A)
  | 2 => aslUnsignedSat e (simdLaneSInt (2 * e) A)
  | 3 => intToSimdLane e (aslRShr (simdLaneUInt (2 * e) A) sh false)
  | 4 => intToSimdLane e (aslRShr (simdLaneUInt (2 * e) A) sh true)
  | 5 => aslUnsignedSat e (aslRShr (simdLaneSInt (2 * e) A) sh false)
  | 6 => aslUnsignedSat e (aslRShr (simdLaneSInt (2 * e) A) sh true)
  | 7 => aslSat e (aslRShr (simdLaneSInt (2 * e) A) sh false) false
  | 8 => aslSat e (aslRShr (simdLaneSInt (2 * e) A) sh true) false
  | 9 => aslSat e (aslRShr (simdLaneUInt (2 * e) A) sh false) true
  | 10 => aslSat e (aslRShr (simdLaneUInt (2 * e) A) sh true) true
  | 11 => aslSat e (simdLaneSInt e A + simdLaneSInt e B) false
  | 12 => aslSat e (simdLaneUInt e A + simdLaneUInt e B) true
  | 13 => aslSat e (simdLaneSInt e A - simdLaneSInt e B) false
  | 14 => aslSat e (simdLaneUInt e A - simdLaneUInt e B) true
  | 15 => intToSimdLane e (max (simdLaneSInt e A) (simdLaneSInt e B))
  | 16 => intToSimdLane e (max (simdLaneUInt e A) (simdLaneUInt e B))
  | 17 => intToSimdLane e (min (simdLaneSInt e A) (simdLaneSInt e B))
  | 18 => intToSimdLane e (min (simdLaneUInt e A) (simdLaneUInt e B))
  | 19 => bestStep false false e A B
  | 20 => bestStep false true e A B
  | 21 => bestStep true false e A B
  | 22 => bestStep true true e A B
  | _ => 0

/-- The lane function `f = op + 32 * size + 128 * sh` of two words: the result lane
    `8 <<< size` bits, zero-extended. -/
def vlaneU (f : Nat) (a b : Word) : Word :=
  let e := 8 <<< (f / 32 % 4)
  BitVec.ofNat 64 ((vlaneR (f % 32) e (f / 128) (a.zeroExtend 128) (b.zeroExtend 128)).toNat % 2 ^ e)

/-- The uninterpreted-function number of lane function `op` (`fpK 9 false f`, Exec.lean). -/
def vlaneK (op size sh : Nat) : Nat := 9 + 32 * (op + 32 * size + 128 * sh)

/-- The rounding constant of an unsigned shift right by `sh`. -/
def rndC (r : Bool) (sh : Nat) : Nat := if r && sh != 0 then 2 ^ (sh - 1) else 0

/-- An unsigned saturating (rounding) narrowing shift right of a `2e`-bit lane to `e` bits as a word
    term: `min ((lane + rounding) >>> sh, 2^e - 1)`; exact for `2e ≤ 32` (no carry out of the word). -/
def satNarrowT (e sh : Nat) (r : Bool) (t : Tm) : Tm :=
  .rop .minu (.sh .srli (.rop .add (mskT (2 * e) t) (.lit (BitVec.ofNat 64 (rndC r sh)))) sh)
    (.lit (BitVec.ofNat 64 (2 ^ e - 1)))

/-- The lane functions given as word terms instead of uninterpreted functions, so that different
    instruction sequences computing the same lanes meet (a goal the checker can decide): `uqxtn`
    (op 1), `uqshrn` (op 9) and `uqrshrn` (op 10) from 16- or 32-bit lanes. -/
def vlaneI (op size sh : Nat) (a : Tm) : Option Tm :=
  if 2 * (8 <<< size) ≤ 32 ∧ sh ≤ 32 then
    if op = 1 then some (satNarrowT (8 <<< size) 0 false a)
    else if op = 9 then some (satNarrowT (8 <<< size) sh false a)
    else if op = 10 then some (satNarrowT (8 <<< size) sh true a)
    else none
  else none

/-- The order key of a signed `e`-bit lane: `(t + 2^(e-1)) mod 2^e` orders as the lane's signed value. -/
def sKeyT (e : Nat) (t : Tm) : Tm := mskT e (.rop .add t (.lit (BitVec.ofNat 64 (2 ^ (e - 1)))))

/-- Upstream's signed key of `smaxv`/`sminv` (`bestStep`): the word with bit `e - 1` flipped. -/
def sFlipT (e : Nat) (t : Tm) : Tm := .rop .xor t (.lit (BitVec.ofNat 64 (2 ^ (e - 1))))

/-- The maxima and minima as word terms instead of uninterpreted functions, so that a `cmp`/`csel`
    network and a vector one meet (a goal a hand proof can close): `smax`/`umax` (ops 15/16) and
    `smin`/`umin` (17/18) of the low `e` bits; one step of `smaxv`/`umaxv` (19/20) and
    `sminv`/`uminv` (21/22), which compare the whole words as upstream's loop does (`bestStep`)
    and keep the low `e` bits. -/
def vlaneMM (op size : Nat) (a b : Tm) : Option Tm :=
  let e := 8 <<< size
  if size < 3 then
    if op = 15 then some (.ite (.br .bltu (sKeyT e a) (sKeyT e b)) (mskT e b) (mskT e a))
    else if op = 16 then some (.ite (.br .bltu (mskT e a) (mskT e b)) (mskT e b) (mskT e a))
    else if op = 17 then some (.ite (.br .bltu (sKeyT e a) (sKeyT e b)) (mskT e a) (mskT e b))
    else if op = 18 then some (.ite (.br .bltu (mskT e a) (mskT e b)) (mskT e a) (mskT e b))
    else if op = 19 then some (mskT e (.ite (.br .bltu (sFlipT e a) (sFlipT e b)) b a))
    else if op = 20 then some (mskT e (.ite (.br .bltu a b) b a))
    else if op = 21 then some (mskT e (.ite (.br .bltu (sFlipT e b) (sFlipT e a)) b a))
    else if op = 22 then some (mskT e (.ite (.br .bltu b a) b a))
    else none
  else none

/-- A lane-function term of one or two lanes. -/
def vlaneT (op size sh : Nat) (a b : Tm) : Tm :=
  match vlaneMM op size a b with
  | some t => t
  | none => (vlaneI op size sh a).getD (.uf (vlaneK op size sh) a b (.lit 0))

/-- A narrowing result: the `64 / e` lanes of size `e` from `g` of `vn`'s lanes of size `2 e`, in
    the low half (upper half zero), or with `q` in the upper half (`vd`'s low half kept). -/
def narrowV (σ : Side) (q : Bool) (e rn rd : Nat) (g : Tm → Tm) : Side :=
  let h := 64 / e
  wrV σ rd e fun i =>
    if q then (if i < h then rdL σ rd e i else g (rdL σ rn (2 * e) (i - h)))
    else (if i < h then g (rdL σ rn (2 * e) i) else .lit 0)

/-- Two-register miscellaneous: `xtn` (`0` `10010`), `sqxtun` (`1` `10010`), `sqxtn`/`uqxtn`
    (`0`/`1` `10100`), and their `2` forms. -/
def vTwoMisc (σ : Side) (q u : Bool) (size : BitVec 2) (opc : BitVec 5) (rn rd : VReg) : Option Side :=
  if size = 3#2 then none else
  let e := 8 <<< size.toNat
  if opc = 0b10010#5 then
    if u then some (narrowV σ q e rn.toNat rd.toNat fun t => vlaneT 2 size.toNat 0 t (.lit 0))
    else some (narrowV σ q e rn.toNat rd.toNat fun t => mskT e t)
  else if opc = 0b10100#5 then
    some (narrowV σ q e rn.toNat rd.toNat fun t => vlaneT (if u then 1 else 0) size.toNat 0 t (.lit 0))
  else none

/-- `saddlp`/`uaddlp` (`00010`) and `sadalp`/`uadalp` (`00110`): lanes `2i` and `2i+1` added at
    twice the width, the accumulating forms adding `vd`'s lane `i`. -/
def vPairLong (σ : Side) (q u : Bool) (size : BitVec 2) (opc : BitVec 5) (rn rd : VReg) : Option Side :=
  if size = 3#2 ∨ ¬ (opc = 0b00010#5 ∨ opc = 0b00110#5) then none else
  let e := 8 <<< size.toNat
  let ext := fun t => if u then t else sxT e t
  some (wrV σ rd.toNat (2 * e) (lowQ q (2 * e) fun i =>
    let sum := nf (.rop .add (ext (rdL σ rn.toNat e (2 * i))) (ext (rdL σ rn.toNat e (2 * i + 1))))
    mskT (2 * e) (if opc = 0b00110#5 then nf (.rop .add (rdL σ rd.toNat (2 * e) i) sum) else sum)))

/-- Byte population count written as a sum of the eight extracted bits. -/
def cntByteT (t : Tm) : Tm :=
  (List.range 8).foldl (fun acc i =>
    .rop .add acc (.rop .and (.sh .srli t i) (.lit 1))) (.lit 0)

def vCnt (σ : Side) (q : Bool) (rn rd : VReg) : Side :=
  wrV σ rd.toNat 8 (lowQ q 8 fun i => cntByteT (rdL σ rn.toNat 8 i))

/-- The result lane of a vector compare: all ones (`e` bits) where `c` holds, else zero. -/
def cmpT (e : Nat) (c : Tm) : Tm := .ite c (.lit (BitVec.ofNat 64 (2 ^ e - 1))) (.lit 0)

/-- `cmle #0` of an `e`-bit lane `a < 2^e` (signed `a ≤ 0`: `a = 0` or bit `e - 1` set): zero exactly
    when `a - 1 <u 2^(e-1) - 1`. -/
def le0T (e : Nat) (a : Tm) : Tm :=
  .ite (.br .bltu (.rop .sub a (.lit 1)) (.lit (BitVec.ofNat 64 (2 ^ (e - 1) - 1)))) (.lit 0)
    (.lit (BitVec.ofNat 64 (2 ^ e - 1)))

/-- Two-register miscellaneous, `u = 1`, 8-, 16- or 32-bit lanes: `neg` (`01011`), `cmle #0`
    (`01001`), `not` (`00101`, `size = 0`). -/
def vTwoMiscCmp (σ : Side) (q u : Bool) (size : BitVec 2) (opc : BitVec 5) (rn rd : VReg) :
    Option Side :=
  if size = 3#2 ∨ u = false then none else
  let e := 8 <<< size.toNat
  if opc = 0b01011#5 then
    some (wrV σ rd.toNat e (lowQ q e fun i => mskT e (nf (.rop .sub (.lit 0) (rdL σ rn.toNat e i)))))
  else if opc = 0b01001#5 then
    some (wrV σ rd.toNat e (lowQ q e fun i => le0T e (rdL σ rn.toNat e i)))
  else if opc = 0b00101#5 ∧ size = 0#2 then
    some (wrV σ rd.toNat 8 (lowQ q 8 fun i => mskT 8 (nf (.rop .xor (rdL σ rn.toNat 8 i) (.lit (-1))))))
  else none

def vTwoMiscAll (σ : Side) (q u : Bool) (size : BitVec 2) (opc : BitVec 5) (rn rd : VReg) : Option Side :=
  if !u && size == 0#2 && opc == 0b00101#5 then some (vCnt σ q rn rd)
  else match vTwoMisc σ q u size opc rn rd with
       | some σ' => some σ'
       | none =>
         match vPairLong σ q u size opc rn rd with
         | some σ' => some σ'
         | none => vTwoMiscCmp σ q u size opc rn rd

/-- The lane-function number of a narrowing shift: `shrn`/`rshrn` (`0` `1000r`), `sqshrun`/
    `sqrshrun` (`1` `1000r`), `sqshrn`/`sqrshrn` (`0` `1001r`), `uqshrn`/`uqrshrn` (`1` `1001r`). -/
def narrowShOp (op : Bool) (opc : BitVec 5) : Nat :=
  let r := if opc.getLsbD 0 then 1 else 0
  if opc.getLsbD 1 then (if op then 9 else 7) + r else (if op then 5 else 3) + r

/-- Narrowing shifts by an immediate (`opc` `100xx`, `immh<3> = 0`) and their `2` forms. -/
def vNarrowShift (σ : Side) (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5)
    (rn rd : VReg) : Option Side :=
  if immh = 0#4 ∨ immh.getLsbD 3 = true then none else
  if ¬ (opc = 0b10000#5 ∨ opc = 0b10001#5 ∨ opc = 0b10010#5 ∨ opc = 0b10011#5) then none else
  let e := shE immh immb
  let size := if e = 8 then 0 else if e = 16 then 1 else 2
  let shr := 2 * e - (immh ++ immb).toNat
  some (narrowV σ q e rn.toNat rd.toNat fun t => vlaneT (narrowShOp op opc) size shr t (.lit 0))

/-- Three-same saturating `sqadd`/`uqadd` (`00001`), `sqsub`/`uqsub` (`00101`), and
    `smax`/`umax` (`01100`), `smin`/`umin` (`01101`). -/
def vSatSame (σ : Side) (q u : Bool) (size : BitVec 2) (rm : VReg) (opc : BitVec 5) (rn rd : VReg) :
    Option Side :=
  let e := 8 <<< size.toNat
  let sop : Option Nat :=
    if opc = 0b00001#5 ∧ ¬ (size = 3#2 ∧ q = false) then some (if u then 12 else 11)
    else if opc = 0b00101#5 ∧ ¬ (size = 3#2 ∧ q = false) then some (if u then 14 else 13)
    else if opc = 0b01100#5 ∧ size ≠ 3#2 then some (if u then 16 else 15)
    else if opc = 0b01101#5 ∧ size ≠ 3#2 then some (if u then 18 else 17)
    else none
  sop.map fun o => wrV σ rd.toNat e (lowQ q e fun i =>
    vlaneT o size.toNat 0 (rdL σ rn.toNat e i) (rdL σ rm.toNat e i))

/-- Shifts by an immediate: `vImmShift`, else the narrowing shifts. -/
def vImmShiftAll (σ : Side) (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5)
    (rn rd : VReg) : Option Side :=
  match vImmShift σ q op immh immb opc rn rd with
  | some σ' => some σ'
  | none => vNarrowShift σ q op immh immb opc rn rd

/-- An unsigned halving add (`uhadd`, rounding: `urhadd`) of two `e`-bit lanes as a word term. -/
def halveT (e : Nat) (r : Bool) (a b : Tm) : Tm :=
  .sh .srli (.rop .add (.rop .add (mskT e a) (mskT e b)) (.lit (if r then 1 else 0))) 1

/-- Three-same `uhadd` (`1` `00000`) and `urhadd` (`1` `00010`), 8-, 16- or 32-bit lanes. -/
def vHalve (σ : Side) (q u : Bool) (size : BitVec 2) (rm : VReg) (opc : BitVec 5) (rn rd : VReg) :
    Option Side :=
  if u = true ∧ size ≠ 3#2 ∧ (opc = 0b00000#5 ∨ opc = 0b00010#5) then
    let e := 8 <<< size.toNat
    some (wrV σ rd.toNat e (lowQ q e fun i =>
      halveT e (decide (opc = 0b00010#5)) (rdL σ rn.toNat e i) (rdL σ rm.toNat e i)))
  else none

/-- A lane of `ushl`/`sshl` (`u`: logical): `a` shifted by the signed low byte of `b`, left when it
    is not negative, else right; past the lane width zero (or the sign, `sshl`). -/
def shlRegT (u : Bool) (e : Nat) (a b : Tm) : Tm :=
  let mask := Tm.lit (BitVec.ofNat 64 (2 ^ e - 1))
  let b8 := Tm.rop .and b (.lit 0xff)
  let n := Tm.rop .and (.rop .sub (.lit 0) b) (.lit 0xff)
  let L := Tm.ite (.br .bltu b8 (.lit (BitVec.ofNat 64 e))) (.rop .and (.rop .sll a b8) mask) (.lit 0)
  let R := if u then Tm.ite (.br .bltu n (.lit (BitVec.ofNat 64 e))) (.rop .srl a n) (.lit 0)
    else Tm.rop .and (.rop .sra (.sh .srai (.sh .slli a (64 - e)) (64 - e))
      (.ite (.br .bltu n (.lit 64)) n (.lit 63))) mask
  .ite (.br .bne (.rop .and b (.lit 0x80)) (.lit 0)) R L

/-- Three-same `ushl`/`sshl` (`u` `01000`) by a register, 8-, 16- or 32-bit lanes. -/
def vShlReg (σ : Side) (q u : Bool) (size : BitVec 2) (rm : VReg) (opc : BitVec 5) (rn rd : VReg) :
    Option Side :=
  if opc = 0b01000#5 ∧ size ≠ 3#2 then
    let e := 8 <<< size.toNat
    some (wrV σ rd.toNat e (lowQ q e fun i => shlRegT u e (rdL σ rn.toNat e i) (rdL σ rm.toNat e i)))
  else none

/-- Three-same unsigned compares, 8-, 16- or 32-bit lanes: `cmhi` (`1` `00110`), `cmhs`
    (`1` `00111`). -/
def vCmpReg (σ : Side) (q u : Bool) (size : BitVec 2) (rm : VReg) (opc : BitVec 5) (rn rd : VReg) :
    Option Side :=
  if u = true ∧ size ≠ 3#2 ∧ (opc = 0b00110#5 ∨ opc = 0b00111#5) then
    let e := 8 <<< size.toNat
    some (wrV σ rd.toNat e (lowQ q e fun i =>
      cmpT e (if opc = 0b00110#5 then .br .bltu (rdL σ rm.toNat e i) (rdL σ rn.toNat e i)
        else .br .bgeu (rdL σ rn.toNat e i) (rdL σ rm.toNat e i))))
  else none

/-- Three-same: `vThreeSame`, else the saturating and min/max lanes, else the halving adds, else
    the shifts by a register, else the unsigned compares. -/
def vThreeSameAll (σ : Side) (q u : Bool) (size : BitVec 2) (rm : VReg) (opc : BitVec 5)
    (rn rd : VReg) : Option Side :=
  match vThreeSame σ q u size rm opc rn rd with
  | some σ' => some σ'
  | none =>
    match vSatSame σ q u size rm opc rn rd with
    | some σ' => some σ'
    | none =>
      match vHalve σ q u size rm opc rn rd with
      | some σ' => some σ'
      | none =>
        match vShlReg σ q u size rm opc rn rd with
        | some σ' => some σ'
        | none => vCmpReg σ q u size rm opc rn rd

/-- The best lane of `L k`, …, `L (n - 1)` from `acc`, one `vlaneT op` step per lane. -/
def bestT (op size : Nat) (L : Nat → Tm) (acc : Tm) (k n : Nat) : Tm :=
  (List.range' k (n - k)).foldl (fun t i => vlaneT op size 0 t (L i)) acc

/-- `smaxv`/`umaxv` (`01010`), `sminv`/`uminv` (`11010`): upstream's loop, the best lane in lane 0.
    `umaxv` starts from zero and lane 0, the others from lane 0 and lane 1. -/
def vMinMaxV (σ : Side) (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5) : Option Side :=
  if size = 3#2 ∨ (size = 2#2 ∧ q = false) then none else
  if ¬ (opc = 0b01010#5 ∨ opc = 0b11010#5) then none else
  let e := 8 <<< size.toNat
  let n := (if q then 128 else 64) / e
  let isMin := decide (opc = 0b11010#5)
  let op := 19 + (if isMin then 2 else 0) + (if u then 1 else 0)
  let L := fun i => rdL σ rn.toNat e i
  let B := if u ∧ isMin = false then bestT op size.toNat L (.lit 0) 0 n
    else bestT op size.toNat L (L 0) 1 n
  some (wrV σ rd.toNat e fun i => if i = 0 then B else .lit 0)

def vAcrossAll (σ : Side) (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5) : Option Side :=
  match vAcross σ q u size opc rn rd with
  | some σ' => some σ'
  | none => vMinMaxV σ q u size opc rn rd

/-! ## Permutes

`uzp1`/`uzp2`/`zip1`/`zip2`/`trn1`/`trn2` (`simdPermute`) and `ext` (`simdExt`) move lanes: each
result lane is a lane of a source register, exactly. -/

/-- The source of result lane `i` of a permute over `n` lanes: from `rm` (`true`) or `rn`, and its
    index. Upstream's loops: `uzp` `001`/`101`, `zip` `011`/`111`, `trn` `010`/`110`. -/
def permSrc (opc : BitVec 3) (n i : Nat) : Bool × Nat :=
  let h := n / 2
  if opc = 0b001#3 then (decide (h ≤ i), if i < h then 2 * i else 2 * (i - h))
  else if opc = 0b101#3 then (decide (h ≤ i), if i < h then 2 * i + 1 else 2 * (i - h) + 1)
  else if opc = 0b011#3 then (i % 2 == 1, i / 2)
  else if opc = 0b111#3 then (i % 2 == 1, h + i / 2)
  else if opc = 0b010#3 then (i % 2 == 1, 2 * (i / 2))
  else (i % 2 == 1, 2 * (i / 2) + 1)

def vPermute (σ : Side) (q : Bool) (size : BitVec 2) (rm : BitVec 5) (opc : BitVec 3)
    (rn rd : BitVec 5) : Option Side :=
  if (size = 3#2 ∧ q = false) ∨ opc = 0#3 ∨ opc = 4#3 then none else
  let e := 8 <<< size.toNat
  let n := (if q then 128 else 64) / e
  some (wrV σ rd.toNat e fun i =>
    if i < n then rdL σ (if (permSrc opc n i).1 then rm else rn).toNat e (permSrc opc n i).2
    else .lit 0)

/-- `ext`: byte `i` of the result is byte `i + idx` of `rn` then `rm` (the low halves when `q` is
    clear). -/
def vExt (σ : Side) (q : Bool) (rm : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) : Option Side :=
  if q = false ∧ imm4.getLsbD 3 = true then none else
  -- a `.16b` shift by whole lanes of the registers' current size (`ext v1.16b, v0.16b, v0.16b, #8`
  -- on `.4s` lanes): the lanes kept whole, so a later floating-point read of them is the lanes'
  -- terms, not joins of their bytes
  let e0 := esOf (σ.regs (vL rn.toNat))
  if q = true ∧ e0 ≠ 8 ∧ esOf (σ.regs (vL rm.toNat)) = e0 ∧ imm4.toNat * 8 % e0 = 0 then
    let k := imm4.toNat * 8 / e0
    let n0 := 128 / e0
    some (wrV σ rd.toNat e0 fun i =>
      if i < n0 then
        (if i + k < n0 then rdL σ rn.toNat e0 (i + k) else rdL σ rm.toNat e0 (i + k - n0))
      else .lit 0)
  else
  let n := if q then 16 else 8
  some (wrV σ rd.toNat 8 fun i =>
    if i < n then
      (if i + imm4.toNat < n then rdL σ rn.toNat 8 (i + imm4.toNat)
       else rdL σ rm.toNat 8 (i + imm4.toNat - n))
    else .lit 0)

/-! ## Dot product (the extension layer's `SDOT`/`UDOT`, `Ext/Dot.lean`) -/

/-- A byte lane as the dot product's integer: zero- or sign-extended. -/
def dotX (unsigned : Bool) (t : Tm) : Tm := if unsigned then t else sxT 8 t

/-- Result lane `e`: the old lane plus four byte products, modulo 2^32. -/
def dotLane (σ : Side) (d : NoCompiler.ISA.AArch64.Ext.Dot.Instr) (e : Nat) : Tm :=
  let j := match d.index with
    | none => 4 * e
    | some x => 4 * x.val
  let p := fun k => nf (.rop .mul (dotX d.unsigned (rdL σ d.rn.toNat 8 (4 * e + k)))
    (dotX d.unsigned (rdL σ d.rm.toNat 8 (j + k))))
  mskT 32 (nf (.rop .add (rdL σ d.rd.toNat 32 e)
    (nf (.rop .add (nf (.rop .add (nf (.rop .add (p 0) (p 1))) (p 2))) (p 3)))))

/-- `SDOT`/`UDOT`: `Vd`'s 32-bit lanes, the upper two zero for the 64-bit form. -/
def vDot (σ : Side) (d : NoCompiler.ISA.AArch64.Ext.Dot.Instr) : Side :=
  wrV σ d.rd.toNat 32 fun e => if e < (if d.q then 4 else 2) then dotLane σ d e else .lit 0

/-! ## Multiply by element (the extension layer's `MUL`/`MLA`/`MLS`, `S/UMULL`, `S/UMLAL`,
`S/UMLSL`, `Ext/MulElem.lean`) -/

/-- The element size of a multiply by element. -/
def meEsz (d : NoCompiler.ISA.AArch64.Ext.MulElem.Instr) : Nat := if d.wide then 32 else 16

/-- Its result lane width: twice the element for the long forms. -/
def meW (d : NoCompiler.ISA.AArch64.Ext.MulElem.Instr) : Nat :=
  if d.long then 2 * meEsz d else meEsz d

/-- Its number of result lanes (the rest are zero). -/
def meN (d : NoCompiler.ISA.AArch64.Ext.MulElem.Instr) : Nat :=
  if d.long then 64 / meEsz d else (if d.q then 128 else 64) / meEsz d

/-- Result lane `e`: the old lane, plus or minus (or replaced by) the product of lane `e` of `Vn`
    (of its upper half for the `2` forms) and the indexed lane of `Vm`, sign-extended for the
    signed long forms, modulo the lane width. -/
def mulElemLane (σ : Side) (d : NoCompiler.ISA.AArch64.Ext.MulElem.Instr) (e : Nat) : Tm :=
  let esz := meEsz d
  let w := meW d
  let X := fun t => if d.long && !d.unsigned then sxT esz t else t
  let hi := if d.long && d.q then 64 / esz else 0
  let p := nf (.rop .mul (X (rdL σ d.rn.toNat esz (e + hi))) (X (rdL σ d.rm.toNat esz d.index.val)))
  mskT w (match d.acc with
    | .set => p
    | .add => nf (.rop .add (rdL σ d.rd.toNat w e) p)
    | .sub => nf (.rop .sub (rdL σ d.rd.toNat w e) p))

def vMulElem (σ : Side) (d : NoCompiler.ISA.AArch64.Ext.MulElem.Instr) : Side :=
  wrV σ d.rd.toNat (meW d) fun e => if e < meN d then mulElemLane σ d e else .lit 0

end NoCompiler.ISA.AArch64.Rel
