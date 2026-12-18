import NoCompiler.ISA.Armv7EM.Typed.Checker

open NoCompiler NoCompiler.Logic NoCompiler.ISA.Armv7EM NoCompiler.ISA.Armv7EM.Typed

private def f : Fn :=
  { sig := {params := [1], inRegs := []}, entry := 0, offsets := [0, 4],
    regVar := [], fresh := 5, types := [] }

private def n := IExpr.var 1
private def x := IExpr.var 5
private def uint32 : List Constr := [.le (.lit 0) n, .lt n (.lit (2 ^ 32))]
private def initial (facts : List Constr) : Ty :=
  { regs := [(.r2, n), (.r4, n)], facts }

private def tests (instr : Option Instr) (s : Ty) (p : Ty → Bool) : Bool :=
  instr.any fun i => f.checkLowered 0 s i fun q => p q.ty

private def hasZero (s : Ty) (e : IExpr) : Bool :=
  s.flags.any fun fl =>
    !fl.sub && fl.a == e && fl.b == .lit 0 &&
    Fn.condFact (f.hypsOf s) fl 0#4 true == some (.eq e (.lit 0)) &&
    Fn.condFact (f.hypsOf s) fl 1#4 true == some (.not (.eq e (.lit 0))) &&
    (Fn.condFact (f.hypsOf s) fl 2#4 true).isNone

#guard tests (decodeNarrow16 0x0894) (initial uint32) (fun s =>
    s.reg .r4 == some x && hasZero s x &&
    ((Fn.UnsignedOp.quotient 2).facts n x).all (s.facts.contains ·))

#guard tests (decodeWide 0xf012 0x0203) (initial uint32) (fun s =>
    s.reg .r2 == some x && hasZero s x &&
    ((Fn.UnsignedOp.remainder 2).facts n x).all (s.facts.contains ·))

#guard tests (decodeNarrow16 0x3c01) (initial uint32) (fun s =>
    s.flags.any fun fl =>
      fl.sub && fl.a == n && fl.b == .lit 1 &&
      Fn.condFact (f.hypsOf s) fl 0#4 true == some (.eq n (.lit 1)) &&
      Fn.condFact (f.hypsOf s) fl 1#4 true == some (.not (.eq n (.lit 1))))

#guard tests (decodeNarrow16 0x0894) (initial []) (fun s =>
    s.flags.isNone &&
    ((Fn.UnsignedOp.quotient 2).facts n x).all (fun p => !s.facts.contains p))

-- The zero and nonzero paths of the actual LSRS establish the unroll threshold.
#guard tests (decodeNarrow16 0x0894) (initial uint32) (fun s =>
  s.flags.any fun fl =>
    (Fn.condFact (f.hypsOf s) fl 0#4 true).any (fun eq =>
      ent (eq :: f.hypsOf s) (.lt n (.lit 4))) &&
    (Fn.condFact (f.hypsOf s) fl 0#4 false).any (fun ne =>
      ent (ne :: f.hypsOf s) (.le (.lit 4) n)))

-- The zero path of the actual ANDS proves divisibility of the original count.
#guard tests (decodeWide 0xf012 0x0203) (initial uint32) (fun s =>
  s.flags.any fun fl =>
    (Fn.condFact (f.hypsOf s) fl 0#4 true).any (fun eq =>
      ent (eq :: f.hypsOf s) (.dvd 4 n)))

-- A non-low-bit mask never supplies remainder facts.
#guard (Fn.unsignedShape (.bin .and (.reg (some .r2)) (.lit 5#32))).isNone
