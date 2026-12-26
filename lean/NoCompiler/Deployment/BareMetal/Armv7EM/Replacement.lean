import NoCompiler.Deployment.BareMetal.Armv7EM.TypedStartup
import NoCompiler.Deployment.BareMetal.Armv7EM.HardwareRefine
import NoCompiler.Deployment.BareMetal.Armv7EM.InPlace
open NoCompiler.ISA.Armv7EM NoCompiler.ISA.Armv7EM.Typed

namespace NoCompiler.Deployment.BareMetal.Armv7EM.Flash
open NoCompiler.Deployment.BareMetal.Armv7EM.Flash

open NoCompiler.ISA.Armv7EM NoCompiler.ISA.Armv7EM.Typed

/-- ELF and closed-program evidence reusable across different legal power-on states. -/
structure LaunchCertificate (prof : Profile) (bytes : ByteArray) where
  board : Board
  image : NoCompiler.Deployment.ELF.Image.Image
  code : NoCompiler.ISA.Armv7EM.Code
  base : Nat
  bootDom : Dom32
  bootPerm : Perm32
  fuel : Nat
  program : List Fn
  callee : Addr32
  sig : Typed.Sig
  body : Dom32
  parsed : NoCompiler.Deployment.ELF.Image.parse bytes = some image
  boardOk : check board image = true
  bound : NoCompiler.Deployment.Binding.thumbBind image base code = true
  address : code.base = BitVec.ofNat 32 base
  bootProtected : NoCompiler.ISA.Armv7EM.Protected code bootPerm
  typed : NoCompiler.ISA.Armv7EM.Typed.Prog.check prof code [] program = true
  registered : (NoCompiler.ISA.Armv7EM.Typed.Prog.lib [] program).lookup callee = some (sig, body)
  /-- The launched function is total (not `partial`). -/
  total : sig.isPartial = false := by rfl

def LaunchCertificate.powerOn {prof : Profile} {bytes : ByteArray}
    (side : LaunchCertificate prof bytes) (seed : NoCompiler.ISA.Armv7EM.State) : NoCompiler.ISA.Armv7EM.State :=
  initial side.board side.image seed

/-- Startup conditions for a specific handoff. Replay, ABI entry and the typed
contract all refer to the same state reached from the cold-reset memory. -/
structure LaunchCertificate.Ready {prof : Profile} {bytes : ByteArray}
    (side : LaunchCertificate prof bytes) (T : TokEnv32) (args : Logic.Val × TokFp32)
    (seed out : NoCompiler.ISA.Armv7EM.State) : Prop where
  replay : NoCompiler.Deployment.BareMetal.Armv7EM.BootPrefix.run prof side.code side.bootPerm side.bootDom side.fuel
    (side.powerOn seed) = some out
  entry : NoCompiler.ISA.Armv7EM.Entry side.body side.callee out
  pre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre side.sig T args.1 args.2 out
  protectedCode : NoCompiler.ISA.Armv7EM.Protected side.code ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec side.sig T).perm args out)

theorem LaunchCertificate.Ready.start {prof : Profile} {bytes : ByteArray}
    {side : LaunchCertificate prof bytes} {T : TokEnv32} {args : Logic.Val × TokFp32}
    {seed out : NoCompiler.ISA.Armv7EM.State} (ready : side.Ready T args seed out) :
    NoCompiler.ISA.Armv7EM.HwRun prof side.bootDom (side.powerOn seed) out ∧ side.code.Loaded out.mem ∧
    NoCompiler.ISA.Armv7EM.Exec prof side.code ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec side.sig T).perm args out) side.body
      ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec side.sig T).Done args out) out :=
  check_after_boot ⟨side.parsed, side.boardOk⟩ side.bound side.address ready.replay
    side.bootProtected side.typed side.registered side.total ready.entry ready.pre ready.protectedCode

open NoCompiler.Rel NoCompiler.Rel.Symbolic.MicroOp NoCompiler.Rel.Gen in
/-- Two firmware images and the shared check of their independently loaded bodies. -/
structure ReplacementCertificate (prof : Profile) (left right : ByteArray) where
  original : LaunchCertificate prof left
  candidate : LaunchCertificate prof right
  sameBoard : original.board = candidate.board
  slotLo : Nat
  slotHi : Nat
  sameFlash : sameOutside original.image candidate.image slotLo slotHi = true
  cert : Cert
  shared : List Nat
  checked : checkRelated (NoCompiler.ISA.Armv7EM.Rel.isa prof) (decArithWith (refutesT cert.table cert.search))
    NoCompiler.ISA.Armv7EM.Rel.keepRegs original.code original.body (original.callee.zeroExtend 64)
    candidate.code candidate.body (candidate.callee.zeroExtend 64) cert shared = true

/-- The certified slot is the only location where the flashed bytes can differ. -/
theorem ReplacementCertificate.flashUnchanged {prof : Profile} {left right : ByteArray}
    (p : ReplacementCertificate prof left right) (a : Nat)
    (outside : ¬ (p.slotLo ≤ a ∧ a < p.slotHi)) :
    flashByte p.original.image a = flashByte p.candidate.image a :=
  sameOutside_sound p.sameFlash a outside

open NoCompiler.Rel NoCompiler.Rel.Symbolic.MicroOp NoCompiler.Rel.Gen in
/-- From the two cold-reset states, match every finished candidate body run with an
original run. The checked relation measures each body's memory effects relative
to its own loaded entry memory. -/
theorem ReplacementCertificate.sound {prof : Profile} {left right : ByteArray}
    (p : ReplacementCertificate prof left right) {T : TokEnv32} {argsL argsR : Logic.Val × TokFp32}
    {seedL seedR s t : NoCompiler.ISA.Armv7EM.State}
    (leftReady : p.original.Ready T argsL seedL s)
    (rightReady : p.candidate.Ready T argsR seedR t)
    (entries : RelatedEntry (M := NoCompiler.ISA.Armv7EM.Rel.mach prof) p.cert p.shared
      (p.candidate.callee.zeroExtend 64) s t)
    (retR : ¬ (NoCompiler.ISA.Armv7EM.Rel.mach prof).inDom p.candidate.body ((NoCompiler.ISA.Armv7EM.Rel.mach prof).retPc
      ((NoCompiler.ISA.Armv7EM.Rel.mach prof).reg s (NoCompiler.ISA.Armv7EM.Rel.isa prof).ra)))
    (pre : ∀ fact ∈ p.cert.pre, fact.B (relatedEnv (M := NoCompiler.ISA.Armv7EM.Rel.mach prof) p.cert s t) = true) :
    NoCompiler.ISA.Armv7EM.HwRun prof p.original.bootDom (p.original.powerOn seedL) s ∧
    NoCompiler.ISA.Armv7EM.HwRun prof p.candidate.bootDom (p.candidate.powerOn seedR) t ∧
    (∃ r, NoCompiler.ISA.Armv7EM.HwRun prof p.candidate.body t r ∧ ¬ NoCompiler.ISA.Armv7EM.InD p.candidate.body r) ∧
    (∀ r, NoCompiler.ISA.Armv7EM.HwRun prof p.candidate.body t r → ¬ NoCompiler.ISA.Armv7EM.InD p.candidate.body r →
      ∃ l, NoCompiler.ISA.Armv7EM.HwRun prof p.original.body s l ∧ ¬ NoCompiler.ISA.Armv7EM.InD p.original.body l ∧
        NoCompiler.Rel.Gen.FinalFrom (M := NoCompiler.ISA.Armv7EM.Rel.mach prof) NoCompiler.ISA.Armv7EM.Rel.keepRegs
          (NoCompiler.ISA.Armv7EM.Rel.isa prof) p.cert.outs p.cert.zone s l r ((NoCompiler.ISA.Armv7EM.Rel.mach prof).mem t)) := by
  obtain ⟨bootL, loadL, execL⟩ := leftReady.start
  obtain ⟨bootR, loadR, execR⟩ := rightReady.start
  obtain ⟨r, complete, outside, _⟩ := execR.finishesHardware loadR rightReady.protectedCode
  refine ⟨bootL, bootR, ⟨r, complete, outside⟩, fun _ run exit => ?_⟩
  have pc : (NoCompiler.ISA.Armv7EM.Rel.mach prof).pc s = p.original.callee.zeroExtend 64 :=
    congrArg (·.zeroExtend 64) leftReady.entry.pc
  have hretL : ¬ (NoCompiler.ISA.Armv7EM.Rel.mach prof).inDom p.original.body ((NoCompiler.ISA.Armv7EM.Rel.mach prof).retPc
      ((NoCompiler.ISA.Armv7EM.Rel.mach prof).reg s (NoCompiler.ISA.Armv7EM.Rel.isa prof).ra)) := by
    intro ⟨_, h⟩
    dsimp only [NoCompiler.ISA.Armv7EM.Rel.mach, NoCompiler.ISA.Armv7EM.Rel.isa] at h
    rw [NoCompiler.ISA.Armv7EM.Rel.regN_reg4 s NoCompiler.ISA.Armv7EM.Reg4.lr (by decide), NoCompiler.ISA.Armv7EM.Rel.returnPc_eq] at h
    exact leftReady.entry.retOutside h
  have link : (NoCompiler.ISA.Armv7EM.Rel.mach prof).retOk ((NoCompiler.ISA.Armv7EM.Rel.mach prof).reg s
      (NoCompiler.ISA.Armv7EM.Rel.isa prof).ra) := by
    dsimp only [NoCompiler.ISA.Armv7EM.Rel.mach, NoCompiler.ISA.Armv7EM.Rel.isa, NoCompiler.ISA.Armv7EM.Rel.retOk32]
    rw [NoCompiler.ISA.Armv7EM.Rel.regN_reg4 s NoCompiler.ISA.Armv7EM.Reg4.lr (by decide)]
    refine ⟨?_, ?_⟩
    · have fits : (s.reg NoCompiler.ISA.Armv7EM.Reg4.lr).toNat < 2 ^ 64 :=
        Nat.lt_trans (s.reg NoCompiler.ISA.Armv7EM.Reg4.lr).isLt (by decide)
      simpa only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt fits]
        using leftReady.entry.lrNotExc
    · simpa only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show (0 : Nat) < 64 by decide,
        decide_true, Bool.true_and] using leftReady.entry.lrThumb
  exact NoCompiler.Deployment.BareMetal.Armv7EM.checked_related_hardware p.checked pc leftReady.entry.live leftReady.entry.itClear
    entries hretL retR link pre
    execL execR loadL loadR leftReady.protectedCode rightReady.protectedCode run exit

end NoCompiler.Deployment.BareMetal.Armv7EM.Flash
