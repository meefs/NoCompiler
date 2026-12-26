import NoCompiler.ISA.AArch64.Rel.Main

/-! The symbolic step on every instruction of `arm_depthwise_conv_3x3_s8` (TFLM's CMSIS-NN build,
original) from cut 0x1851c, the requantization segment the check's left exploration fails on.
Vector `neg`, `cmle #0`, `mvn` (`not`) and `cmhi` had no symbolic step, which was that failure; they
have one now (`vTwoMiscCmp`, `vCmpReg`; SoundVecCmp.lean). -/
namespace Tests.Rel.A64Dw3x3Steps
open NoCompiler NoCompiler.Rel NoCompiler.ISA.AArch64.Rel

def seg : Code := ⟨0x1851c#64, #[0xd37ef52a#32, 0xf94087eb#32, 0x91001129#32, 0x910010c6#32, 0xeb18013f#32, 0x910011ce#32, 0x3cea6970#32, 0x91001231#32, 0x4ea46611#32, 0x6ea0ba13#32, 0x6ea09a10#32, 0x4e331e10#32, 0x6eb144e7#32, 0x3cea6851#32, 0x9100138a#32, 0x0eb1c0f2#32, 0x4eb1c0e7#32, 0x0f218e51#32, 0x4f218cf1#32, 0x6eb044a7#32, 0x6ea0ba10#32, 0x6e2058f2#32, 0x6f210633#32, 0x4e671e27#32, 0x4eb04630#32, 0x6f3f1653#32, 0x4ea08610#32, 0x6eb334e7#32, 0x6ea78607#32, 0x4ea164e7#32, 0x4ea26ce7#32, 0x0e6128e7#32, 0x0e0018e7#32, 0xbc3c6a07#32, 0xaa0a03fc#32, 0x540009ac#32, 0xb40000ac#32, 0x3cc10587#32, 0x6b12001f#32, 0x54fffb2a#32, 0x14000004#32, 0x6f00e407#32, 0x6b12001f#32, 0x54fffaaa#32, 0xf9406fea#32, 0xaa1f03e3#32, 0x2a0003fb#32, 0x8b090144#32, 0x14000006#32, 0x1100077b#32, 0x8b170084#32, 0x8b160063#32, 0x6b12037f#32, 0x54fff96a#32, 0xb7f8027a#32, 0xb8636a2a#32, 0xb940008b#32, 0x53185d4d#32, 0x53185d6f#32, 0x4e040d52#32, 0x4e040d73#32, 0x4e141db0#32, 0x4e141df1#32, 0x6ea64652#32, 0x6ea64673#32, 0x4e1c1d50#32, 0x4e1c1d71#32, 0x6e184612#32, 0x6e184633#32, 0x4ea31c70#32, 0x4f281650#32, 0x4f280671#32, 0x4eb19607#32]⟩

def notStuck (i : Nat) : Bool :=
  let pc : Word := 0x1851c#64 + BitVec.ofNat 64 (4 * i)
  match sym seg Tm.ld pc (entrySide pc) with
  | .stuck => false
  | _ => true

#guard notStuck 0  -- lsl	x10, x9, #2
#guard notStuck 1  -- ldr	x11, [sp, #264]
#guard notStuck 2  -- add	x9, x9, #4
#guard notStuck 3  -- add	x6, x6, #4
#guard notStuck 4  -- cmp	x9, x24
#guard notStuck 5  -- add	x14, x14, #4
#guard notStuck 6  -- ldr	q16, [x11, x10]
#guard notStuck 7  -- add	x17, x17, #4
#guard notStuck 8  -- smax	v17.4s, v16.4s, v4.4s
#guard notStuck 9  -- neg	v19.4s, v16.4s
#guard notStuck 10  -- cmle	v16.4s, v16.4s, #0
#guard notStuck 11  -- and	v16.16b, v16.16b, v19.16b
#guard notStuck 12  -- ushl	v7.4s, v7.4s, v17.4s
#guard notStuck 13  -- ldr	q17, [x2, x10]
#guard notStuck 14  -- add	x10, x28, #4
#guard notStuck 15  -- smull	v18.2d, v7.2s, v17.2s
#guard notStuck 16  -- smull2	v7.2d, v7.4s, v17.4s
#guard notStuck 17  -- rshrn	v17.2s, v18.2d, #31
#guard notStuck 18  -- rshrn2	v17.4s, v7.2d, #31
#guard notStuck 19  -- ushl	v7.4s, v5.4s, v16.4s
#guard notStuck 20  -- neg	v16.4s, v16.4s
#guard notStuck 21  -- mvn	v18.16b, v7.16b
#guard notStuck 22  -- ushr	v19.4s, v17.4s, #31
#guard notStuck 23  -- bic	v7.16b, v17.16b, v7.16b
#guard notStuck 24  -- sshl	v16.4s, v17.4s, v16.4s
#guard notStuck 25  -- usra	v19.4s, v18.4s, #1
#guard notStuck 26  -- add	v16.4s, v16.4s, v0.4s
#guard notStuck 27  -- cmhi	v7.4s, v7.4s, v19.4s
#guard notStuck 28  -- sub	v7.4s, v16.4s, v7.4s
#guard notStuck 29  -- smax	v7.4s, v7.4s, v1.4s
#guard notStuck 30  -- smin	v7.4s, v7.4s, v2.4s
#guard notStuck 31  -- xtn	v7.4h, v7.4s
#guard notStuck 32  -- uzp1	v7.8b, v7.8b, v0.8b
#guard notStuck 33  -- str	s7, [x16, x28]
#guard notStuck 34  -- mov	x28, x10
-- 35: b.gt	0x186dc <arm_depthwise_conv_3x3_s8+0x450> (a branch: the flags are not in the test's start state)
#guard notStuck 36  -- cbz	x12, 0x185c0 <arm_depthwise_conv_3x3_s8+0x334>
#guard notStuck 37  -- ldr	q7, [x12], #16
#guard notStuck 38  -- cmp	w0, w18
-- 39: b.ge	0x1851c <arm_depthwise_conv_3x3_s8+0x290> (a branch: the flags are not in the test's start state)
#guard notStuck 40  -- b	0x185cc <arm_depthwise_conv_3x3_s8+0x340>
#guard notStuck 41  -- movi	v7.2d, #0000000000000000
#guard notStuck 42  -- cmp	w0, w18
-- 43: b.ge	0x1851c <arm_depthwise_conv_3x3_s8+0x290> (a branch: the flags are not in the test's start state)
#guard notStuck 44  -- ldr	x10, [sp, #216]
#guard notStuck 45  -- mov	x3, xzr
#guard notStuck 46  -- mov	w27, w0
#guard notStuck 47  -- add	x4, x10, x9
#guard notStuck 48  -- b	0x185f4 <arm_depthwise_conv_3x3_s8+0x368>
#guard notStuck 49  -- add	w27, w27, #1
#guard notStuck 50  -- add	x4, x4, x23
#guard notStuck 51  -- add	x3, x3, x22
#guard notStuck 52  -- cmp	w27, w18
-- 53: b.ge	0x1851c <arm_depthwise_conv_3x3_s8+0x290> (a branch: the flags are not in the test's start state)
#guard notStuck 54  -- tbnz	x26, #63, 0x18640 <arm_depthwise_conv_3x3_s8+0x3b4>
#guard notStuck 55  -- ldr	w10, [x17, x3]
#guard notStuck 56  -- ldr	w11, [x4]
#guard notStuck 57  -- lsl	w13, w10, #8
#guard notStuck 58  -- lsl	w15, w11, #8
#guard notStuck 59  -- dup	v18.4s, w10
#guard notStuck 60  -- dup	v19.4s, w11
#guard notStuck 61  -- mov	v16.s[2], w13
#guard notStuck 62  -- mov	v17.s[2], w15
#guard notStuck 63  -- ushl	v18.4s, v18.4s, v6.4s
#guard notStuck 64  -- ushl	v19.4s, v19.4s, v6.4s
#guard notStuck 65  -- mov	v16.s[3], w10
#guard notStuck 66  -- mov	v17.s[3], w11
#guard notStuck 67  -- mov	v18.d[1], v16.d[1]
#guard notStuck 68  -- mov	v19.d[1], v17.d[1]
#guard notStuck 69  -- mov	v16.16b, v3.16b
#guard notStuck 70  -- ssra	v16.4s, v18.4s, #24
#guard notStuck 71  -- sshr	v17.4s, v19.4s, #24
#guard notStuck 72  -- mla	v7.4s, v16.4s, v17.4s

end Tests.Rel.A64Dw3x3Steps
