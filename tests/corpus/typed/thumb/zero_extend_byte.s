#! target thumb
#! expect inc_byte: accept
#! expect low_index: accept
# `uxtb`/`uxth` take the low 8/16 bits, as `and rd, rn, #255`/`#65535`: a fresh value below 2^k
# that is congruent to rn mod 2^k (Lean `unsignedShape`, `.zext k`). `low_index` indexes a
# 256-byte table by the low byte of an arbitrary word.
#: fn inc_byte [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[1] rw
#:   where p + 1 < 4294967296
#:   stack 0
#: fn low_index [t, i]
#:   in r0: int(t), r1: int(i)
#:   borrow t ↦ bytes[256] ro
#:   where t + 256 < 4294967296, 0 <= i, i < 4294967296
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl inc_byte
.thumb_func
.type inc_byte,%function
inc_byte:
    ldrb r1, [r0]
    adds r1, #1
    uxtb r1, r1
    strb r1, [r0]
    bx lr
.globl low_index
.thumb_func
.type low_index,%function
low_index:
    uxtb r1, r1
    ldrb r0, [r0, r1]
    bx lr
