#! target thumb
#! expect index_addw: accept
#! expect opaque_ops: accept
# `addw rd, rn, #imm12` is an affine add (the load at p + 2100 is in the borrow); `rsb` with a
# shifted register and `uxtab` give opaque values.
#: fn index_addw [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[4096] ro
#:   where p + 4096 < 4294967296
#:   out r0: int
#:   stack 0
#: fn opaque_ops [x, y] in r0: int(x), r1: int(y) out r0: int stack 0
.syntax unified
.thumb
.text
.globl index_addw
.thumb_func
.type index_addw,%function
index_addw:
    addw r0, r0, #2100
    ldrb r0, [r0]
    bx lr
.size index_addw, .-index_addw
.globl opaque_ops
.thumb_func
.type opaque_ops,%function
opaque_ops:
    rsb r2, r0, r1, lsl #3
    uxtab r0, r2, r1
    bx lr
.size opaque_ops, .-opaque_ops
