#! target thumb
#! expect ldrd_unaligned: reject mem-bounds
# LDRD needs a 4-aligned address; p is only known 2-aligned.
#: fn ldrd_unaligned [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[8] ro
#:   where 2 ∣ p
#:   stack 0
.syntax unified
.thumb
.text
.globl ldrd_unaligned
.thumb_func
.type ldrd_unaligned,%function
ldrd_unaligned:
    ldrd r2, r3, [r0]
    mov r0, r2
    bx lr
.size ldrd_unaligned, .-ldrd_unaligned
