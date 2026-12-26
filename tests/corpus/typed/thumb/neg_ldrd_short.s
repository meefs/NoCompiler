#! target thumb
#! expect ldrd_short: reject mem-bounds
# The second word of LDRD lies past a 4-byte borrow.
#: fn ldrd_short [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[4] ro
#:   where 4 ∣ p
#:   stack 0
.syntax unified
.thumb
.text
.globl ldrd_short
.thumb_func
.type ldrd_short,%function
ldrd_short:
    ldrd r2, r3, [r0]
    mov r0, r2
    bx lr
.size ldrd_short, .-ldrd_short
