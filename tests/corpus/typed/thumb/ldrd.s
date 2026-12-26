#! target thumb
#! expect ldrd_pair: accept
# LDRD reads two words: the first 4-aligned, the second at +4.
#: fn ldrd_pair [p, a]
#:   in r0: int(p)
#:   borrow p ↦ bytes[8] ro {0: int(a)}
#:   where 4 ∣ p
#:   out r0: int(a)
#:   stack 0
.syntax unified
.thumb
.text
.globl ldrd_pair
.thumb_func
.type ldrd_pair,%function
ldrd_pair:
    ldrd r2, r3, [r0]
    mov r0, r2
    bx lr
.size ldrd_pair, .-ldrd_pair
