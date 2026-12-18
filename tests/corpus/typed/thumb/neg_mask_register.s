#! target thumb
#! expect round_down_unsigned: reject ret-out
#: fn round_down_unsigned [n]
#:   in r0: int(n)
#:   where 0 ≤ n, n < 4294967296
#:   out r0: int(q)
#:   where 4 ∣ q, q ≤ n, n < q + 4
#:   stack 0
.syntax unified
.thumb
.text
.globl round_down_unsigned
.thumb_func
.type round_down_unsigned,%function
round_down_unsigned:
    movw r1, #65532
    movt r1, #32767
    and.w r0, r0, r1
    bx lr
