#! target thumb
#! expect round_down: accept
#! expect remainder: accept
#: fn round_down [n]
#:   in r0: int(n)
#:   where 0 ≤ n, n < 2147483648
#:   out r0: int(q)
#:   where 4 ∣ q, q ≤ n, n < q + 4
#:   stack 0
#: fn remainder [n]
#:   in r0: int(n)
#:   where 0 ≤ n, n < 4294967296
#:   out r0: int(q)
#:   where 0 ≤ q, q < 4, 4 ∣ n - q
#:   stack 0
.syntax unified
.thumb
.text
.globl round_down
.thumb_func
.type round_down,%function
round_down:
    movw r1, #65532
    movt r1, #32767
    and.w r0, r0, r1
    bx lr
.globl remainder
.thumb_func
.type remainder,%function
remainder:
    movs r1, #3
    and.w r0, r0, r1
    bx lr
