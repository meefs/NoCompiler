#! target thumb
#! expect tst_reg: accept
#: fn tst_reg [dst, a, b]
#:   in r0: int(dst), r1: int(a), r2: int(b)
#:   borrow dst ↦ bytes[4] rw
#:   where 4 ∣ dst
#:   stack 0
.syntax unified
.thumb
.text
.globl tst_reg
.thumb_func
.type tst_reg,%function
tst_reg:
    tst r1, r2
    ite ne
    movne r3, #17
    moveq r3, #16
    str r3, [r0]
    bx lr
.size tst_reg, .-tst_reg
