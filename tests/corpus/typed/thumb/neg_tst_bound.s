#! target thumb
#! expect neg_tst_bound: reject mem-write
#: fn neg_tst_bound [dst, i, v]
#:   in r0: int(dst), r1: int(i), r2: int(v)
#:   borrow dst ↦ bytes[8] rw
#:   where 4 ∣ dst
#:   stack 0
.syntax unified
.thumb
.text
.globl neg_tst_bound
.thumb_func
.type neg_tst_bound,%function
neg_tst_bound:
    @ i & 0xf8 == 0 would bound i < 8 only for i < 256: tst gives no facts
    tst r1, #0xf8
    bne .Lout
    strb r2, [r0, r1]
.Lout:
    bx lr
.size neg_tst_bound, .-neg_tst_bound
