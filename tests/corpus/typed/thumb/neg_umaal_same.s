#! target thumb
#! expect same_halves: reject profile
# `umaal` with the same register for both halves is unpredictable: refused.
#: fn same_halves [x, y] in r0: int(x), r1: int(y) out r0: int stack 0
.syntax unified
.thumb
.text
.globl same_halves
.thumb_func
.type same_halves,%function
same_halves:
    umaal r2, r2, r0, r1
    mov r0, r2
    bx lr
.size same_halves, .-same_halves
