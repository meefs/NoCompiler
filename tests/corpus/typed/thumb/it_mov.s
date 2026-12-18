#! target thumb
#! expect abs_word: accept
#! expect abs_compare: accept
#! expect max_u: accept
#! expect select_ite: accept
#! expect keeps_other: accept
#: fn max_u [x, y]
#:   in r0: int(x), r1: int(y)
#:   out r0: int
#:   stack 0
#: fn select_ite [x, y]
#:   in r0: int(x), r1: int(y)
#:   out r0: int(y)
#:   stack 0
#: fn keeps_other [x, y, z]
#:   in r0: int(x), r1: int(y), r2: int(z)
#:   out r1: int(y)
#:   stack 0
#: fn abs_word [x]
#:   in r0: int(x)
#:   out r0: int
#:   stack 0
#: fn abs_compare [x,y]
#:   in r0: int(x), r1: int(y)
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl max_u
.thumb_func
.type max_u,%function
max_u:
    cmp r0, r1
    it lo
    movlo r0, r1
    bx lr
.globl select_ite
.thumb_func
.type select_ite,%function
select_ite:
    cmp r0, r1
    ite hi
    movhi r2, #1
    movls r2, #0
    mov r0, r1
    bx lr
.globl keeps_other
.thumb_func
.type keeps_other,%function
keeps_other:
    cmp r0, #0
    it ne
    movne r0, r2
    bx lr
.globl abs_word
.thumb_func
.type abs_word,%function
abs_word:
    cmp r0, #0
    it lt
    rsblt r0, r0, #0
    bx lr
.globl abs_compare
.thumb_func
.type abs_compare,%function
abs_compare:
    cmn r0, r1
    it lt
    rsblt r0, r0, #0
    cmp r0, r1
    it gt
    movgt r0, r1
    bx lr
