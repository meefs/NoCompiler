#! target thumb
#! expect pick: accept
# A global label in a function body that is not a function symbol (no `.type X,%function`) is a
# plain label of the enclosing function, as MCUboot's `FIH_CALL` emits
# (`FIH_LABEL_FIH_CALL_START_0:`): the branch across it stays inside `pick`.
#: fn pick [a]
#:   in r0: int(a)
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl pick
.p2align 1
.type pick,%function
.thumb_func
pick:
    cmp r0, #0
    beq .Lpick_zero
    .globl FIH_LABEL_FIH_CALL_START_0
FIH_LABEL_FIH_CALL_START_0:
    movs r0, #1
    .globl FIH_LABEL_FIH_CALL_END_1
FIH_LABEL_FIH_CALL_END_1:
    bx lr
.Lpick_zero:
    movs r0, #0
    bx lr
.Lpick_end:
    .size pick, .Lpick_end-pick
