#! target thumb
#! expect sel_movt: accept
#! expect scale_if_zero: accept
#! expect err_if_set: accept
#! expect load_if_below: accept
# Any instruction that does not branch may be predicated in an IT block: its step is checked
# under the condition, and the skipped edge under the negation (`movteq`, `lsleq`, `mvnne`, and a
# load whose bound is the condition).
#: fn sel_movt [x] in r0: int(x) out r0: int stack 0
#: fn scale_if_zero [x, f] in r0: int(x), r1: int(f) out r0: int stack 0
#: fn err_if_set [x] in r0: int(x) out r0: int stack 0
#: fn load_if_below [i, p]
#:   in r0: int(i), r1: int(p)
#:   borrow p ↦ bytes[4] ro
#:   where p + 4 < 4294967296, 0 ≤ i, i < 4294967296
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl sel_movt
.thumb_func
.type sel_movt,%function
sel_movt:
    movw r1, #4660
    cmp r0, #0
    it eq
    movteq r1, #22136
    mov r0, r1
    bx lr
.size sel_movt, .-sel_movt
.globl scale_if_zero
.thumb_func
.type scale_if_zero,%function
scale_if_zero:
    cmp r1, #0
    it eq
    lsleq r0, r0, #2
    bx lr
.size scale_if_zero, .-scale_if_zero
.globl err_if_set
.thumb_func
.type err_if_set,%function
err_if_set:
    cmp r0, #0
    it ne
    mvnne r0, #101
    bx lr
.size err_if_set, .-err_if_set
.globl load_if_below
.thumb_func
.type load_if_below,%function
load_if_below:
    cmp r0, #4
    ite lo
    ldrblo r0, [r1, r0]
    movhs r0, #0
    bx lr
.size load_if_below, .-load_if_below
