#! target thumb
#! expect free_ctx: accept
# An `i32` field on a writable borrow (Thumb): `free_ctx` passes the struct, whose word 0 is the
# pointer `q`, to `inner_free` (which frees through `q`: the field binds the callee's `b`), then
# clears all 8 bytes, pointer word included. A store or a writable loan over the word drops the
# field fact; the borrow itself stays writable.
#: fn inner_free [a, b]
#:   in r0: int(a)
#:   borrow a |-> bytes[4] ro {0: i32(b)}, b |-> bytes[4] rw
#:   where 4 | a, 4 | b, b < 2147483648, (a + 4 <= b || b + 4 <= a)
#:   stack 0
#: fn clear8 [d]
#:   in r0: int(d)
#:   borrow d |-> bytes[8] rw
#:   where 4 | d
#:   stack 0
#: fn free_ctx [p, q]
#:   in r0: int(p)
#:   borrow p |-> bytes[8] rw {0: i32(q)}, q |-> bytes[4] rw
#:   where 4 | p, 4 | q, q < 2147483648, (p + 8 <= q || q + 4 <= p)
#:   stack 8
.syntax unified
.thumb
.text
.globl inner_free
.thumb_func
.type inner_free,%function
inner_free:
    ldr r1, [r0]
    movs r2, #0
    str r2, [r1]
    bx lr
.globl clear8
.thumb_func
.type clear8,%function
clear8:
    movs r1, #0
    str r1, [r0]
    str r1, [r0, #4]
    bx lr
.globl free_ctx
.thumb_func
.type free_ctx,%function
free_ctx:
    push {r4, lr}
    mov r4, r0
    bl inner_free
    mov r0, r4
    bl clear8
    pop {r4, pc}
