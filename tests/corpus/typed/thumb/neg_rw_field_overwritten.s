#! target thumb
#! expect free_ctx: reject call-inst
# A store over the pointer word of a writable borrow drops its `i32` field fact: the callee's
# `b` (bound by that field) can no longer be inferred.
#: fn inner_free [a, b]
#:   in r0: int(a)
#:   borrow a |-> bytes[4] ro {0: i32(b)}, b |-> bytes[4] rw
#:   where 4 | a, 4 | b, b < 2147483648, (a + 4 <= b || b + 4 <= a)
#:   stack 0
#: fn free_ctx [p, q, r]
#:   in r0: int(p), r1: int(r)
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
.globl free_ctx
.thumb_func
.type free_ctx,%function
free_ctx:
    push {r4, lr}
    str r1, [r0]
    bl inner_free
    pop {r4, pc}
