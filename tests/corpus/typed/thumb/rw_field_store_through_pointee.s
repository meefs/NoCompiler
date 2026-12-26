#! target thumb
#! expect f: accept
# A store through the pointer field q keeps the field fact of p's writable borrow when q's bytes are apart from p (an entry disjunction): the call still binds inner's b.
#: fn inner [a, b]
#:   in r0: int(a)
#:   borrow a |-> bytes[8] ro {4: i32(b)}
#:   where 4 | a, b < 2147483648
#:   stack 0
#: fn f [p, q]
#:   in r0: int(p)
#:   borrow p |-> bytes[8] rw {4: i32(q)}, q |-> bytes[8] rw
#:   where 4 | p, 4 | q, q < 2147483648, (p + 8 <= q || q + 8 <= p)
#:   stack 8
.syntax unified
.thumb
.text
.globl inner
.type inner,%function
.thumb_func
inner:
    bx lr
.globl f
.type f,%function
.thumb_func
f:
    push {r4, lr}
    ldr r1, [r0, #4]
    movs r2, #0
    str r2, [r1]
    bl inner
    pop {r4, pc}
