#! target thumb
#! expect set_dev: reject mem-write
# As nested_borrow_split.s, but the function replaces the stored pointer: the word is a read-only
# piece.
#: fn set_dev [p, q]
#:   in r0: int(p)
#:   borrow p ↦ bytes[20] rw, p + 20 ↦ bytes[4] ro {0: i32(q)}, q ↦ bytes[16] rw
#:   where 4 | p, 4 | q, (p + 24 <= q || q + 16 <= p)
#:   stack 0
.syntax unified
.thumb
.text
.globl set_dev
.thumb_func
.type set_dev,%function
set_dev:
    ldr r1, [r0, #20]
    str r1, [r0, #20]
    str r0, [r1, #8]
    bx lr
.size set_dev, .-set_dev
