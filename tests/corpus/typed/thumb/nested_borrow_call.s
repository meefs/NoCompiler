#! target thumb
#! expect caller: accept
# A call that lends a struct with a pointer field: the callee's parameter `b`, which only the
# field names, is the caller's word there (Lean `wordAt`: a field fact), and the field holds
# (`calleeFieldOk`: the same word, a signed 32-bit value by `q < 2^31`).
#: extern fn get_dev [a, b] in r0: int(a) borrow a ↦ bytes[24] ro {20: i32(b)}, b ↦ bytes[16] ro where 4 | a, 4 | b, b < 2147483648 out r0: int stack 0
#: fn caller [p, q]
#:   in r0: int(p)
#:   borrow p ↦ bytes[24] ro {20: i32(q)}, q ↦ bytes[16] ro
#:   where 4 | p, 4 | q, q < 2147483648
#:   out r0: int
#:   stack 8
.syntax unified
.thumb
.text
.globl caller
.thumb_func
.type caller,%function
caller:
    push {r4, lr}
    bl get_dev
    pop {r4, pc}
.size caller, .-caller
.globl get_dev
.thumb_func
.type get_dev,%function
get_dev:
    bx lr
.size get_dev, .-get_dev
