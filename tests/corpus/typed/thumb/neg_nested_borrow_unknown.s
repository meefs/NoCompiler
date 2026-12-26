#! target thumb
#! expect caller: reject call-inst
# As nested_borrow_call.s, but the caller holds the struct without knowing the stored pointer:
# there is no word of the caller to bind the callee's parameter to.
#: extern fn get_dev [a, b] in r0: int(a) borrow a ↦ bytes[24] ro {20: i32(b)}, b ↦ bytes[16] ro where 4 | a, 4 | b, b < 2147483648 out r0: int stack 0
#: fn caller [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[24] ro
#:   where 4 | p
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
