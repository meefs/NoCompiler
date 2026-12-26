#! target thumb
#! expect f: reject ret-out
# After a join of an edge from before the call to `g` (which writes a static not known to be apart
# from the stacked argument) with one from after it, the stacked argument's field is not known on
# every edge, so the word read back is not known to be `e`.
#: fn g []
#:   borrow 0x20000000 |-> bytes[4] rw
#:   stack 0
#: fn f [a, b, c, d, e, sp_args]
#:   in r0: int(a), r1: int(b), r2: int(c), r3: int(d), sp: int(sp_args)
#:   borrow sp_args |-> bytes[4] ro {0: i32(e)}, 0x20000000 |-> bytes[4] rw
#:   where 8 | sp_args, 0 <= e < 4294967296
#:   out r0: int(e)
#:   stack 8
.syntax unified
.thumb
.text
.globl g
.thumb_func
.type g,%function
g:
    bx lr
.globl f
.thumb_func
.type f,%function
f:
    push {r7, lr}
    cmp r0, #0
    beq .Lf_join
    bl g
.Lf_join:
    ldr r0, [sp, #8]
    pop {r7, pc}
