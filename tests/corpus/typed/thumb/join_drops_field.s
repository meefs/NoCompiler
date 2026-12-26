#! target thumb
#! expect f: accept
# A field fact (the stacked argument's word, `i32(e)`) survives a join only when every incoming
# edge has it: here one edge comes from before the call to `g` and one from after it. `g` writes a
# static that is not known to be apart from the stacked argument's word, so the call does not keep
# that field (Lean `fldKept`). The join drops the field (each edge is checked against
# the join point in Lean), and nothing after it needs the field.
#: fn g []
#:   borrow 0x20000000 |-> bytes[4] rw
#:   stack 0
#: fn f [a, b, c, d, e, sp_args]
#:   in r0: int(a), r1: int(b), r2: int(c), r3: int(d), sp: int(sp_args)
#:   borrow sp_args |-> bytes[4] ro {0: i32(e)}, 0x20000000 |-> bytes[4] rw
#:   where 8 | sp_args, 0 <= e < 4294967296
#:   out r0: int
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
    movs r0, #0
    pop {r7, pc}
