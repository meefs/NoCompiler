#! target thumb
#! expect load_if_above: reject mem-bounds
# The predicated load is checked under its own condition: with `hs` the index may be 4 or more.
#: fn load_if_above [i, p]
#:   in r0: int(i), r1: int(p)
#:   borrow p ↦ bytes[4] ro
#:   where p + 4 < 4294967296, 0 ≤ i, i < 4294967296
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl load_if_above
.thumb_func
.type load_if_above,%function
load_if_above:
    cmp r0, #4
    ite hs
    ldrbhs r0, [r1, r0]
    movlo r0, #0
    bx lr
.size load_if_above, .-load_if_above
