#! target thumb
#! expect get_dev: accept
# A pointer stored in a field of a borrowed struct (`fa->fa_dev`): the field names a parameter
# `q` (`{20: i32(q)}`) that is the base of a borrow of its own. The loaded word is `q`.
#: fn get_dev [p, q]
#:   in r0: int(p)
#:   borrow p ↦ bytes[24] ro {20: i32(q)}, q ↦ bytes[16] ro
#:   where 4 | p, 4 | q
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl get_dev
.thumb_func
.type get_dev,%function
get_dev:
    ldr r1, [r0, #20]
    ldr r0, [r1, #4]
    bx lr
.size get_dev, .-get_dev
