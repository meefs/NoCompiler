#! target thumb
#! expect store_unaligned: reject mem-write
# An `stm` base must be 4-aligned.
#: fn store_unaligned [d]
#:   in r0: int(d)
#:   borrow d ↦ bytes[12] rw
#:   where d + 12 < 4294967296
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl store_unaligned
.thumb_func
.type store_unaligned,%function
store_unaligned:
    movs r1, #0
    movs r2, #0
    stm.w r0, {r1, r2}
    bx lr
.size store_unaligned, .-store_unaligned
