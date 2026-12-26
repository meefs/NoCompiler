#! target thumb
#! expect atomic_inc: accept
#! expect swap_byte: accept
#! expect try_half: accept
# Exclusives: `ldrex` is a load; `strex` either stores and writes 0 to its status register, or
# stores nothing and writes 1 (the local exclusive monitor is not in the typed state, so both
# edges are checked); `clrex` has no typed effect. A retry loop has no termination measure (a
# `strex` may fail forever), so `atomic_inc` is partial.
#: partial fn atomic_inc [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[4] rw
#:   where p + 4 < 4294967296, 4 | p
#:   out r0: int
#:   stack 0
#: fn swap_byte [p, v]
#:   in r0: int(p), r1: int(v)
#:   borrow p ↦ bytes[1] rw
#:   where p + 1 < 4294967296
#:   out r0: int
#:   stack 0
#: fn try_half [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[4] rw
#:   where p + 4 < 4294967296, 2 | p
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl atomic_inc
.thumb_func
.type atomic_inc,%function
atomic_inc:
.Linc_retry:
    #: inv [] r0: int(p)
    ldrex r1, [r0]
    adds r1, r1, #1
    strex r2, r1, [r0]
    cmp r2, #0
    bne .Linc_retry
    bx lr
.size atomic_inc, .-atomic_inc
.globl swap_byte
.thumb_func
.type swap_byte,%function
swap_byte:
    ldrexb r2, [r0]
    strexb r3, r1, [r0]
    clrex
    movs r0, r3
    bx lr
.size swap_byte, .-swap_byte
.globl try_half
.thumb_func
.type try_half,%function
try_half:
    adds r0, r0, #2
    ldrexh r1, [r0]
    strexh r2, r1, [r0]
    mov r0, r2
    bx lr
.size try_half, .-try_half
