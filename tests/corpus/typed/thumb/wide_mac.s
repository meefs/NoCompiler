#! target thumb
#! expect wide_mac: accept
#: fn wide_mac [a,b,p]
#:   in r0: int(a), r1: int(b), r2: int(p)
#:   borrow p ↦ bytes[8] rw
#:   where 4 ∣ p
#:   stack 8
.syntax unified
.thumb
.text
.globl wide_mac
.thumb_func
.type wide_mac,%function
wide_mac:
    push {r4,lr}
    mov.w r12, #0
    mov.w lr, #0
    smlald r12, lr, r0, r1
    smlalbb r12, lr, r0, r1
    strd r12, lr, [r2]
    pop {r4,pc}
.size wide_mac, .-wide_mac
