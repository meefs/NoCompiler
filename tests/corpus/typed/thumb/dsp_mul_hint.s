#! target thumb
#! expect mac_top: accept
#! expect wide_acc: accept
# `smmul`/`smmla` and `umaal` give opaque values (two for `umaal`); `wfi`/`yield` change no
# modeled state.
#: fn mac_top [x, y, a] in r0: int(x), r1: int(y), r2: int(a) out r0: int stack 0
#: fn wide_acc [x, y, l, h] in r0: int(x), r1: int(y), r2: int(l), r3: int(h) out r0: int stack 0
.syntax unified
.thumb
.text
.globl mac_top
.thumb_func
.type mac_top,%function
mac_top:
    smmul r3, r0, r1
    smmlar r0, r3, r1, r2
    wfi
    yield
    bx lr
.size mac_top, .-mac_top
.globl wide_acc
.thumb_func
.type wide_acc,%function
wide_acc:
    umaal r2, r3, r0, r1
    mov r0, r3
    bx lr
.size wide_acc, .-wide_acc
