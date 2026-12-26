#! target thumb
#! expect odd: reject profile
#! expect good: accept
# A function with an instruction outside the parser's profile is rejected on its own; the
# others in the file are still checked. One without a signature (`unsigned_odd`) is not checked,
# so it is left out silently.
#: fn odd [] out r0: int stack 0
#: fn good [x] in r0: int(x) out r0: int(x) stack 0
.syntax unified
.thumb
.text
.globl odd
.thumb_func
.type odd,%function
odd:
    vadd.f32 s0, s0, s1
    bx lr
.size odd, .-odd
.globl good
.thumb_func
.type good,%function
good:
    bx lr
.size good, .-good
.globl unsigned_odd
.thumb_func
.type unsigned_odd,%function
unsigned_odd:
    vsub.f32 s0, s0, s1
    bx lr
.size unsigned_odd, .-unsigned_odd
