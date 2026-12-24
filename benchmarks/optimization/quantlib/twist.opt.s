    add x12, x0, x9
    and x11, x11, #0x80000000
    add x9, x9, #16
    cmp x9, #1808
    ldp x13, x10, [x12, #8]
    ldr x15, [x12, #3176]
    ldr x17, [x12, #3184]
    and x14, x13, #0x1
    and x18, x13, #0x80000000
    and x16, x10, #0x1
    ldr x14, [x8, x14, lsl #3]
    and x13, x13, #0x7ffffffe
    ldr x16, [x8, x16, lsl #3]
    orr x11, x13, x11
    and x13, x10, #0x7ffffffe
    orr x13, x13, x18
    eor x14, x14, x15
    eor x15, x16, x17
    eor x14, x14, x11, lsr #1
    eor x13, x15, x13, lsr #1
    mov x11, x10
    stp x14, x13, [x12]
