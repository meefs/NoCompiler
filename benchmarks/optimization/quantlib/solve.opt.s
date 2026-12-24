    add x10, x19, x9, lsl #3
    add x11, x8, x9, lsl #3
    nop
    subs x9, x9, #1
    ldp d2, d1, [x10]
    ldr d0, [x11, #8]
    fmsub d0, d0, d1, d2
    str d0, [x10]
