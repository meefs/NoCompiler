    lsl x10, x9, #3
    subs x9, x9, #1
    add x11, x8, x10
    add x10, x19, x10
    ldp d2, d1, [x10]
    ldr d0, [x11, #8]
    fmsub d0, d0, d1, d2
    str d0, [x10]
