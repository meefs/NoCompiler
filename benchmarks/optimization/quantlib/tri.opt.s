    lsl x12, x8, #3
    add x13, x10, x8, lsl #3
    sub x8, x8, #1
    cmp x8, #2
    ldr d1, [x11, x12]
    ldur d2, [x13, #-8]
    fmsub d0, d2, d0, d1
    str d0, [x11, x12]
