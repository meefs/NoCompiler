    ldr d17, [x2, x1, lsl #3]
    ldr d31, [x0, x1, lsl #3]
    fmsub d18, d17, d18, d31
    str d18, [x0, x1, lsl #3]
    subs x1, x1, #1
