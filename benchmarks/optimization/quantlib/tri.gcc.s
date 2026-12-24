    ldr d30, [x1, x0, lsl #3]
    ldr d29, [x2, x0, lsl #3]
    fmsub d31, d30, d31, d29
    str d31, [x2, x0, lsl #3]
    subs x0, x0, #1
