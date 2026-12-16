.text
    ldp q0, q1, [x1]
    ldp d4, d5, [x0, #16]
    ldp d6, d7, [x0]
    ext v2.16b, v0.16b, v0.16b, #8
    ext v3.16b, v1.16b, v1.16b, #8

    // Form aw*b ± ax*permuted(b).
    fmul v16.2d, v0.2d, v5.d[0]
    fmul v17.2d, v1.2d, v5.d[0]
    mov v18.16b, v16.16b
    mov v19.16b, v17.16b
    fmla v16.2d, v3.2d, v6.d[0]
    fmls v18.2d, v3.2d, v6.d[0]
    fmla v17.2d, v2.2d, v6.d[0]
    fmls v19.2d, v2.2d, v6.d[0]
    mov v18.d[0], v16.d[0]
    mov v17.d[1], v19.d[1]

    // Accumulate the az terms before the ay terms. The az contributions have
    // opposite signs in the two lanes.
    fneg d20, d0
    mov v2.d[1], v20.d[0]
    fneg d20, d1
    mov v3.d[1], v20.d[0]
    fmls v18.2d, v2.2d, v4.d[0]
    fmla v17.2d, v3.2d, v4.d[0]
    fmla v18.2d, v1.2d, v7.d[0]
    fmls v17.2d, v0.2d, v7.d[0]
    stp q18, q17, [x2]
    ret
