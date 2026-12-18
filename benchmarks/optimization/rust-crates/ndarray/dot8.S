.text
    ldp q0, q1, [x0]
    ldp q2, q3, [x1]
    fmul v0.2d, v0.2d, v2.2d
    fmul v1.2d, v1.2d, v3.2d
    ldp q2, q3, [x0, #32]
    ldp q4, q5, [x1, #32]
    fmla v0.2d, v2.2d, v4.2d
    fmla v1.2d, v3.2d, v5.2d
    fadd v0.2d, v0.2d, v1.2d
    faddp d0, v0.2d
    ret
