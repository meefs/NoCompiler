.macro load_matrix
    ldp q0, q1, [x0]
    ldp q2, q3, [x0, #32]
    ldp q4, q5, [x0, #64]
    ldp q6, q7, [x0, #96]
.endm

.macro column_f64 offset, lo, hi
    ldp q16, q17, [x1, #\offset]
    fmul v\lo\().2d, v0.2d, v16.d[0]
    fmul v\hi\().2d, v1.2d, v16.d[0]
    fmla v\lo\().2d, v2.2d, v16.d[1]
    fmla v\hi\().2d, v3.2d, v16.d[1]
    fmla v\lo\().2d, v4.2d, v17.d[0]
    fmla v\hi\().2d, v5.2d, v17.d[0]
    fmla v\lo\().2d, v6.2d, v17.d[1]
    fmla v\hi\().2d, v7.2d, v17.d[1]
.endm
