.macro narrow_pair dest, lo, hi
    fcvtn v\dest\().2s, v\lo\().2d
    fcvtn2 v\dest\().4s, v\hi\().2d
.endm

.macro load_matrix_f32
    ldp q16, q17, [x0]
    narrow_pair 0, 16, 17
    ldp q16, q17, [x0, #32]
    narrow_pair 1, 16, 17
    ldp q16, q17, [x0, #64]
    narrow_pair 2, 16, 17
    ldp q16, q17, [x0, #96]
    narrow_pair 3, 16, 17
.endm

.macro column_f32 offset, lo, hi
    ldp q16, q17, [x1, #\offset]
    narrow_pair 4, 16, 17
    fmul v5.4s, v0.4s, v4.s[0]
    fmla v5.4s, v1.4s, v4.s[1]
    fmla v5.4s, v2.4s, v4.s[2]
    fmla v5.4s, v3.4s, v4.s[3]
    fcvtl v\lo\().2d, v5.2s
    fcvtl2 v\hi\().2d, v5.4s
.endm
