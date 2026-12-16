#include "matrix-f32.inc"
.text
    load_matrix_f32
    column_f32 0, 18, 19
    stp q18, q19, [x2]
    ret
