#include "matrix-f64.inc"
.text
    load_matrix
    column_f64 0, 18, 19
    stp q18, q19, [x2]
    ret
