#include "matrix-f32.inc"
.text
.Lentry:
    stp d9, d8, [sp, #-16]!
    load_matrix_f32
    column_f32 0, 18, 19
    column_f32 32, 20, 21
    column_f32 64, 22, 23
    column_f32 96, 24, 25
    stp q18, q19, [x2]
    stp q20, q21, [x2, #32]
    stp q22, q23, [x2, #64]
    stp q24, q25, [x2, #96]
    // Keep the restore and return at the original FDE's epilogue offsets.
    b .Lrestore
    .fill (0x124 - (. - .Lentry)) / 4, 4, 0xd503201f
.Lrestore:
    ldp d9, d8, [sp], #16
    ret
