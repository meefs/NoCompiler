#include "matrix-f64.inc"
.text
.Lentry:
    // Retain the original stack writes for equivalence over all other memory.
    stp d9, d8, [sp, #-16]!
    load_matrix
    column_f64 0, 18, 19
    column_f64 32, 20, 21
    column_f64 64, 22, 23
    column_f64 96, 24, 25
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
