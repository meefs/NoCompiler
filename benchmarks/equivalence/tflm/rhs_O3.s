	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_zmmul1p0_zba1p0_zbb1p0"
	.file	"rhs.c"
	.text
	.globl	RoundingHalfSum                 # -- Begin function RoundingHalfSum
	.p2align	2
	.type	RoundingHalfSum,@function
RoundingHalfSum:                        # @RoundingHalfSum
# %bb.0:
	add	a0, a1, a0
	srai	a1, a0, 63
	ori	a1, a1, 1
	add	a0, a1, a0
	srli	a1, a0, 63
	add	a0, a0, a1
	srai	a0, a0, 1
	ret
.Lfunc_end0:
	.size	RoundingHalfSum, .Lfunc_end0-RoundingHalfSum
                                        # -- End function
	.ident	"Ubuntu clang version 21.1.8 (6ubuntu1)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
