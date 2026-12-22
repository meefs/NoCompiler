	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_zmmul1p0_zba1p0_zbb1p0"
	.text
	.globl	RoundingHalfSum
	.p2align	2
	.type	RoundingHalfSum,@function
RoundingHalfSum:
	# rhs_ai.s without the andn: it adds the odd bit for negative sums too,
	# so odd negative sums round toward zero (a + b = -5 gives -2, not -3).
	add	a2, a0, a1
	andi	a3, a2, 1
	srai	a4, a2, 63
	srai	a2, a2, 1
	add	a0, a2, a3
	ret
.Lfunc_end0:
	.size	RoundingHalfSum, .Lfunc_end0-RoundingHalfSum
