	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_zmmul1p0_zba1p0_zbb1p0"
	.text
	.globl	RoundingHalfSum
	.p2align	2
	.type	RoundingHalfSum,@function
RoundingHalfSum:
	# (a + b >= 0 ? (a + b + 1) : (a + b)) >> 1, with inputs sign-extended.
	# The right shift and the "add 1 only when the sum is nonnegative and odd"
	# are independent after the add, so they issue together.
	add	a2, a0, a1
	andi	a3, a2, 1
	srai	a4, a2, 63
	andn	a3, a3, a4
	srai	a2, a2, 1
	add	a0, a2, a3
	ret
.Lfunc_end0:
	.size	RoundingHalfSum, .Lfunc_end0-RoundingHalfSum
