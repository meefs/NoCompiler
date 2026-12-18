# x / d with FP refinement types in the contract: x ∈ [-1, 1], d ∈ [-1, 1] (a negative control: 0 is in range) (fp_recip_r.s: the
# reciprocal multiply x · (1 / d)); the division needs d bounded away from 0.
#: fn recip [ω]
#:   in     x0: int(ω)
#:   borrow ω ↦ bytes[4] rw
#:   stack  0
#~ witness recip {"maps":[[0,4]]}
#~ fp recip --outs none s0:f32[-1,1] s1:f32[-1,1] --fp-out s0 --approx 1
	.text
	.globl recip
	.p2align 2
	.type recip,@function
recip:
    fdiv s0, s0, s1
    ret
	.size recip, .-recip
