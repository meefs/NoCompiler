# fp_typed_l.s with its floating-point contract in the file (`#~ fp`, read by nocompiler-rel only):
#~ witness dotf {"valuation":[8192,8192,1,4096],"gpr":[[0,8192],[1,8192],[3,4096],[30,65536]],"maps":[[8192,4],[4096,4]]}
#~ fp dotf --fp32 --outs none --fp-out x3 --fp-array x0:1 --fp-array x1:1 --fp-trip x2:sig --approx 1e-2
# Typed binary32 dot product (fp_typed_r.s with fmadd), the trip count bounded by the signature: fmul + fadd per element, result at ω.
#: fn dotf [ρ, σ, n, ω]
#:   in     x0: int(ρ), x1: int(σ), x2: int(n), x3: int(ω)
#:   borrow ρ ↦ bytes[4n] ro, σ ↦ bytes[4n] ro, ω ↦ bytes[4] rw
#:   where  n ≤ 256
#:   stack  0
	.text
	.globl dotf
	.p2align 2
	.type dotf,@function
dotf:
    movi d0, #0
    cbz  x2, .Lexit
.Lloop:
    #: inv [k] x0: int(ρ + 4n − 4k), x1: int(σ + 4n − 4k), x2: int(k), x3: int(ω) where 1 ≤ k ≤ n decreases k
    ldr  s1, [x0], #4
    ldr  s2, [x1], #4
    fmul s1, s1, s2
    fadd s0, s0, s1
    subs x2, x2, #1
    b.ne .Lloop
.Lexit:
    str  s0, [x3]
    ret
	.size dotf, .-dotf
