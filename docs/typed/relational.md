# Typed results in the relational checker

The relational checker (`nocompiler equiv prove`) on a pair whose two sides carry signatures
(`#: fn …`) uses the typed checker's results in two ways: as **proved facts** (the signatures'
entry facts, `sigPreOk2`; the point types' unary facts at cuts, `uniOkWith`/`equiv_of_typed`),
and as **hints** for the search (sampling, candidate generation). Hints never enter the theorem:
every fact a certificate carries is checked by the Lean checker, and a type-derived fact enters
only through a proved lemma (`sigEntails_sound`, `styEntails_sound`).

## Typed hints

`equiv prove` runs the typed checker on each side with `--export-lean` (the theorem's records)
and `--export-json` (the same content as data). Rust inference reads the JSON
(`certificate/typed.rs`: signature, `regVar`, loops, edge substitutions):

- **Signature-guided sampling.** The entry states of the sample runs are drawn to meet both
  signatures: ranges and residues of single parameters (`16 ≤ n ≤ 128`, `8 ∣ n`), parameters an
  equation defines (`m = 4n + 8`), the other atoms by rejection; a capability's base gets a
  buffer address (AArch64: the buffer is mapped to the capability's length). The right
  signature's precondition is checked on the registers (variables solved from the input
  registers, `a1 = ρ + 8n`). When no such state is found the untyped sampler is used.
  RV64: `cert infer --left-typed FILE.json:FN --right-typed …`; AArch64: `propose` reads
  `Side.types`.
- **Entry-fact candidates.** The precondition's atoms (equations, bounds, power-of-two
  divisibility) and the relations between input registers that share a variable are written
  over the entry registers and appended to the signatures' bounds, filtered by the ISA's
  `sigEntails` (so `sigPreOk2` holds): `a2 = 8·a1` for `m = 8n`, not only power-of-two bounds.
- **Overwritten arguments (RV64).** The point facts name a parameter `x` by its entry register `r`
  when `r : int(x)` is an input and the precondition with the borrows' ranges (`0 ≤ base`,
  `0 ≤ len`, `base + len ≤ 2^64`) bounds `x` to a word (`Fn.argEnt`, proved by `Fn.argEnt_val`
  from `Sig.Pre`): `k ≤ n` at `sum`'s loop head, where `a1` holds `k` and no register holds `n`
  (`lean/Tests/Rel/PointArgs.lean`).

- **Loop ratios (RV64).** A loop's trip count from its measure and the edges into and back to
  its head (`thetas`), over the entry registers (`FnTypes::trips`); the two sides' counts
  predict the visit ratio of a loop pair (`n / 1` against `n / 2`: 2:1), tried first among
  the ratios the samples allow. A hint only: the samples still decide which ratios are tried.
  The relational invariants at the cuts remain the samples' affine fit (the point types give
  the same relations on the example pairs).

- **Unary facts on demand (RV64).** When a candidate fails without unary facts, the point types
  are asked about the goal the checker left undecided and the conditions of its path: at each
  cut, the condition or its negation over the cut's registers (`atCut`), kept when the side's
  point type entails it (`uniAsk`, `styEntails`; `uniOkWith` checks them again), then the check
  again (8 rounds). Only then every unary candidate (`uniFor`, a power-of-two bound per register,
  …). `REL_UNI_ASK=0` skips the first step; the report's `uni_from` says which step accepted.
  The unroll pair: 13 facts, total 9.6 s, against 43 facts, 39.8 s; the other pairs need none.

- **AArch64: the typed Lean proposer after the Rust one.** When the Rust candidates of a typed
  pair fail (or there are none), `inferT` (the point types' unary facts, `equiv_of_sigU`)
  instead of a rejection; its precondition is the signatures' bounds, not the sampled buffers
  (which `sigPreOk2` would reject). `a64_unroll` (`2 ∣ n`, unrolled twice): proved (total-left,
  16 s), rejected before.

`--no-sty` turns the first two off. Regression pairs: `crates/nocompiler-rel/tests/typed-hints/`
(`typed-hints.sh`). The test checks the Rust inference report, proves typed total
equivalence in Lean with Rust inference, and replays the accepted certificate.
The negative control must return sampled divergence without typed exports.

### Measurements (2026-12-15, `equiv prove`, one run each)

Hints on / `REL_TYPED_HINTS=0` / `--no-sty`; verdict, Rust proposal and total seconds.

| pair | hints | no hints | `--no-sty` |
|---|---|---|---|
| RV64 sum ~ sum_endptr | proved 2.5 / 10.6 | proved 2.9 / 11.1 | proved 4.0 / 12.4 |
| RV64 sum ~ sum_spill | proved 2.5 / 16.9 | proved 2.0 / 14.2 | proved 2.1 / 17.3 |
| RV64 sumalign | proved 2.5 / 9.3 | proved 1.7 / 7.3 | proved 1.7 / 7.1 |
| RV64 copysum (needs its certificate) | reject | reject | reject |
| RV64 sumrel (`m = 8n`) | **proved** 2.1 / 8.7 | reject (samples differ) | reject |
| AArch64 sum ~ sum_idx | proved 0.3 / 5.7 | proved 0.4 / 5.9 | proved 0.3 / 5.7 |
| AArch64 sumalign | proved 0.3 / 5.8 | proved 0.7 / 6.5 | proved 0.3 / 5.8 |
| AArch64 sumrel (`m = 8n`) | **proved** 0.2 / 7.9 | reject (entry relation) | reject |
