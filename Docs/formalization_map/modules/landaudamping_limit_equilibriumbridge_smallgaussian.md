---
module_path: LandauDamping/Limit/EquilibriumBridge/SmallGaussian.lean
import_path: LandauDamping.Limit.EquilibriumBridge.SmallGaussian
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - equilibrium
  - inhabitation
  - thresholds
---

# The public bridge, non-vacuously: a small nondegenerate equilibrium

## Main definitions

- `scaledGaussianMomentFamily` — the Gaussian velocity-moment family scaled by a **real** constant `c`. Real rather than complex deliberately: `physicalMomentSum`'s homogeneity then reads `|c|` and the nondegeneracy reads `c != 0`, with no complex-modulus bookkeeping.
- `smallGaussianScale` — the scaling constant `bridgeDelta0 d q lam0 C_W / (1 + physicalMomentSum (q+1) lam0 (gaussianMomentFamily d))`. The `1 +` in the denominator is what makes it well defined without knowing that the unscaled sum is nonzero.

## Main theorems

- `S3RegX_const_mul` — **the one genuinely general step**: a complex constant times an `S3` bundle member is again one. `Limit.iteratedCoordDerivX_const_mul_complex` moves the constant out of every derivative and `Integrable.const_mul`/`MemLp.const_mul` absorb it.
- `scaledGaussianMomentFamily_apply` — the defining identity, `simp`.
- `contDiff_gaussianMomentFamily_comp` — every fibre of the *unscaled* Gaussian family is smooth on the chart. This is what lets `hvel` be proved for the scaled family at **every** `beta`, and it is the reason the scaling is done at the Gaussian rather than for an arbitrary datum (see below).
- `iteratedCoordDerivX_scaledGaussianMomentFamily`, `scaledGaussianMomentFamily_of_ne`, `s3RegX_weight_mul_scaledGaussianMomentFamily`, `integrable_analyticWeight_sq_scaledGaussianMomentFamily` — the four fields of `Limit.AnalyticMomentDatum` for the scaled family: the constant commutes past `i^{|alpha|}`, past the mode cutoff, out of the `S3` bundle by `S3RegX_const_mul`, and out of the weighted `L^2` integrand as `|c|^2`.
- `analyticMomentDatum_scaledGaussian` — the four together, at every real `c` and every radius `0 <= lam0`.
- `physicalMomentSum_scaledGaussian` — **degree-one homogeneity**: `physicalMomentSum M lam (c . f0) = |c| physicalMomentSum M lam f0` at the Gaussian, each summand being `sqrt(int |c|^2 (.)^2) = |c| sqrt(int (.)^2)`. This is the whole reason a *small* nondegenerate datum exists.
- `smallGaussianScale_pos` — the scale is strictly positive, from `Limit.bridgeDelta0_pos`.
- `physicalMomentSum_smallGaussian_le` — at that scale the moment sum is **at** the threshold `bridgeDelta0`.
- `scaledGaussianMomentFamily_zero_zero_ne_zero` — the scaled family is nondegenerate for `c != 0`: its zeroth moment at the zero mode takes the value `c` at `eta = 0`, because `f0hat(0) = e^0 = 1`.
- `exists_small_nondegenerate_analyticMomentDatum` — a small nondegenerate datum exists: all four fields, a nonzero zeroth moment, and cleanLD's smallness at the explicit threshold, all at once.
- `nonempty_equilibriumClass_nondegenerate` — **the module deliverable**: the whole hypothesis list of `Limit.equilibriumClass_of_analyticMomentDatum` is satisfied simultaneously by a family whose zeroth moment is a nonzero Gaussian, so the public bridge really does produce a `Limit.EquilibriumClass`.

## Mathematical role

`EquilibriumBridge/PhysicalDatum.lean` inhabits `Limit.AnalyticMomentDatum` and so closes the
vacuity risk on the *hypothesis bundle*. It does not by itself close it on
`Limit.equilibriumClass_of_analyticMomentDatum`, which additionally asks for cleanLD's smallness
`physicalMomentSum (q+1) lam0 f0 <= delta0 <= bridgeDelta0` — and the Gaussian's moment sum is a
fixed positive number while the all-zero family satisfies the smallness trivially. So the
conjunction was satisfiable only *degenerately*, which is exactly the reading
`Limit.equilibriumClass_zero` exists to warn against. This module removes that residual.

### Why the scaling is done at the Gaussian rather than generically

`AnalyticMomentDatum.const_mul` cannot be stated for an arbitrary datum. The naming equation
`hvel` is quantified over **every** `beta`, so proving it for the scaled family needs smoothness of
`f0 beta . xToEuclidean` at every `beta` — while the datum only supplies the `S3` bundle, hence
smoothness, for `|beta| <= 1`. At the Gaussian every derivative is smooth
(`contDiff_witnessGaussianX_deriv`), so the four fields go through concretely. `S3RegX_const_mul`
is stated separately because it is the one step that does generalize.

## Downstream users

None yet: like `PhysicalDatum.lean` this is a fidelity statement, and its consumers are the
register and the R3 module pages.

## Compatibility notes

Every hypothesis is cleanLD's own. `d < 2q` is `M_0 > d/2 + 1`; `0 < lam0` and `P.lam1 < lam0` are
`thm:MV`'s opening `lam0 > lam1 > lam2 > 0` (the R3 packet's recorded finding (iii)); `C_W` needs
no sign hypothesis, because `bridgeDelta0` divides by `1 + |C_W|`.

## Deferred tasks

- No `alignment:` rows: an inhabitation witness formalizing no labelled statement, in the
  convention `Limit.equilibriumClass_gaussian` and `Limit.unregProfileSolution_zero` already use.
  The source label for what the witness unblocks stays on the `thm:MV` row of
  `landaudamping_limit_equilibriumbridge.md`.
- `S3RegX_const_mul` mentions no Landau-damping object and belongs beside `FieldTrace.S3RegX`;
  recorded on `PROM-R3-equilibrium-bridge-general` with the two siblings from
  `PhysicalDatum.lean`, and kept in the paper layer for the reason that entry gives.
- What remains open on `MATH-MAIN-equilibrium-public-bridge` after this module is **only the
  quantifier**: `thm:MV` says "for every smooth `f0` of `v`" and the Lean says "for every
  coefficient family satisfying `AnalyticMomentDatum`". No vacuity component is left.
