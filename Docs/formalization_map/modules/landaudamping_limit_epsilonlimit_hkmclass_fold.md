---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/Fold.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.Fold
namespace: LandauDamping.Limit
dependency_layer: DifferentialOperators
status: production
source: cleanld
tags:
  - multi-index
  - velocity-moments
  - finite-regularity
---

# The naming identity from first derivatives alone

## Main definitions

- `listMultiIndex` — the multi-index a sublist of coordinates contributes to `γ`; the accumulator of the fold induction.

## Main theorems

- `listMultiIndex_nil`, `listMultiIndex_cons` — its two structural equations.
- `sum_listMultiIndex` — the total degree accumulated by a sublist is the list sum of the coordinates.
- `listMultiIndex_finRange` — the whole fold accumulates exactly `γ`.
- `sum_multiIndex_map_finRange` — and exactly the total degree `|γ|`.
- `iterate_coordDerivX_of_step` — iterating one coordinate derivative `n` times moves the index by `n·e_i`, carrying any constant.
- `foldr_coordDerivX_of_step` — the `List.foldr` defining `CoordSobolev.iteratedCoordDerivX`, executed.
- `iteratedCoordDerivX_of_step` — **the naming identity `∂^γ A_0 = i^{|γ|}·A_γ` from the one-step equations `∂_i A_β = i·A_{β+e_i}` and differentiability alone**, with `|γ| ≤ m`.

## Mathematical role

`Limit.iteratedCoordDerivX_moment` (`HkmClass/Shift.lean`) derives the same conclusion for a
*regularized* family, and it uses `FieldTrace.iteratedCoordDerivX_add_single`, whose hypothesis is
`ContDiff ℝ ∞` of the base fibre.

That hypothesis is unavailable at the `ε` limit. The limiting fibres of `HkmClass/MomentRep.lean`
are obtained by passing a Fréchet derivative through a uniform limit, one order at a time, so they
are known to be differentiable only through the finitely many orders the retained moment budget pays
for, and are never known to be `C^∞`. Any route through a Clairaut-style commutation is therefore
closed at the limit.

This module is the replacement, and it needs nothing beyond first differentiability at each order
used. `CoordSobolev.iteratedCoordDerivX γ` is *by definition* a `List.foldr` over `List.finRange d`
of the iterates `(∂_j)^{γ j}`, in a fixed order; the proof simply executes that fold. The inner
lemma steps one `∂_i` at a time through `Function.iterate_succ_apply'`, and the outer list induction
consumes one coordinate of the fold at a time. At no point are two different `∂_i`, `∂_j` exchanged,
so Clairaut never appears.

## Interval and regime

No time, no scale, no measure: calculus on `Geometry.X d` at one frozen family of functions, at
every point of `X d`. Everything is capped at one order `m` — the step equation where `|β| < m`,
differentiability where `|β| ≤ m`, the conclusion for `|γ| ≤ m` — which is exactly what makes the
statement usable at an object with only finitely many derivatives.

## Downstream users

`HkmClass/Naming.lean`, where the one-step equations are
`EpsilonLimitSetup.coordDerivX_limitMomentRep` and the conclusion is the `ε`-limit naming identity.

## Compatibility notes

- Nothing here mentions a Landau-damping object; the statement is about
  `CoordSobolev.coordDerivX`/`iteratedCoordDerivX` and an abstract multi-index-indexed family.
  Promotion to `AnalysisBase` is registered as `PROM-R9-shifted-moment-family`.
- The `ℂ`-valued form (rather than a general normed space) is deliberate: the constant carried
  through the fold is `Complex.I ^ n`, and the codomain's own multiplication is what makes the
  constant-pull-out step `FieldTrace.coordDerivX_const_mul` rather than an `ℝ`-smul.
