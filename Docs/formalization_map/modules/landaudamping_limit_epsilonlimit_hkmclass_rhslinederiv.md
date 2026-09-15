---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/RhsLineDeriv.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.RhsLineDeriv
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - velocity-moments
  - shear-product
  - term-by-term-differentiation
---

# Differentiating `eq:unreg-profile`'s right-hand side in the velocity frequency

## Main theorems

- `multiIndex_add_single_sub_single` — adding then removing the same coordinate is the identity on multi-indices, with no truncation hazard.
- `multiIndex_sub_single_add_single` — removing one coordinate and adding another commutes **provided the removed coordinate is present**; at `β j = 0` the two sides genuinely differ.
- `multiIndex_sub_single_add_single_self` — removing a **present** coordinate and putting it back is the identity.
- `multiIndex_apply_le_sum` — a multi-index's value at any coordinate is at most its order.
- `euclidean_single_apply` — the coordinate direction, evaluated.
- `hasDerivAt_dtSymbol_line` — the streaming symbol is affine along a coordinate line, with slope `i·δ_{ij}`.
- `dtMoment_step_identity` — the algebraic core: Leibniz's three terms are absorbed by `M4`'s own two-term shape at the shifted index, the coefficient `(β + e_i)_j = β_j + δ_{ij}` splitting along the split.
- `hasDerivAt_dtMoment_line` — one velocity-frequency derivative of `dtMoment t A β j` is `i · dtMoment t A (β + e_i) j`.
- `gradVCoeff_eq_dtMoment_zero` — the background multiplier **is** the streaming bracket at time zero, so no second Leibniz computation is needed for it.
- `norm_shearTerm_dtMoment_le` — one summand of the sheared streaming bracket, bounded by the field's `ℓ¹` profile times a constant.
- `norm_euclidean_single_one` — the coordinate direction has unit length in the Euclidean fibre.
- `hasDerivAt_shearDot_dtMoment_line` — **the interchange, proved**: `∂_{η_i}` passes the shear `tsum` at the quadratic term.
- `hasDerivAt_shearDot_gradVCoeff_line` — the same for the background term, where the homogeneous collapse makes the sum finite and no license is needed.
- `hasDerivAt_unregProfileRhs_line` — **the module's deliverable**: `∂_{η_i} R[f⁰,a]_β = i · R[f⁰,a]_{β+e_i}`.

## Mathematical role

`MATH-R9-limit-class-membership` item (c) needs `UnregProfileSolution.heqn` at every retained
moment of the `ε` limit, not only at `α = 0`. With `HkmClass/Naming.lean`'s naming identity in hand
the per-moment equations are forced to be the `α = 0` equation differentiated in `η`; this module
supplies the half of that differentiation that concerns the **right-hand side**.

The quadratic term is a shear product, i.e. an infinite lattice sum, and
`MATH-P10-shear-momentderiv` records that `∂_η^α` past that sum is a genuine analytic license
(`hcomm`) rather than a rewriting step — Mathlib's series-differentiation theorems need a summable
majorant for the *derivative* series, and on the divergent branch the `tsum` is the junk value `0`
while the derivative identity fails. **This module is the first place in the tree where that
majorant is exhibited rather than assumed.** Its two inputs are the field's `ℓ¹` mass on the
lattice and one sup bound on the retained moments; they suffice because the streaming symbol
`i(η − t·k)_j` carried by the `ℓ`-th summand is `ℓ`-**independent** (`Nonlinear.dtSymbol_shift`),
so it contributes a constant on any bounded set of velocity frequencies.

Everything is stated as a one-dimensional derivative along the line `r ↦ η + r·e_i` rather than as
a Fréchet derivative. The consumer differentiates one coordinate at a time and never assembles the
operator, and the one-dimensional form keeps the `tsum` bookkeeping scalar (`tsum_mul_left` rather
than `ContinuousLinearMap.smulRightL.map_tsum`).

## Downstream users

`HkmClass/RhsLineBound.lean` (which reuses `norm_shearTerm_dtMoment_le`),
`HkmClass/EquationDeriv.lean` (the commutation step), and through it
`HkmClass/MomentEquation.lean`.

## Compatibility notes

Nothing here mentions a horizon, a solution, or positivity of the time: the hypotheses are about a
coefficient family and a lattice-indexed field, and the statements hold at every real `t`. The two
families' one-step naming identities enter as hypotheses (`hAline`, `hf0line`), in the same line
form the consumer produces them.

`gradVCoeff f0 β = dtMoment 0 f0 β` is recorded rather than repaired: both names are landed and
load-bearing, and `run_acceleration.md` §1.3's "two spellings of one bracket" is the failure mode
this identity documents. Every `η`-derivative statement about the background term is obtained
through it rather than re-proved.

## Deferred tasks

None. The interchange license `MATH-P10-shear-momentderiv` remains open as an entry, because the
four landed consumers named there still carry `hcomm` as a hypothesis and are unchanged; what this
module adds is a *sufficient condition* for it in the shape the `ε` limit supplies, not a removal
of the hypothesis from those declarations.
