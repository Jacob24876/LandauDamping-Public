---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/FlatEnvelope.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.FlatEnvelope
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - uniqueness
  - shear
---

# Flat bounds for the unregularized difference equation

## Main theorems

- `norm_le_of_envelope` — an envelope at a nonnegative order gives a flat bound.
- `bracket_mul_norm_le_of_envelope` — an envelope at order at least one absorbs a bracket factor.
- `norm_shearDot_le_of_flat` — a uniformly bounded datum times the field's summable row mass bounds the shear.
- `tsum_shearRowMass_le` — the total row mass is bounded by the sum of the component bounds.
- `norm_dtMoment_le_of_envelope` — flat streaming-moment bound after absorbing its linear symbol.
- `norm_gradVCoeff_le_of_envelope` — flat equilibrium-gradient bound after absorbing its linear symbol.
- `UnregClass.envBound_f0_moment` — the equilibrium's retained moments carry an order-`q₀+1` envelope.
- `UnregClass.envBound_f0_const_nonneg` — nonnegativity of the equilibrium envelope constant.
- `UnregClass.hside_zero` — the unweighted field mode sum satisfies its summability threshold.
- `UnregClass.fieldSumConst_nonneg'` — nonnegativity of the unweighted mode-sum constant.
- `UnregClass.tsum_shearRowMass_le` — a class member's total field row mass is uniformly bounded.
- `tsum_shearRowMass_diff_le` — the difference field's row mass is bounded by twice that constant.

## Mathematical role

These are the flat bounds consumed by `EnergyDom.lean`. The class's enlarged polynomial
envelope absorbs the streaming symbol; no decay of the sheared right-hand side is claimed.
Every estimate is finite-order and symmetric at the eventual pair-level application.

## Interval and regime

The class estimates hold on `[0,T]` at moments with `|α|+q ≤ ⌊P.m⌋`, `d<2q`.

## Deferred tasks

The remaining uniqueness assembly is recorded in `MATH-P15a-uniqueness-assembly` and
`MATH-R9-limit-class-membership`.
