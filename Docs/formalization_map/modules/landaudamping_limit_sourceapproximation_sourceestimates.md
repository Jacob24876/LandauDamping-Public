---
module_path: LandauDamping/Limit/SourceApproximation/SourceEstimates.lean
import_path: LandauDamping.Limit.SourceApproximation.SourceEstimates
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - landau-damping
  - source-approximation
  - quantitative-budget
  - varying-datum
---

# Quantitative estimates for the actual source approximation

## Main definitions

- `sourceApproximationScale` — clips positive approximation scales at one and assigns the safe scale one elsewhere.
- `sourceApproximationScale_pos` — the totalized approximation scale is always positive.
- `sourceApproximationScale_le_one` — the totalized approximation scale stays in the proved window.
- `sourceApproximationScale_eq` — on `0 < eps ≤ 1`, the totalized scale equals `eps`.
- `boundedSourceApproxCarrier` — the physical source approximation evaluated at the clipped scale.
- `sourceConstructionCost` — the uniform product of the approximation cost and sharp-radius absorption cost.
- `sourceConstructionCost_pos` — the uniform construction cost is strictly positive.

## Main theorems

- `boundedSourceApproxCarrier_eq_signedSourceApproximation` — identifies retained physical coefficients with the signed finite-source expression.
- `aestronglyMeasurable_boundedSourceApproxCarrier` — supplies retained product measurability without an external licence.
- `weightedCoeffSq_boundedSourceApproxCarrier_ne_top`, `sum_sqrt_boundedSourceApproxCarrier_le` — give source-radius finiteness and the scale-independent source-size budget.
- `weightedCoeffSq_signedRetainedSource_sobolev_ne_top`, `weightedCoeffSq_boundedSourceApproxCarrier_sobolev_ne_top` — supply the polynomial Sobolev finiteness required by varying-datum compactness.
- `tendsto_xlowNorm_boundedSourceApproxCarrier` — proves convergence to the signed retained source in every nonnegative retained low norm.
- `smallDataAt_boundedSourceApproxCarrier` — converts the uniform source budget to sharp small data at `datumRadius`.

## Mathematical role

This is the quantitative interface between the concrete Gaussian source approximation and the
varying-datum construction.  The clipped scale makes the estimates available for every positive
PDE regularization scale while agreeing with the original scale near zero.  Every constant is
chosen before the source datum and approximation scale.

## Downstream users

The source approximation assembly and the varying-datum global constructor.

## Deferred tasks

None.
