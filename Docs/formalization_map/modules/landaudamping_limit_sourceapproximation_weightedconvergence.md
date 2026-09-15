---
module_path: LandauDamping/Limit/SourceApproximation/WeightedConvergence.lean
import_path: LandauDamping.Limit.SourceApproximation.WeightedConvergence
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
source: cleanLD-datum-construction
tags:
  - landau-damping
  - source-approximation
  - convergence
  - gevrey
  - interpolation
---

# `LandauDamping/Limit/SourceApproximation/WeightedConvergence.lean`

## Main theorems

- `sobolevWeight_le_polyGevAbsorbConst_mul_halfRadius`, `weightedCoeffSq_sobolev_le_geometricMean`, `tendsto_weightedCoeffSq_sobolev_of_uniform_gevrey` — polynomial absorption, the explicit geometric-mean estimate, and its convergence consequence.

## Mathematical role

Hölder interpolation spends half of one uniformly controlled positive Gevrey radius to pay for
any fixed polynomial weight. The proof stays at the same retained multi-index, exposes finiteness
before `ENNReal.toReal`, and therefore consumes no next moment.

## Deferred tasks

The finite retained-index sum is assembled downstream once the fibrewise convergence theorem is
available.
