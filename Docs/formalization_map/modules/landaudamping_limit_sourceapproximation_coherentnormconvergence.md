---
module_path: LandauDamping/Limit/SourceApproximation/CoherentNormConvergence.lean
import_path: LandauDamping.Limit.SourceApproximation.CoherentNormConvergence
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - source-approximation
  - strong-convergence
  - retained-moments
---

# Coherent moment convergence

## Main definitions

- `sepsMomentMajorant` — a finite sum of retained coefficient norms with scale-independent Gaussian derivative bounds.

## Main theorems

- `norm_sepsMoment_sub_le_majorant` — pointwise domination of the coherent smoothing error.
- `sepsMomentMajorant_nonneg` — nonnegativity of the majorant.
- `memLp_weight_mul_norm_of_weightedCoeffSq` — weighted coefficient energy finiteness gives the real weighted norm in L2.
- `memLp_weight_sepsMomentMajorant` — finite sums give an L2 majorant from the retained family alone.
- `tendsto_weightedCoeffSq_sepsMoment_sub` — dominated convergence for each retained weighted coefficient energy.
- `tendsto_xlowNorm_sepsMoment_sub` — square roots and finite summation give convergence in the required retained-moment norm.

## Mathematical role

Only indices beta componentwise below alpha are used. The filter proof reduces to sequences to use
the almost-everywhere measurable dominated-convergence theorem; it does not strengthen source
measurability to pointwise measurability. This is a fixed-source convergence theorem, before the
cutoff and coherent smoothing are combined into a physical approximant.
