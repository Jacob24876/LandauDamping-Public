---
module_path: LandauDamping/Limit/SourceApproximation/InitialIdentification.lean
import_path: LandauDamping.Limit.SourceApproximation.InitialIdentification
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - source-approximation
  - initial-trace
---

# Initial identification without continuous source representatives

## Main theorems

- `ae_eq_of_pointwise_and_eLpNorm_tendsto` — uniqueness between an almost-everywhere pointwise limit and the L2 limit.
- `profileReconstruction_congr_ae_coeff` — physical synthesis is unchanged by coefficient equality almost everywhere, without fibre continuity assumptions.
- `EpsilonLimitSetup.limitCoeffRep_zero_ae_of_eLpNorm_tendsto` — identify the constructed initial base coefficient almost everywhere from L2 approximation.
- `tendsto_eLpNorm_zero_of_xlowNorm` — convergence in the retained norm implies L2 convergence of the base coefficient; finite energy is explicit.

## Mathematical role

The independent source may choose arbitrary measurable coefficient representatives. Pointwise
convergence to those representatives is unnecessary and generally false on their null sets. A
subsequence of the norm-convergent approximation agrees almost everywhere with the constructed
pointwise limit. Countability of the lattice gives one null set for the reconstruction integral.
