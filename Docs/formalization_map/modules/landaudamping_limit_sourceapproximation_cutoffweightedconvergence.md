---
module_path: LandauDamping/Limit/SourceApproximation/CutoffWeightedConvergence.lean
import_path: LandauDamping.Limit.SourceApproximation.CutoffWeightedConvergence
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - source-approximation
  - strong-convergence
  - retained-moments
---

# Weighted cutoff convergence

## Main theorems

- `tendsto_weightedCoeffSq_sobolev_of_eventual_uniform_gevrey` — the interpolation argument only needs measurable finite bounded coefficients eventually along its filter.
- `aestronglyMeasurable_Jeps_of_memLp` — global coefficient measurability of the cutoff from continuous heat fibres.
- `tendsto_weightedCoeffSq_sobolev_Jeps_sub` — convergence in every fixed polynomially weighted coefficient energy from source Gevrey finiteness.
- `tendsto_xlowNorm_Jeps_sub` — finite summation gives convergence in the exact retained moment norm required by the varying-datum epsilon-limit constructor.

## Mathematical role

The source Gevrey bound uniformly controls the cutoff at a positive radius. Interpolation with
unweighted convergence then pays for every fixed polynomial frequency weight. Summation stops
at the original retained moment order; no additional velocity moment is assumed.
