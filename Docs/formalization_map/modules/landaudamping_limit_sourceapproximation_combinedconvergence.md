---
module_path: LandauDamping/Limit/SourceApproximation/CombinedConvergence.lean
import_path: LandauDamping.Limit.SourceApproximation.CombinedConvergence
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
tags:
  - source-approximation
  - strong-convergence
  - retained-moments
---

# Combined source approximation convergence

## Main theorems

- `cutoffDifference_retained_carrier` — at every retained moment, the cutoff error is mixed measurable and finite in any fixed polynomial coefficient weight.
- `tendsto_xlowNorm_sepsMoment_Jeps_sub` — coherent moment smoothing applied after the physical Gaussian/spatial cutoff converges to the original retained moment family in `xlowNorm`.

## Mathematical role

The cutoff error has a uniform positive-radius Gevrey bound, hence polynomial finiteness by
half-radius absorption. Linearity of coherent smoothing splits the combined error into coherent
smoothing of the cutoff error and coherent smoothing error of the original datum. The first is
bounded by the scale-independent retained moment estimate and the second converges by dominated
convergence. A zero extension supplies the older smoothing estimate's all-index measurability
interface without adding assumptions outside the retained range.
