---
module_path: LandauDamping/Limit/SourceApproximation/SourceBounds.lean
import_path: LandauDamping.Limit.SourceApproximation.SourceBounds
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
tags:
  - source-data
  - approximation
---

# Bounds for the retained source approximation

## Main definitions

- `signedSourceApproximation` — apply heat smoothing and the moment cutoff to the signed, retained source family.

## Main theorems

- `source_lam1_pos` — positivity of the source radius.
- `source_signed_finite` — retained source-radius weighted energy is finite.
- `source_signed_finite_one` — unweighted energy is finite at every index of the zero extension.
- `memLp_source_signed_fibre` — every velocity fibre of that extension is in L².
- `aestronglyMeasurable_Jeps_source_signed` — measurable heat-smoothed fibres.
- `sum_sqrt_signedSourceApproximation_le` — uniform bound by the approximation constant times the source size.
- `tendsto_xlowNorm_signedSourceApproximation` — convergence to the retained source at every nonnegative polynomial order.

## Mathematical role

Exact helper estimates derived solely from the finite source datum. Measurability and fibre integrability are conclusions, not extra assumptions. The approximation constant is independent of the datum and the smoothing scale.

## Downstream users

SourceEstimates identifies this expression with the physical Gaussian-cutoff approximation.

## Deferred tasks

None within this module.
