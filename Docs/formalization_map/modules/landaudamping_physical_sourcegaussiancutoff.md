---
module_path: LandauDamping/Physical/SourceGaussianCutoff.lean
import_path: LandauDamping.Physical.SourceGaussianCutoff
namespace: LandauDamping.IndepMV
dependency_layer: FunctionSpaces
status: production
tags:
  - landau-damping
  - source-approximation
  - gaussian-cutoff
  - schwartz
---

# `LandauDamping/Physical/SourceGaussianCutoff.lean`

## Main definitions

- `sourceEuclideanChart`, `sourceGaussianCutoff` — the Euclidean physical realization and its
  unnormalized Gaussian velocity cutoff.
- `SourceDatum.gaussianCutoffFibreSchwartz` — the cutoff as a Schwartz velocity fibre.

## Main theorems

- `SourceDatum.hasTemperateGrowth_sourceEuclideanChart`, `SourceDatum.exists_uniform_raw_derivative_bound`, `SourceDatum.hasTemperateGrowth_velocityFibre` — source derivative bounds give uniform control on both physical carriers and temperate growth on every velocity fibre.
- `SourceDatum.gaussianCutoffFibreSchwartz_apply`, `SourceDatum.periodic_sourceGaussianCutoff` — identify the Schwartz map and preserve exact position periodicity.
- `tendsto_sourceGaussianCutoff_zero`, `norm_sourceGaussianCutoff_le` — remove the cutoff pointwise under a uniform norm majorant.

## Source correspondence

No `alignment:` row is claimed. These are internal admissibility lemmas for the source
approximation.

## Deferred tasks

None.
