---
module_path: LandauDamping/Physical/SourceGaussianCoefficients.lean
import_path: LandauDamping.Physical.SourceGaussianCoefficients
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
tags:
  - landau-damping
  - source-approximation
  - gaussian-cutoff
  - coefficient-identification
---

# Physical coefficients of Gaussian source moments

## Main definitions

None.

## Main theorems

- `IsMixedSynthesis.physCoeff_eq` — invert a literal mixed synthesis with Gevrey-decaying coefficients, including the exact spatial normalization.
- `SourceDatum.physMomentCoeff_gaussianCutoff` — identify every retained physical moment coefficient of the Gaussian-cutoff source with the corresponding heat-convolved source coefficient.

## Mathematical role

This closes the normalization bridge between the independent source convention and the physical
coefficient family used by the epsilon-limit construction.

## Downstream users

The coherent source approximation family.

## Deferred tasks

None.
