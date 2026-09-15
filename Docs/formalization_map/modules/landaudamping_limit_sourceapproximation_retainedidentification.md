---
module_path: LandauDamping/Limit/SourceApproximation/RetainedIdentification.lean
import_path: LandauDamping.Limit.SourceApproximation.RetainedIdentification
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - landau-damping
  - source-approximation
  - coefficient-identification
---

# Retained source identification

## Main definitions

None.

## Main theorems

- `sourceApproxCutoffFamily_eq_Jeps_signedRetainedSource` — identifies each retained physical cutoff coefficient with the internally regularized signed source coefficient.
- `sourceApproxCarrier_eq_sepsMoment_Jeps_signedRetainedSource` — identifies the coherent physical carrier with the finite signed-source approximation.
- `heatConvolution_const_mul` — pulls a constant scalar through heat convolution.

## Mathematical role

This is the pointwise normalization bridge used by the quantitative source estimates.

## Downstream users

The finite-source approximation bounds and public construction.

## Deferred tasks

None.
