---
module_path: LandauDamping/Limit/SourceApproximation/HeatPointwise.lean
import_path: LandauDamping.Limit.SourceApproximation.HeatPointwise
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - landau-damping
  - source-approximation
  - heat-convolution
  - gevrey-decay
---

# Pointwise control of heat-convolved source coefficients

## Main definitions

- `heatPointwiseKernel` — the Gaussian heat kernel multiplied by the transported velocity Gevrey weight.

## Main theorems

- `memLp_heatPointwiseKernel` — the transported kernel belongs to `L²` for positive heat scale and sub-Gaussian Gevrey order.
- `continuous_heatConvolution_of_mixedCoeffL2` — heat convolution gives every mixed `L²` coefficient fibre a continuous representative.
- `FiniteGevreyCoeff.hasMixedGevreyDecay_heatConvolution` — finite mixed Gevrey energy yields a uniform pointwise mixed Gevrey decay class after heat convolution.

## Mathematical role

This module converts the independent source datum's weighted mixed `L²` control into the
continuous pointwise decay required by the physical Gaussian coefficient identification.  The
constant is chosen before the lattice mode and velocity frequency, so it is uniform in both.

## Downstream users

`LandauDamping.Physical.SourceGaussianCoefficients` uses the decay theorem to invert the
heat-convolved synthesis mode by mode.

## Deferred tasks

None.
