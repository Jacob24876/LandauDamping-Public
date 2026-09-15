---
module_path: LandauDamping/Limit/SourceApproximation/GevreySynthesisConvergence.lean
import_path: LandauDamping.Limit.SourceApproximation.GevreySynthesisConvergence
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - Gevrey convergence
  - coefficient integrability
  - Fourier reconstruction
---

# Gevrey synthesis convergence

## Main definitions

- `gevreyL2ToL1Const` — the finite norm of the inverse Gevrey weight, enlarged by one.

## Main theorems

- `gevreyL2ToL1Const_pos` — positivity of the comparison constant.
- `integrable_of_gevreyWeightedCoeffSq` — positive-radius weighted-square finiteness gives joint coefficient integrability.
- `integral_norm_le_gevreyL2ToL1Const_mul` — direct exponentially weighted Cauchy–Schwarz from joint Gevrey `L²` to coefficient `L¹`.
- `tendsto_integral_norm_of_gevL2Norm` — positive-radius Gevrey `L²` convergence implies joint coefficient `L¹` convergence.
- `scatteringProfileReconstruction_moment` — passes a finite-time reconstructed moment identity to independently selected scattering limits.

## Mathematical role

This is the convergence bridge used when passing finite-time reconstructed moment identities to
the scattering limit. It uses the inverse exponential weight directly, so it introduces no
polynomial order or dimension-dependent loss.

## Deferred tasks

None.
