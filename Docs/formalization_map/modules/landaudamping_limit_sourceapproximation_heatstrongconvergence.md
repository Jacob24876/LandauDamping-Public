---
module_path: LandauDamping/Limit/SourceApproximation/HeatStrongConvergence.lean
import_path: LandauDamping.Limit.SourceApproximation.HeatStrongConvergence
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - source-approximation
  - heat-kernel
  - strong-convergence
---

# Strong heat convergence

## Main definitions

- `heatConvolution` — normalized Gaussian convolution on Euclidean velocity-frequency space.

## Main theorems

- `eLpNorm_thetaepsHeatC_one` — exact unit kernel mass in the complex L1 norm.
- `integrable_heatConvolution` — the convolution integral exists at every point for L2 data.
- `memLp_heatConvolution` — heat convolution preserves L2 membership.
- `eLpNorm_heatConvolution_le` — the heat operator is an L2 contraction.
- `heatConvolution_sub` — linearity on differences of L2 functions.
- `eLpNorm_heatConvolution_sub_smooth_le` — first-moment error estimate for smooth compactly supported data.
- `eLpNorm_heatConvolution_sub_compare` — comparison with a smooth approximant through contraction and the triangle inequality.
- `tendsto_eLpNorm_heatConvolution_sub_self` — strong convergence for arbitrary L2 data as the positive heat scale tends to zero.

## Mathematical role

The top retained source moment need not have another velocity derivative. Smooth compactly
supported L2 approximation pays for the derivative estimate only on the approximating function;
the contraction then extends strong convergence to all L2 functions. This is a single-fibre
result. The mixed lattice sum, polynomial weights, and coherent physical source approximation
are separate steps of the ongoing packet D.

## Compatibility notes

The locally scoped elaboration transparency setting resolves equivalent real/complex normed-space
instances. It adds no mathematical assumption; in particular dimension zero is included.
