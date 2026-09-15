---
module_path: LandauDamping/Limit/EquilibriumBridge/QuantitativeBounds.lean
import_path: LandauDamping.Limit.EquilibriumBridge.QuantitativeBounds
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - landau-damping
  - equilibrium
  - quantitative
  - r12
---

# Quantitative equilibrium-weight bridge

## Main definitions

- `analyticSobolevAbsorbConst`, `analyticWeightedMomentSum` — the scalar absorption cost and the finite sum of zero-mode weighted norms.

## Main theorems

- `analyticSobolevAbsorbConst_nonneg`, `sobolevGevreyWeight_zero_le_exp_norm` — positivity and the pointwise domination by the displayed physical analytic weight.
- `sqrt_integral_sobolevGevreyWeight_le`, `analyticWeightedMomentSum_nonneg`, `analyticWeightedMomentSum_le_physicalMomentSum` — the single-moment and finite-sum comparisons, with majorant integrability supplied before real-valued square roots are compared.

## Mathematical role

For `N <= M`, the displayed `physicalMomentSum M lam0 a` controls the internal zero-mode sum
through `N` at every fixed polynomial order and every stretched-exponential radius `mu < lam0`.
The constant depends only on the scalar parameters and is chosen outside `a`.  No Fourier
normalization factor appears: this theorem already measures the normalized carried family.

## Deferred tasks

- None.  The carrier-specific rewrites to `bgThetaZero`, `retainedSobNorm`, `xlowNorm`, and
  `xmidNorm` land in `EquilibriumBridge/QuantitativeNorms.lean`.
