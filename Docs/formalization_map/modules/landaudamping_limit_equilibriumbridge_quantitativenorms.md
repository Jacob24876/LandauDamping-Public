---
module_path: LandauDamping/Limit/EquilibriumBridge/QuantitativeNorms.lean
import_path: LandauDamping.Limit.EquilibriumBridge.QuantitativeNorms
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

# Quantitative equilibrium norm wrappers

## Main definitions

- `retainedSobNormAbsorbConst`, `xlowNormAbsorbConst`, `xmidNormAbsorbConst`, `bgThetaZeroAbsorbConst` — named parameter-only absorption costs for the four norm wrappers.

## Main theorems

- `retainedSobNormAbsorbConst_nonneg`, `xlowNormAbsorbConst_nonneg`, `xmidNormAbsorbConst_nonneg`, `bgThetaZeroAbsorbConst_nonneg` — positivity licenses for the named costs.
- `integrable_sobolevWeight_sq_analyticMomentFamilyOfSchwartz`, `integrable_sobolevGevreyWeight_sq_analyticMomentFamilyOfSchwartz` — analytic-majorant integrability at each retained moment.
- `sobolevNormQ_analyticMomentFamilyOfSchwartz_eq_integral`, `sqrt_thetaZeroSq_analyticMomentFamilyOfSchwartz_eq_integral` — zero-mode real-integral identities, with finiteness established before `ENNReal.toReal`.
- `retainedSobNorm_analyticMomentFamilyOfSchwartz_le`, `xlowNorm_analyticMomentFamilyOfSchwartz_le`, `xmidNorm_analyticMomentFamilyOfSchwartz_le`, `bgThetaZero_analyticMomentFamilyOfSchwartz_le` — the finite-sum and finite-maximum bounds by `physicalMomentSum M0 lam0`.

## Mathematical role

The Schwartz equilibrium is supported at spatial lattice mode zero.  This collapses each internal
`weightedCoeffSq` to one velocity-frequency integral.  A lower Sobolev–Gevrey weight is absorbed
by the source analytic radius, uniformly in the datum; summing over any retained cutoff at most
`M0`, or taking the finite `ThetaZero` maximum, is then controlled by the displayed
`physicalMomentSum M0 lam0`.

No additional `(2*pi)` factor occurs here.  The argument starts from
`analyticMomentFamilyOfSchwartz`, so its Fourier normalization is already present in every
summand of `physicalMomentSum`.

## Source correspondence

- No new `alignment:` row is claimed.  These declarations are quantitative wiring for the
  already-recorded `thm:MV` analytic equilibrium hypothesis; they do not introduce a separate
  source-labelled assertion.

## Deferred tasks

- None.
