---
module_path: LandauDamping/Limit/EpsilonLimit/Field.lean
import_path: LandauDamping.Limit.EpsilonLimit.Field
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - field
  - trace
alignment:
  - label: thm:P15-limit
    declaration: EpsilonLimitSetup.limitFieldCoeff_eq_bare
    status: proved
---

# Pointwise trace and electric-field convergence

## Main definitions

- `EpsilonLimitSetup.limitZeroMoment`, `EpsilonLimitSetup.limitFieldCoeff` — the pointwise zeroth-moment representative and the limiting field Fourier coefficients.

## Main theorems

- `sqrt_fibreSq_le_sobolevNormQ`, `EpsilonLimitSetup.norm_regZeroMoment_sub_le` — convert the landed finite-moment Sobolev embedding into a pointwise Cauchy estimate.
- `EpsilonLimitSetup.regZeroMoment_pair_tendsto`, `EpsilonLimitSetup.regZeroMoment_tendsto`, `EpsilonLimitSetup.limitZeroMoment_ae_eq_limitMoment` — full-filter pointwise convergence and agreement with the canonical carrier representative almost everywhere.
- `regFieldDiffAmp_tendsto_zero`, `EpsilonLimitSetup.regFieldCoeff_pair_tendsto`, `EpsilonLimitSetup.regFieldCoeff_tendsto` — quantitative cross-scale field convergence.
- `EpsilonLimitSetup.Jeps_fixedProfile_tendsto`, `EpsilonLimitSetup.fieldCoeff_fixedProfile_tendsto_bare` — the regularizer tends to the identity on each fixed licensed profile.
- `regFieldDiffAmp_tendsto_left_zero`, `EpsilonLimitSetup.norm_fieldCoeff_sub_bare_le`, `regFieldDiffAmp_zero_left_tendsto`, `EpsilonLimitSetup.fieldCoeff_sub_bare_tendsto_zero` — boundary-scale control identifying the regularized and bare fields.
- `EpsilonLimitSetup.bareFieldCoeff_tendsto_limitFieldCoeff`, `EpsilonLimitSetup.bareFieldCoeff_tendsto_limitZeroMoment`, `EpsilonLimitSetup.limitFieldCoeff_eq_bare` — the limiting field is exactly the bare field of the pointwise zeroth-moment representative.

## Mathematical role

Bridges the `L2` carrier to evaluation at the moving trace `eta = t k`, then proves item 31 without
subsequences or a new trace hypothesis.

## Downstream users

The nonlinear equation passage and final finite-moment solution.

## Deferred tasks

None.
