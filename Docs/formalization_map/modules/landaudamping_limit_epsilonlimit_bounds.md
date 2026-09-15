---
module_path: LandauDamping/Limit/EpsilonLimit/Bounds.lean
import_path: LandauDamping.Limit.EpsilonLimit.Bounds
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - bounds
alignment:
  - label: eq:P15-limit-bounds
    declaration: EpsilonLimitSetup.limit_Ener_le_card_mul
    status: partial
    divergence: "The Gevrey energy bound is inherited with a harmless finite retained-index cardinality factor. The density bound is inherited exactly; dissipation inheritance is recorded in the companion DissBounds module."
---

# Bounds inherited by the epsilon limit

## Main definitions

- `positiveScaleSeq`, `rhoMass`, `EpsilonLimitSetup.limitDensityCoeff`, `dissMass`, `coeffReweight` — a canonical positive scale sequence, the honest density and dissipation masses, the limiting streaming trace, and the carrier reweighting multiplier.

## Main theorems

- `eLpNorm_mul_le_of_tendsto_Lp` — lower semicontinuity for an arbitrary fixed measurable multiplier.
- `positiveScaleSeq_pos`, `positiveScaleSeq_tendsto`, `lintegral_le_of_tendsto_of_uniform_bound`, `lintegral_le_of_le_liminf_of_uniform_bound` — the positive endpoint sequence and reusable Fatou forms.
- `tsum_le_liminf_of_tendsto`, `Rho_eps_eq_sqrt_rhoMass_toReal`, `rhoMass_le_of_Rho_eps_le`, `rhoModeSum_le_liminf_of_tendsto`, `rhoMass_le_liminf_of_tendsto`, `EpsilonLimitSetup.regDensityCoeff_scaleSeq_tendsto`, `EpsilonLimitSetup.limit_rhoMass_le_liminf`, `EpsilonLimitSetup.limit_Rho_eps_le` — nested Fatou over modes and time, with explicit finiteness licences for the real-valued density norm.
- `Diss_eps_eq_sqrt_dissMass_toReal`, `dissMass_le_of_Diss_eps_le`, `dissMass_le_liminf_of_ae_le_liminf` — the honest dissipation mass and its outer time-Fatou layer.
- `coeffReweight_mul_limitCoord`, `EpsilonLimitSetup.limitMoment_eLpNorm_weighted_le` — identify the reweighted limit and inherit a target weighted norm.
- `gevreyNormB_eq_eLpNorm_toReal`, `EpsilonLimitSetup.limitMoment_gevreyNormB_le` — specialize the result to the Gevrey energy weight.
- `EpsilonLimitSetup.limit_enerFun_le_card_mul`, `EpsilonLimitSetup.limit_Ener_le_card_mul` — finite-moment energy inheritance at a fixed time and on the horizon.
- `limitXlowPoint_norm_le` — passes any scale-uniform closed-ball bound to the canonical limit.

## Mathematical role

Provides the automatic closed-norm inheritance and the Gevrey Fatou/lower-semicontinuity step.

## Downstream users

The final finite-moment solution assembly.

## Compatibility notes

This theorem introduces no compactness or additional analytic hypothesis.

## Deferred tasks

- `MATH-P15-duhamel-F5` — the time-continuity bridge is independent of this norm argument.
