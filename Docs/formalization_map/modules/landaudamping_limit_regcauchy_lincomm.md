---
module_path: LandauDamping/Limit/RegCauchy/LinComm.lean
import_path: LandauDamping.Limit.RegCauchy.LinComm
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - cauchy
  - commutator
  - regularizer
alignment:
  - label: lem:P00-Smap
    declaration: sobolevNormQ_sepsMoment_le_GammaConst
    status: proved
    source: p00-reg-vp-gwp
  - label: prop:P15-cauchy
    declaration: re_coeffPairing_shearDot_dtMul_Seps_eq_comm
    status: proved
---

# Regularized linear commutator helpers

## Main definitions
None.

## Main helper theorem

- `sobolevMulCoeff_Seps_comm` — the Sobolev multiplier commutes with the heat symbol.

## Main theorems
- `sobolevNormQ_sepsMoment_le_GammaConst` — collapses the exact Gaussian moment Leibniz sum to
  the source's `GammaConst` at the total multi-index degree.
- `re_coeffPairing_shearDot_dtMul_Seps_eq_comm` — slides the real outer heat multiplier across the
  coefficient pairing and invokes the exact commutator cancellation on `Seps ε g`.
- `xlowNorm_shearDot_le_of_field_bounds`, `commCoeff_bound_at_reg_background` — the summed field
  product estimate and its regularized-background commutator specialization.

## Mathematical role
Provides the exact zero-Gaussian-derivative cancellation and quantitative field estimates used by
`reg_lin_pairing_le`.

## Downstream users
`LandauDamping.Limit.RegCauchy.LinTransport` and `LandauDamping.Limit.RegCauchy.Lin`.

## Compatibility notes
The pre-existing name `sobolevNormQ_sepsMoment_le` is retained for the sharper uncollapsed bound;
the source-shaped corollary therefore uses the suffix `_GammaConst`.

## Deferred tasks
None.
