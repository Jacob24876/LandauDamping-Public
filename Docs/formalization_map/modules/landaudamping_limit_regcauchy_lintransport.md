---
module_path: LandauDamping/Limit/RegCauchy/LinTransport.lean
import_path: LandauDamping.Limit.RegCauchy.LinTransport
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - cauchy
  - regularizer
  - transport
---

# Regularized linear transport helpers

## Main definitions
- `regMomentConst`, `regTransportTop`, `regTransportRemainder` — the finite velocity-Leibniz price and the exact top/remainder transport split.

## Main theorems
- `regTransport_eq_top_add_remainder`, `xlowNorm_regTransportTop_le`,
  `xlowNorm_regTransportRemainder_le` — the exact transport decomposition and epsilon-uniform
  bounds for its zero- and nonzero-Gaussian-derivative pieces.

## Mathematical role
Isolates the analytic transport bookkeeping used by the public regularized linear pairing estimate.

## Downstream users
`LandauDamping.Limit.RegCauchy.Lin`.

## Compatibility notes
The nonzero Gaussian-symbol derivatives gain the Sobolev order spent by `dtMul`; the zero derivative is kept separate for exact cancellation.

## Deferred tasks
None.

## Main transport declarations

- `sobolevNormQ_dtMul_le`, `sepsMomentRem`, `sepsMoment_eq_Seps_add_rem`, `sobolevNormQ_sepsMomentRem_le_gain_one`, `xlowNorm_sepsMomentRem_le_gain_one`, `regMomentConst_nonneg`, `regLinConst`, `regLinConst_nonneg`, `regTransport_scalar_bound`, `xlowNorm_regTransportRemainder_le` — derivative loss, nonzero moment remainder, constants, and quantitative transport control.
