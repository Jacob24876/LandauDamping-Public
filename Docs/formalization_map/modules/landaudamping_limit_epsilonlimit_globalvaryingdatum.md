---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalVaryingDatum.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalVaryingDatum
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
---

# `LandauDamping/Limit/EpsilonLimit/GlobalVaryingDatum.lean`

## Main theorems

- `EpsilonLimitSetup.limitMomentRep_zero_eq_source_of_tendsto` — pointwise convergence of one varying initial coefficient identifies its proof-free epsilon-limit representative at time zero.
- `exists_epsilonLimitEquationSetup_of_varyingDatum` — constructs the finite-horizon equation bundle at a varying datum converging in `xlowNorm`.
- `exists_globalEquationFamily_of_varyingDatum` — assembles every integer horizon from the same varying-datum scale family, preserving the kernel, equilibrium, class constant, horizon and family pinnings.
- `GlobalEquationFamily.globalMomentRep_zero_eq_source_of_tendsto` — transfers the pointwise initial source pin to the horizon-independent global representative.

## Mathematical role

The epsilon-limit compactness argument uses `xlowNorm` convergence only to obtain the initial
Cauchy net. The stronger pointwise initial trace is recorded separately and follows when the
source approximation supplies pointwise convergence. Every horizon uses the same scale family,
so the existing global coherence mechanism applies without a common exact initial datum.

## Interval and regime

The scale tends to zero through positive values. The global family uses horizons `T = n + 1`.
The `xlowNorm` hypotheses read only `multiIndexLeDeg d (Nat.floor P.m)`; the separate pointwise
pin may be applied on the paid source-approximation range.

## Deferred tasks

None. The physical source approximation is owned by its separate packet.
