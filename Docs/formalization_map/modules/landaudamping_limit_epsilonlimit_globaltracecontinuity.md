---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalTraceContinuity.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalTraceContinuity
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - global-horizon
  - continuity-equation
---

# `LandauDamping/Limit/EpsilonLimit/GlobalTraceContinuity.lean`

## Main theorems

- `EpsilonLimitEquationSetup.continuousOn_limitCoeffRep_prod_closed` — joint continuity of the limiting zeroth coefficient on the closed horizon and all velocity frequencies.
- `EpsilonLimitEquationSetup.continuousOn_bareTrace_closed` — closed-horizon continuity along the moving density-trace curve.
- `GlobalEquationFamily.continuousOn_globalTrace` — continuity of the assembled global density trace on `[0,∞)`.

## Mathematical role

The fixed-horizon time Lipschitz estimate is extended from the open interval to its closure, using
closed-horizon continuity at each fixed frequency. Joint continuity then composes with the moving
frequency `t k`. Horizon agreement transfers the result to the global family.

## Deferred tasks

None.
