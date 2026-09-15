---
module_path: LandauDamping/Limit/EpsilonLimit/Family.lean
import_path: LandauDamping.Limit.EpsilonLimit.Family
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
tags:
  - epsilon-limit
  - moments
---

# Retained limit-moment family

## Main definitions

- `EpsilonLimitSetup.limitMoment`, `EpsilonLimitSetup.limitMomentReal` — canonical measurable representatives on the retained moment range, totalized by zero outside that range and time horizon.

## Main theorems

- `EpsilonLimitSetup.limitMoment_of_mem`, `EpsilonLimitSetup.limitMomentReal_of_mem` — simplify the two totalizations on their controlled domains.
- `EpsilonLimitSetup.limitMoment_aestronglyMeasurable`, `EpsilonLimitSetup.limitMoment_weightedCoeffSq_ne_top` — measurability and finite Sobolev mass.
- `EpsilonLimitSetup.regMomentLp_tendsto` — coordinatewise strong weighted-`L2` convergence.

## Mathematical role

Turns the complete finite-product carrier into the finite coefficient family controlled by the
epsilon-limit estimates.

## Downstream users

Moment closure, bounds, field convergence, and equation passage.

## Deferred tasks

None.
