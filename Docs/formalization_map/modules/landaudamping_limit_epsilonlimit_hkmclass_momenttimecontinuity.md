---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/MomentTimeContinuity.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.MomentTimeContinuity
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - epsilon-limit
  - continuity
  - horizon
---

# Time continuity of retained limiting moments

## Main theorems

- `EpsilonLimitSetup.tendstoUniformlyOn_regMoment_time` — uniform convergence in time on the full closed horizon.
- `EpsilonLimitSetup.continuousOn_limitMomentRep_time` — continuity of every retained limiting moment, including both endpoints.
- `EpsilonLimitSetup.continuousOn_sq_sobolevNormQ_limitMomentRep` — squared Sobolev-norm continuity by dominated convergence at the same retained-moment budget.

## Mathematical role

The existing uniform Cauchy estimate applies with time as its index set. Each regularized moment
is continuous by its equation, so the limit is continuous without using endpoint derivatives of
the limit and without spending an extra moment. Budget: `|beta|+q<=floor P.m`, `d<2*q`.

## Compatibility notes

Source implementation only; Lean validation is deferred by user request. The coefficient and
single-moment field-energy continuity are both supplied. Pair-difference and finite-sum energy
continuity still need assembly under `MATH-R9-limit-class-membership`.
