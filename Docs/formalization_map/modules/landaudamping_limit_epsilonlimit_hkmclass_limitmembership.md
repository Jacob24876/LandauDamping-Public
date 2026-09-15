---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/LimitMembership.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.LimitMembership
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - uniqueness
  - epsilon-limit
---

# Uniform horizon membership of the epsilon limit

## Main definitions

- `limitHorizonClassBound` — one explicit size constant, uniform in horizon time and retained moment.

## Main theorems

- `limitHorizonClassBound_nonneg` — positivity data for the uniform class bound.
- `EpsilonLimitEquationSetup.exists_unregClassOn_limit` — packages the limiting moments as a horizon solution and class member, using the same-equilibrium reference only for equilibrium data and deriving all solution data and the polynomial envelope from the limit estimates.
- `EpsilonLimitEquationSetup.exists_unregClassOn_limit_of_schwartz` — packages the same limiting
  moments directly from the setup's own positive-scale class and its public Schwartz equilibrium;
  no reference unregularized solution or comparison class is used.

## Compatibility notes

Source implementation pending Lean validation. The moment range is the original public trace
budget, and the common size constant is bound outside all object quantifiers.  The direct Schwartz
variant enlarges that constant once by the actual equilibrium's initial `xmidNorm`; its polynomial
fibre finiteness and differentiability come from the analytic datum constructed from the supplied
Schwartz profile.
