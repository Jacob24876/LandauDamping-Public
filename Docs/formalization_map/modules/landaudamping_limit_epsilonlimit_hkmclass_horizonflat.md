---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/HorizonFlat.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonFlat
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - energy
  - horizon
---

# Horizon flat equation bound

## Main theorems

- `UnregClassOn.hside_zero`, `UnregClassOn.fieldSumConst_nonneg'` — field constant sign conditions from the class.
- `UnregClassOn.tsum_shearRowMass_le`, `UnregClassOn.tsum_shearRowMass_diff_le` — uniform field masses.
- `exists_flat_bound_unregOnDiffRhs` — uniform flat RHS bound from separate solution and equilibrium envelopes, with no further moment loss.

## Compatibility notes

Source implementation pending Lean validation. Every envelope is single-solution or equilibrium
data and must be derived by the membership/comparison assembler; no pair analytic license or
energy identity is assumed. Final assembly is tracked by `MATH-P15a-uniqueness-assembly`.
