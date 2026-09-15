---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/HorizonRhs.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonRhs
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - uniqueness
  - horizon
---

# Horizon equation energy finiteness

## Main theorems

- `unregOnDiffRhs_meas_fin` — retained-range measurability and energy finiteness of the difference equation's right-hand side.

## Mathematical role

Ports the existing sheared product estimates to `UnregClassOn`. Both the selected moment
and every lower moment are explicitly inside the retained range.

## Compatibility notes

Source implementation pending Lean validation. The three shear summability hypotheses are
explicit and remain to be discharged in the horizon license assembly; this is not a closed
uniqueness theorem. Remaining work is tracked by `MATH-P15a-uniqueness-assembly`.
