---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/HorizonEnergy.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonEnergy
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - energy
  - horizon
---

# Horizon energy identity

## Main theorems

- `unregOn_energy_hasDerivAt_of_envelopes` — energy identity on the open horizon from separate envelopes and a uniform flat RHS bound, with no further moment loss.

## Compatibility notes

Source implementation pending Lean validation. Pair licenses and the integrable majorant are
constructed. The flat RHS bound remains explicit for the flat-bound assembler to supply;
the theorem adds no assumed energy identity. Final assembly is tracked by
`MATH-P15a-uniqueness-assembly`.
