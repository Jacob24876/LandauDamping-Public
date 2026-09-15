---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/HorizonPairing.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonPairing
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - uniqueness
  - horizon
---

# Horizon pairing inequality

## Main theorems

- `unregOn_lin_pairing_le_of_full_data` — the existing four-group pairing inequality on the horizon carrier.

## Compatibility notes

Source implementation pending Lean validation. Full naming and measurability are explicit
internal arguments supplied by canonical moment completion, which changes no retained
coefficient. They are not additional public class hypotheses. The transfer and final assembly
remain tracked by `MATH-P15a-uniqueness-assembly`.
