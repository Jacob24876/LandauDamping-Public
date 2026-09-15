---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/HorizonPairingTransfer.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonPairingTransfer
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - uniqueness
  - horizon
---

# Pairing estimate without extra algebraic hypotheses

## Main theorems

- `dtMoment_congr_retained`, `unregDiffRhs_congr_retained`, `xlowNorm_congr_retained` — equation and norm invariance under retained-coefficient equality.
- `unregOn_lin_pairing_le` — the pairing inequality from horizon classes and separate single-solution envelopes, without full naming or measurability premises.

## Compatibility notes

Source implementation pending Lean validation. Canonical completion supplies the old algebraic
interfaces and is eliminated from the final conclusion using exact retained-range equality.
No extra public regularity premise is introduced. Final assembly remains tracked by
`MATH-P15a-uniqueness-assembly`.
