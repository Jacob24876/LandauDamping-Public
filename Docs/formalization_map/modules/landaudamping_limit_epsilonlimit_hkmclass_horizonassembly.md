---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/HorizonAssembly.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonAssembly
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - uniqueness
  - horizon
---

# Original-class uniqueness bridge

## Main theorems

- `unreg_uniqueness_on_of_classes` — restricts two members of the advertised global class to the horizon and retained moment range, derives their polynomial envelopes from class data, and applies the closed-horizon uniqueness assembler.

## Compatibility notes

Source implementation pending Lean validation. Restriction preserves the full advertised
competitor class; no regularity or Gevrey premise is added to either competitor.
