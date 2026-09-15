---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/HorizonUniqueness.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonUniqueness
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - uniqueness
  - horizon
---

# Closed-horizon uniqueness assembler

## Main theorems

- `unregOn_uniqueness_of_envelopes` — derives the pair licenses, energy identity, quadratic estimate and endpoint conclusion from two horizon classes, separate single-solution envelopes, a common equilibrium and common initial coefficients.

## Compatibility notes

Source implementation pending Lean validation. The theorem introduces no Gevrey hypothesis on a
competitor and compares solutions for the same potential and equilibrium.
