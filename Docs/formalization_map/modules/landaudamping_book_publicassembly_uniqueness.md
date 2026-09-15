---
module_path: LandauDamping/Book/PublicAssembly/Uniqueness.lean
import_path: LandauDamping.Book.PublicAssembly.Uniqueness
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - public-api
  - uniqueness
---

# Public same-data uniqueness

## Main theorems

- `EpsilonLimitEquationSetup.unique_against_unregClass` — compares the constructed epsilon limit with an arbitrary member of the advertised global class for the same potential, equilibrium and initial coefficients, and concludes later-time coefficient equality on the retained range.

## Compatibility notes

Source implementation pending Lean validation. The competitor retains the original class; Gevrey
bounds appear only inside the proof of limit membership.
