---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/HorizonOverlap.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonOverlap
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - uniqueness
  - epsilon-limit
  - horizon
---

# Overlap uniqueness for finite-horizon limits

## Main theorems

- `EpsilonLimitEquationSetup.limitCoeff_eq_on_overlap` — places two independently constructed
  limits in the low-order horizon class directly from their Schwartz equilibrium, restricts both
  to the minimum horizon, enlarges their class and envelope constants to common maxima, and applies
  closed-horizon uniqueness to identify the zeroth coefficient. Fibre continuity upgrades the
  product-measure equality to equality of the chosen zeroth representatives. The weak moment naming
  theorem then identifies every retained canonical `L²` moment almost everywhere on the overlap.

## Compatibility notes

Source implementation pending Lean validation. The theorem uses
`momentTraceOrder d = d / 2 + 1`; the public bound `d + 4 ≤ floor P.m` supplies its complete
membership budget. It assumes equality of the potential and class parameters and equality of the
regularized initial coefficients with one supplied initial datum; pointwise convergence derives
the canonical low-order initial equality used by uniqueness. It does not assume a shared family,
reference competitor, energy identity, pairing licence, or common envelope.
