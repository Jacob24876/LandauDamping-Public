---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/HorizonContinuity.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonContinuity
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - energy
  - horizon
---

# Closed-horizon pair energy continuity

## Main definitions

- `polynomialSquareDom` — the integrable weighted-square majorant of a single envelope.

## Main theorems

- `polynomialSquareDom_nonneg`, `integrable_polynomialSquareDom`, `weighted_square_le_polynomialSquareDom` — sign, integrability and domination.
- `continuousOn_sqXlow_unregOn_diff` — pair energy continuity from the same separate envelopes used by cancellation, with no endpoint derivative or moment loss.

## Compatibility notes

Source implementation pending Lean validation. Final uniqueness assembly remains tracked by
`MATH-P15a-uniqueness-assembly`.
