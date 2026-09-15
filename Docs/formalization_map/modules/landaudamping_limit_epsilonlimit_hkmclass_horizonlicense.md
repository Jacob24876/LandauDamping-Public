---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/HorizonLicense.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonLicense
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - uniqueness
  - horizon
---

# Horizon pair licenses

## Main definitions

- `UnregDiffLicenseOn` — the existing pair licenses on the horizon carrier.

## Main theorems

- `UnregClassOn.summable_bareFieldCoeff`, `UnregClassOn.summable_bareFieldCoeff_diff` — field lattice summability from class data.
- `HasPolynomialEnvelopeOn.sub` — difference envelope with the sum of uniform constants.
- `unregDiffLicenseOn_of_envelopes` — all pair licenses from separate solution envelopes without a second trace or further moment loss.

## Compatibility notes

Source implementation pending Lean validation. Single-solution envelopes are explicit here;
membership and comparison assemblers must derive them for both competitors. This is an internal
consumer, not a replacement advertised class. Final assembly remains tracked by
`MATH-P15a-uniqueness-assembly`.
