---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalMoments.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalMoments
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - global-carrier
---

# Common-family representatives

## Main definitions

- `GlobalEpsilonLimitSetup.globalMomentRep` — representative at a covering integer horizon.
- `CommonScaleLimitFamily.globalMoment` — total representative selected from one common scale family.

## Main theorems

- `EpsilonLimitSetup.limitMomentRep_eq_of_same_regFamily` — equality of positive-scale families gives equality of their proof-free representatives.
- `GlobalEpsilonLimitSetup.globalMomentRep_eq` — restriction to any horizon of the common family.
- `CommonScaleLimitFamily.limitMomentRep_eq_on_overlap` — retained representatives agree because every horizon uses the same positive-scale family.
- `CommonScaleLimitFamily.globalMoment_eq_horizon` — the total representative restricts to every covering horizon on the retained range.

## Deferred tasks

The representative seam is now present. `MATH-R10-single-horizon` still requires constructing the
common family from the public licences and carrying its physical and uniform bound data globally.
