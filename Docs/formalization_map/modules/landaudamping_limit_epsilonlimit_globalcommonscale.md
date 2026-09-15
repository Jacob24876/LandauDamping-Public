---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalCommonScale.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalCommonScale
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - global-carrier
---

# One scale family across finite horizons

## Main definitions

- `CommonScaleLimitFamily` — coherent finite-horizon limits built from one regularized family.
- `CommonScaleLimitFamily.toGlobalEpsilonLimitSetup` — forgets the shared-family witnesses while preserving low-norm coherence.

## Deferred tasks

Construction from the public licences is the next final-assembly obligation.  The structure does
not assume pointwise representative coherence; `GlobalMoments.lean` derives it from the common
positive-scale family.
