---
module_path: LandauDamping/Limit/EpsilonLimit/MomentClosure.lean
import_path: LandauDamping.Limit.EpsilonLimit.MomentClosure
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - moments
alignment:
  - label: thm:P15-limit
    declaration: EpsilonLimitSetup.limitCurve_isClosedVelocityMomentFamily
    status: partial
    divergence: "The finite velocity-moment identities are retained in the norm-closed Sobolev sense on the completed carrier. No uncontrolled all-moment hierarchy or pointwise derivative of an arbitrary L2 representative is asserted."
---

# Closed finite velocity-moment hierarchy

## Main definitions

- `NamedRetainedXlow`, `IsClosedVelocityMomentFamily` — the classical retained moment families and their closure in the complete low-Sobolev carrier.

## Main theorems

- `isClosedVelocityMomentFamily_of_classical` — every classically named retained family belongs to the closure.
- `EpsilonLimitSetup.limitCurve_isClosedVelocityMomentFamily` — the canonical epsilon limit inherits that closed relation.

## Mathematical role

States exactly the finite moment identity that survives strong convergence without selecting
uncontrolled top-order pointwise derivatives.

## Downstream users

The finite-moment final solution object.

## Deferred tasks

None.
