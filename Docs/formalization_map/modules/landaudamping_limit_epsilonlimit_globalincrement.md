---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalIncrement.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalIncrement
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: rem:P15-duhamel-standing
    declaration: GlobalEquationFamily.globalDuhamelIncrement
    status: partial
    divergence: >-
      The right-hand side is the mode-sum field envelope `Limit.streamFieldEnvelope` rather than
      the source's physical-space sup norm (the re-contraction of flag F5), and two analytic
      licences are carried rather than discharged: summability of the sigma-weighted density
      trace at the pointwise Gevrey radius, and integrability of the envelope on the window.
tags:
  - epsilon-limit
  - r10
  - global-horizon
  - duhamel
---

# `LandauDamping/Limit/EpsilonLimit/GlobalIncrement.lean`

## Main theorems

- `GlobalEquationFamily.globalDuhamelIncrement` -- the retained Duhamel increment of the global moment family, bounded by the time integral of the mode-sum field envelope of the global zeroth coefficient, at a constant chosen before the times and the horizon.

## Mathematical role

`Limit.EpsilonLimitEquationSetup.retained_increment_le_envelope` is flag F5's re-contracted
statement at a fixed horizon, and is character-for-character
`Limit.ScatteringData.duhamelIncrement` restricted to that horizon. Every forward time pair sits
inside the horizon `ceil t' + 1`, where the global carrier's objects are that horizon's own, so
the estimate transports with no horizon binder.

## Compatibility notes

The engine this module consumes lives in `Limit/RetainedIncrement/`, a subtree that did not
compile until this packet repaired it (`HYG-R10-retainedincrement-does-not-build`); before that
repair no route to `ScatteringData.duhamelIncrement` existed in a built environment.

## Deferred tasks

The two carried licences are `Limit.ScatteringData.hstream` and its integrated form. Neither
follows from the landed epsilon-limit Gevrey bound, whose radius is the horizon-uniform
`lam P T` rather than the pointwise `lam P tau`; deriving them needs the retained energy bound
plus the velocity-moment trace embedding. Tracked by `MATH-R10-global-scatteringdata`.
