---
module_path: LandauDamping/Physical/ProfileDerivBound.lean
import_path: LandauDamping.Physical.ProfileDerivBound
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - uniqueness
  - physical-side
  - electric-field
  - free-transport
---

# The profile's time derivative is `L^1` uniformly on the horizon

## Main theorems

- `PhysicalCompetitor.integrable_physMoment_dsProfile` — the velocity moment of the profile's time
  derivative is jointly integrable.
- `PhysicalCompetitor.exists_bound_integral_dsProfile` — **the estimate the FTC-Fubini route is
  for**: one constant dominating the `L^1` norm of that moment at every time of the open horizon.

## Mathematical role

`MATH-R10-time-derivative-route` records that blueprint item 19.25's approved route asked for a
pointwise dominating function uniform in the time parameter, and that no such function exists.
What does exist, and what Fubini actually needs, is a single `L^1` bound valid at every time.

This module assembles it from three uniform inputs that are each landed: the field bounded
uniformly on the horizon, the bracket's `L^1` norm against the class norm with the constant bound
before the profile, and the class norm of the profile bounded uniformly on the horizon -- the last
being where the source's continuity-in-time hypothesis is spent. The equilibrium's own velocity
gradient contributes a fourth term, with the class norm of the Schwartz equilibrium in place of
the profile's: a constant, not a function of time.

## Interval and regime

Every `d`, `K`, `L`, multi-index with `2 <= K`, the class floors `5d + 6 <= K`, `2d + 4 <= L`,
degree at most `L` and the Cauchy-Schwarz slack; every horizon `0 <= T` and every time in the open
horizon. The kernel hypothesis is `cleanLD.tex`'s own decay bound. No smallness, no Gevrey, no
epsilon.

## Downstream users

`LandauDamping/Physical/ProfileIntegral.lean`; blueprint items 19.25 and 19.30.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
