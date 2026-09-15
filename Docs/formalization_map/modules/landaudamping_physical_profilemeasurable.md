---
module_path: LandauDamping/Physical/ProfileMeasurable.lean
import_path: LandauDamping.Physical.ProfileMeasurable
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - uniqueness
  - physical-side
  - free-transport
---

# The profile and its time derivative are jointly measurable

## Main theorems

- `profileIntegrand`, `profileIntegrand_def` — the integrand whose position-velocity integral is
  `Limit.physMomentCoeff` of the profile.
- `profileIntegrandDeriv`, `profileIntegrandDeriv_def` — the same at the profile's time
  derivative.
- `PhysicalCompetitor.continuousOn_profileIntegrand_shift` — the integrand, shifted forward in
  time by `a`, is continuous on the horizon strip as long as the shifted right endpoint stays
  inside `[0, T)`.
- `PhysicalCompetitor.aestronglyMeasurable_profileIntegrand_shift` — its a.e.-measurable form
  against the product measure.
- `PhysicalCompetitor.aestronglyMeasurable_profileIntegrandDeriv` — the derivative is jointly
  measurable, being the limit of forward difference quotients.

## Mathematical role

Fubini on the time-position-velocity product asks for the integrand and its time derivative to be
**jointly** measurable, and the competitor supplies only `C^1` regularity on a half-open time
interval. This module converts the one into the other, through
`LandauDamping.aestronglyMeasurable_deriv_prod`.

The forward step is a parameter and not fixed because `cleanLD.tex` asserts `C^1` on the
**half-open** interval, so a difference quotient at a time near the right endpoint can leave the
region. Choosing the step from the horizon at the caller keeps every quotient inside it, and the
limit only ever sees the tail of the sequence anyway.

## Interval and regime

Every `d`, `K`, `L`, multi-index, lattice frequency and velocity frequency; `0 <= t0 <= t1 < T`
and a forward step `a >= 0` with `t1 + a < T`. No smallness, no Gevrey, no epsilon.

## Downstream users

`LandauDamping/Physical/ProfileIntegral.lean`.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
