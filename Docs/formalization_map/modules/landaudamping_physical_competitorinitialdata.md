---
module_path: LandauDamping/Physical/CompetitorInitialData.lean
import_path: LandauDamping.Physical.CompetitorInitialData
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
source: cleanld
tags:
  - uniqueness
  - physical-side
---

# Item 20.3 — the source's "with this initial datum" hypothesis, made physical

## Main theorems

- `eq_of_isVelocityMomentFamilyOn_of_zero_eq` — a velocity-moment family is determined by its
  zeroth member on the range where the naming identity holds.
- `physProfile_zero_eq_profileReconstruction` — the competitor's profile at time zero is the
  epsilon-limit's reconstruction, rescaled by `ν_d⁻¹`.
- `PhysicalCompetitor.limitCoeffRep_zero_eq` — the `α = 0` coefficient identity.
- `PhysicalCompetitor.initial_coefficients_eq_of_physical_eq` — **item 20.3**, at every retained
  multi-index.

## Mathematical role

`Limit.EpsilonLimitEquationSetup.unique_against_unregClassOn_reduced` asks its two coefficient
families to agree at time zero as `Limit.MixedCoeffField`s. A physical competitor knows only that
the two *functions* agree there. This module converts the second into the first, which is what
makes the source's "with this initial datum" hypothesis physical rather than coefficient-level.

**Item 19.10's `hsyn` hypothesis is paid for by the competitor, not deferred.** The reconstruction
identity transports the competitor's own fibre integrability
(`Limit.integrable_fibre_of_memPhysHkEll`, at every position) to the constructed side, so
`MATH-R8-velocity-integrability` is not invoked here.

The higher multi-indices cost no analysis: both sides satisfy `Limit.IsVelocityMomentFamilyOn`, and
a velocity-moment family is determined by its zeroth member.

## Interval and regime

Every `d`, `K`, `L` at the class floors, every `T ≥ 0`, every `D.T ≥ 0`, every `q` with
`d < 2q ≤ 2⌊P.m⌋`; time zero only — the competitor's horizon and the setup's are unrelated.

## Downstream users

`LandauDamping/Book/PublicAssembly/PhysicalUniquenessOn.lean` (item 20.4).

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
