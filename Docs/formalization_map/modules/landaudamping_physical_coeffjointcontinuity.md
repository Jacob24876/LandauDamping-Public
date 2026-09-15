---
module_path: LandauDamping/Physical/CoeffJointContinuity.lean
import_path: LandauDamping.Physical.CoeffJointContinuity
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - uniqueness
  - physical-side
  - electric-field
---

# The competitor's coefficient is jointly continuous in time and velocity frequency

## Main theorems

- `PhysicalCompetitor.continuousOn_physCompetitorFamily_prod` — joint continuity on the open
  horizon times all of velocity-frequency space.
- `PhysicalCompetitor.continuousOn_bareTrace_time` — the on-line trace, at the moving point where
  the field reads it.
- `PhysicalCompetitor.continuousOn_bareFieldCoeff_time` — the field coefficient built from it.
- `PhysicalCompetitor.continuousOn_physCompetitorFamily_shift` — the shifted evaluation the
  internal-mode sum performs.

## Mathematical role

The profile equation's right-hand side evaluates the coefficient field at **moving** points, so
continuity in time of that right-hand side needs *joint* continuity of the coefficient — exactly
the obstruction `MATH-R8-time-derivative-decay` records on the constructed side. It is resolved
here the same way it was resolved there: a modulus in time uniform in the frequency, plus
continuity in the frequency at each frozen time, is joint continuity.

Both halves are now available at a physical competitor. The modulus is the Lipschitz bound the
integral representation bought, whose constant is bound before the frequency; the continuity in
the frequency is the landed `Limit.continuous_physMomentCoeff_fibre`. The elementary two-term
estimate that combines them is the landed `Limit.continuousOn_uncurry_of_lipschitz`, stated there
at a general metric second factor precisely so that it could be reused.

## Interval and regime

Every `d`, `K`, `L`, multi-index with `2 <= K`, the class floors, degree at most `L` and the
Cauchy-Schwarz slack; the open horizon in time, all of velocity-frequency space, every lattice
mode. No smallness, no Gevrey, no epsilon.

## Downstream users

`LandauDamping/Physical/PsiContinuity.lean`.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
