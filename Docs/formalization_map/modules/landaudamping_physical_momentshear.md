---
module_path: LandauDamping/Physical/MomentShear.lean
import_path: LandauDamping.Physical.MomentShear
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - fourier-analysis
  - free-transport
  - velocity-moments
  - uniqueness
  - physical-side
---

# Shear covariance at a velocity moment

## Main theorems

- `physMomentCoeff_shear` — `physMomentCoeff (w(· + t·)) α k η = physMomentCoeff w α k (η − t·k)`,
  with the four analytic hypotheses explicit.
- `physMomentCoeff_shear_of_memPhysHkEll` — the same for a member of the physical class, with every
  hypothesis discharged: continuity from `ContDiff`, and the two integrability statements from
  `Limit.integrable_physMoment_of_memPhysHkEll` at `u` and at its shear
  (`Limit.memPhysHkEll_shear`, blueprint item 19.16).

## Mathematical role

`Limit.physCoeff_shear` says the free-transport shear acts on the mixed analysis map by a
translation of the velocity frequency. At a velocity moment this costs nothing extra: the monomial
`v^α` does not move under the shear, so the moment of the sheared profile is the shear of the
moment.

**This is what replaces the position integration by parts.** The profile of a solution is
`g(z,v) = h(z + t·v, v)`; the bracket `𝒟ₜ = ∂_v − t∂_z` that `Limit.dtMoment` names is `∂_v` read
through that change of variables. Transporting to the unsheared variables first therefore leaves
only the *velocity* multiplier, whose hypotheses are fibrewise in position and are supplied by
`LandauDamping/Physical/ClassVelocityStep.lean`. Doing it the other way — position multiplier
`Limit.physCoeff_coordDerivX` — wants a dominating function uniform in position, which the physical
class does not give fibrewise (GATE U4-a).

## Interval and regime

Every `d`, every `t : ℝ` with no sign condition, every multi-index, mode and velocity frequency.
The class version asks `|α| ≤ L`, the Cauchy–Schwarz slack `d < 2(L − |α|)`, and `2π`-periodicity in
position. No decay, smallness or Gevrey hypothesis.

## Downstream users

Layer D's equation (blueprint items 19.26–19.28): the `Limit.dtMoment` identification is this
identity, the velocity integration by parts, and the sign `Limit.physCompetitorFamily` carries.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
