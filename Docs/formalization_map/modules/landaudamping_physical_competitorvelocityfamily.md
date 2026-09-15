---
module_path: LandauDamping/Physical/CompetitorVelocityFamily.lean
import_path: LandauDamping.Physical.CompetitorVelocityFamily
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - velocity-moments
  - uniqueness
  - physical-side
---

# The competitor's family names its own velocity moments — `hvel`

## Main theorems

- `integrable_physMoment_pair_of_memPhysHkEll` — the two integrability facts one velocity-frequency
  derivative of a moment needs, read off the class at the cost of one extra order.
- `coordDerivX_physCompetitorFamily` — **the one-step naming equation**: one frequency derivative
  of the competitor's family is `i` times the family at the shifted multi-index.
- `isVelocityMomentFamilyOn_physCompetitorFamily` — **the item** (blueprint 19.29, the `hvel`
  field of `Limit.UnregProfileSolutionOn`).

## Mathematical role

Differentiating `Limit.physCoeff` in the velocity frequency brings down `-i v_j`, so the
multi-index derivative of the zeroth coefficient is `(-i)` to the degree times the corresponding
moment. The naming identity wants `+i` to the degree, and the gap is closed by the alternating
sign `Limit.physCompetitorFamily` already carries.

Those two signs were fixed independently — the family's by
`MATH-R10-competitor-coefficient-convention`'s closure, which chose to absorb it competitor-side
rather than edit `Limit.physMomentCoeff`, and this one by the transform — and they agree. That
agreement is the content of this module.

The fold from one-step equations to the multi-index identity is **not redone**:
`Limit.iteratedCoordDerivX_of_step` was written for the epsilon-limit family, which is
differentiable exactly as far as its retained moment budget reaches; a physical competitor is in
the same situation for the same reason, so it is reused verbatim, with no `ContDiff` at infinity
and no Clairaut.

## Interval and regime

Every `d`, `K`, `L`, retained range `n` and lattice mode with `n + 1 <= L` and the Cauchy-Schwarz
slack `d < 2(L - (n+1))`; the class member in `H^K_L`. The extra order — `n + 1` rather than `n` —
is what one velocity-frequency derivative of the top retained moment costs. No smallness, no
Gevrey, no epsilon.

## Downstream users

Blueprint item 19.32 (the `hvel` field of `Limit.UnregProfileSolutionOn`).

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
