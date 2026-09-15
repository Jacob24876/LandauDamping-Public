---
module_path: LandauDamping/Physical/ProfileL1.lean
import_path: LandauDamping.Physical.ProfileL1
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - velocity-moments
  - uniqueness
  - physical-side
  - free-transport
---

# `L^1` bounds on the bracket, constant bound before the profile

## Main theorems

- `norm_physMoment_fderiv_velocity_le` — the velocity half, pointwise: the weight reads past one
  velocity derivative at the cost of a lower moment.
- `physMoment_coordDerivX_eq` — the position half, pointwise, and it is an **identity**: a
  position derivative commutes with the velocity weight.
- `exists_bound_integral_physMoment_velocityDeriv` — the `L^1` bound on the velocity half.
- `exists_bound_integral_physMoment_dtBracket` — the `L^1` bound on the whole bracket, uniform on
  the horizon: the position half costs the extra factor `|t| <= T` and nothing else.

## Mathematical role

The FTC-Fubini route needs the `L^1` norm of the profile equation's right-hand side bounded
uniformly in time. That right-hand side is the field against the bracket of the profile and
against the equilibrium's velocity gradient, so what has to be bounded uniformly is the `L^1` norm
of one velocity derivative of a moment and of the whole bracket.

Both follow from the two `L^1` bounds of `LandauDamping/Physical/ClassL1Bounds.lean` and the
pointwise Leibniz identities already landed. Every constant depends on `d`, `K`, `L`, the
multi-index, the component and the horizon only -- never on the profile, which is what makes the
bound serve every time at once.

## Interval and regime

Every `d`, `K`, `L`, multi-index and component with `2 <= K`, degree at most `L` and the
Cauchy-Schwarz slack; every horizon `0 <= T` and every time in it. No smallness, no Gevrey, no
epsilon.

## Downstream users

`LandauDamping/Physical/ProfileDerivBound.lean`.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
