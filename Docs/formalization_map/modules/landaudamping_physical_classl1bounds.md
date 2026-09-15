---
module_path: LandauDamping/Physical/ClassL1Bounds.lean
import_path: LandauDamping.Physical.ClassL1Bounds
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - velocity-moments
  - uniqueness
  - physical-side
---

# `L¹` bounds on the derivatives of a moment, constant bound before the function

## Main theorems

- `velocityBracket_pow_mul_norm_fderiv_physMoment_le` — the pointwise weighted bound on one
  velocity derivative of a moment, extracted from the proof of
  `Limit.memLp_velocityBracket_pow_mul_norm_fderiv` so that the `L²` *bound* — and not only
  membership — can be read off it.
- `toReal_eLpNorm_fderiv_piece_le` — each velocity-derivative piece has `L²` norm at most
  `(1 + s)` times the class norm.
- `exists_bound_integral_norm_fderiv_physMoment` — **one velocity derivative**: the `L¹` norm of
  one derivative of a moment is at most a constant times the class norm.
- `physMoment_pi_single_iteratedPositionDeriv` — the velocity weight commutes through a pure
  position derivative, so the `d + 1` pieces are again position derivatives of neighbouring
  moments with no Leibniz remainder.
- `toReal_eLpNorm_iteratedPositionDeriv_physMoment_le` — a pure position derivative of a moment
  has `L²` norm at most the class norm.
- `velocityBracket_pow_mul_norm_iteratedPositionDeriv_le` — its pointwise weighted bound.
- `exists_bound_integral_iteratedPositionDeriv_physMoment` — **`m` position derivatives**: the
  same `L¹` statement in the position direction.

## Mathematical role

These are `Limit.exists_bound_integral_physMoment` one derivative up, in each of the two
directions, and they are what the FTC–Fubini route for the competitor's time derivative rests on:
that route needs the `L¹` norm of the profile's time derivative bounded **uniformly in time**, and
the only time-uniform quantity the physical class supplies is `Limit.physHkEllNorm` through the
competitor's `hcont`.

The velocity direction costs a commutator — the `m = 1` case
`Limit.norm_coordPow_mul_fderiv_physMoment_le`, which converts the velocity weight into a
neighbouring moment plus a lower-order remainder. The position direction does not: a position
derivative commutes with a velocity-only factor on the nose.

In both, the constant depends on `d`, `K`, `L` and the multi-index only — never on the function,
which is the whole point, since the same constant must serve every time of the horizon.

## Interval and regime

Every `d`, `K`, `L`; `1 ≤ K` in the velocity direction or `m ≤ K` in the position direction,
`|α| ≤ L`, and the Cauchy–Schwarz slack `d < 2(L − |α|)`. No smallness, no Gevrey, no `ε`.

## Downstream users

`LandauDamping/Physical/ProfileIntegral.lean`; blueprint items 19.25 and 19.30.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
