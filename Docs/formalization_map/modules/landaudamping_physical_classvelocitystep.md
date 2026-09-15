---
module_path: LandauDamping/Physical/ClassVelocityStep.lean
import_path: LandauDamping.Physical.ClassVelocityStep
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - sobolev
  - velocity-moments
  - uniqueness
  - physical-side
---

# One velocity derivative of a class member

## Main definitions

- `coordPowSnd`, `coordProjSnd`, `coordProjSnd_apply`, `norm_coordProjSnd_le` — the coordinate
  power `q ↦ (q₂)_i^s` on the product, and the velocity coordinate projection as a continuous
  linear map with its defining identity and its norm bound `≤ 1` (which is where the `ℓ²` norm on
  the velocity factor and the sup norm on the product are both used).

## Main theorems

- `norm_fderiv_coordPowSnd_le` — `‖∂(v_i^s)‖ ≤ s|v_i|^{s−1}`.
- `norm_coordPow_mul_fderiv_physMoment_le` — **the `m = 1` velocity-moment commutator**:
  `|v_i|^s‖∂(v^α u)‖ ≤ ‖∂(v^{α+s e_i} u)‖ + s‖v^{α+(s−1)e_i} u‖`, the two-term product rule read
  backwards.
- `memLp_norm_fderiv_physMoment`, `memLp_velocityBracket_pow_mul_norm_fderiv` — the first
  derivative of a moment is in `L²`, and so is its `⟨v⟩^s` weighting, through the commutator.
- `integrable_norm_fderiv_physMoment` — the `L¹` bound, by Cauchy–Schwarz against `⟨v⟩^{-(L-|α|)}`.
- `ae_integrable_fderiv_velocityFibre` — **what the integration by parts reads**: for almost every
  position, the fibre `w ↦ v^α u(x,w)` has a velocity-integrable derivative.

## Mathematical role

`Limit.physCoeff_fderiv_velocity_ae` — the integration by parts the competitor's equation runs on —
asks for the fibre's derivative to be velocity-integrable at almost every position. The class
controls `iteratedFDeriv ℝ i (physMoment α u)`, so the pointwise half is
`Limit.norm_iteratedFDeriv_velocityFibre_le` at order `1`; what has to be supplied is the weighted
`L²` bound, and there the velocity weight does **not** commute with the derivative.

**At one derivative the commutator is free.** The Leibniz inversion is
`v_i^s·∂(v^α u) = ∂(v^{α+s e_i}u) − (v^α u)·∂(v_i^s)`, and `‖∂(v_i^s)‖ ≤ s|v_i|^{s−1}` makes the
remainder a moment one order lower — controlled by the same class, with no binomial bookkeeping.
The general-`m` version is not this cheap and is deferred
(`MATH-R10-velocity-moment-commutator`); `m = 1` is separable and is exactly what the equation
needs, which is why it is landed here and the general case is not.

## Interval and regime

Every `d`, `K`, `L`; `1 ≤ K` for the `L²` statements and `2 ≤ K` for the fibrewise one (the
derivative has to be continuous to be measurable), `|α| ≤ L`, and the slack `d < 2(L − |α|)` —
which in particular forces `|α| < L`, so one moment order is left over for the weight.

## Downstream users

Layer D's integration by parts: `Limit.physMomentCoeff_fderiv_velocity`
(`Physical/MomentDeriv.lean`) takes exactly this a.e. statement as its hypothesis `hint'`.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
- `MATH-R10-velocity-moment-commutator` — the general-`m` commutator, which the joint envelope and
  hence the class size fields still need.
