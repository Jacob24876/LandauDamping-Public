---
module_path: LandauDamping/Physical/PureDeriv.lean
import_path: LandauDamping.Physical.PureDeriv
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - calculus
  - sobolev
  - uniqueness
  - physical-side
---

# Pure directional derivatives against the iterated Fréchet derivative

## Main definitions

- `dirDerivIter` — the `m`-th derivative of a scalar function in one fixed direction, as a function
  of the base point: `iteratedFDeriv ℝ m W p (fun _ => y)`. Introduced because the *fibrewise*
  iterates `Limit.iteratedPositionDeriv` and `Limit.iteratedVelocityDeriv` say nothing about joint
  regularity, and joint measurability is what every integrability statement on `Q_d × ℝ^d` needs.

## Main theorems

- `norm_applyCLM_le` — the evaluation map `L ↦ L v` has operator norm at most `‖v‖`.
- `norm_iteratedFDeriv_coordDerivX_le`, `norm_iterate_coordDerivX_le` — one position derivative
  costs one order of the Fréchet derivative, and `m` of them cost `m`, on a single variable.
- `norm_iteratedFDeriv_velocityStepDeriv_le`, `contDiff_velocityStepDeriv`, `norm_iterate_velocityStepDeriv_le`
  — the velocity twins: one derivative costs one order, one derivative costs one order of
  smoothness, and `m` of them cost `m`.
- `norm_iteratedFDeriv_positionFibre_le`, `norm_iteratedFDeriv_velocityFibre_le` — a fibre's
  iterated derivative is dominated by the joint one. The fibre map `x ↦ (x, v)` is affine, so this
  is `ContinuousLinearMap.iteratedFDeriv_comp_right` for the linear part and
  `iteratedFDeriv_comp_add_right` for the translation.
- `norm_iteratedPositionDeriv_le`, `norm_iteratedVelocityDeriv_le` — **the two bounds the size
  estimates spend**: a pure one-directional derivative of a joint function is bounded by that
  function's iterated Fréchet derivative of the same order.
- `dirDerivIter_zero`, `dirDerivIter_succ`, `continuous_dirDerivIter` — each step of `dirDerivIter`
  is one directional derivative (`iteratedFDeriv_succ_apply_left` plus
  `fderiv_continuousMultilinear_apply_const_apply`), and the whole thing is jointly continuous.
- `fderiv_fibre_apply`, `fderiv_fibre_apply'` — the directional derivative of a fibre is the joint
  one against the injected direction.
- `iteratedPositionDeriv_eq_dirDerivIter`, `iteratedVelocityDeriv_eq_dirDerivIter` — **the
  fibrewise iterate IS the joint directional derivative**, along `(e_j, 0)` and `(0, e_j)`
  respectively.
- `continuous_iteratedPositionDeriv`, `continuous_iteratedVelocityDeriv` — and hence the fibrewise
  iterates are **jointly** continuous, which is what makes them measurable on the product measure.
  The fibrewise definition alone says nothing about the other variable, so this is not cosmetic:
  every integrability statement about a pure derivative goes through it.

## Mathematical role

`Limit.MemPhysHkEll`'s analytic content is stated through `iteratedFDeriv ℝ j (physMoment α u)`,
while every multiplier identity of the coefficient layer is stated through pure one-directional
derivatives. This module is the bridge, and every size estimate of the physical uniqueness argument
passes through it.

**Why not the landed bridge.** `CoordSobolev.norm_iteratedCoordDerivX_le_norm_iteratedFDeriv` is
the same statement for a general multi-index, but it hypothesises `ContDiff ℝ ∞`. A physical
competitor is `C^K` for a finite `K`, so that hypothesis is unavailable here. At a *pure* index the
finite-order route is in fact shorter: `norm_iteratedFDeriv_clm_apply_const` plus
`norm_iteratedFDeriv_fderiv`, iterated.

## Interval and regime

Every `d`, every order `m`, every direction, every point. The hypotheses are exactly `ContDiff ℝ m`
of the function being differentiated — no periodicity, no integrability, no decay.

## Downstream users

`LandauDamping/Physical/ClassPositionDeriv.lean` (the `L²`/`L¹` transfer from the class) and
through it the lattice envelope and the competitor's electric field.

## Compatibility notes

- `dirDerivIter` is **not** `CoordSobolev.dirDeriv`: that one is a single derivative in a
  direction, this one is the `m`-fold iterate, and the two would collide as short names in the
  index gate.
- The smoothness order lives in `WithTop ℕ∞`; `ContDiff.differentiable` there takes `n ≠ 0`, not
  `1 ≤ n`.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
- **Promotion.** `dirDerivIter` and everything about it is generic multivariable calculus over an
  arbitrary normed space and would sit in `AnalysisBase`; it travels with `PROM-R10-phys-hkell`.
