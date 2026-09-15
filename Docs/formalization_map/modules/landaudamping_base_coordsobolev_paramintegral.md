---
module_path: LandauDamping/Base/CoordSobolev/ParamIntegral.lean
import_path: LandauDamping.Base.CoordSobolev.ParamIntegral
namespace: CoordSobolev
dependency_layer: FunctionSpaces
status: production
source: infrastructure
tags:
  - infrastructure
  - coord-sobolev
  - frechet-derivative
  - smoothness
  - parametric-integral
  - p20b
---

# `LandauDamping/Base/CoordSobolev/ParamIntegral.lean`

**Keystone 2 of P20b, part 1.** `ContDiff ℝ ∞` of a parametric interval integral, from all-order
derivative bounds on the integrand that are uniform in the time and in the parameter.

## Why this file exists

`FrechetFromCoord.lean`'s `contDiff_tsum_of_iteratedCoordDerivX_le` is the tool for the **limit** of
a Picard iteration: it routes smoothness through the telescoping *series*, because Mathlib has no
"uniform limit of smooth functions is smooth" theorem. But `contDiff_tsum` needs `ContDiff ℝ ∞` of
every **summand**, and the summands of a Duhamel telescope are differences of parametric integrals.

Mathlib stops one floor below that. `Mathlib/Analysis/Calculus/ParametricIntegral.lean` and
`ParametricIntervalIntegral.lean` conclude `HasFDerivAt` and nothing above it; there is **no**
`contDiff_integral` anywhere in Mathlib, and none in either repository (searched 2026-08-23 — the
only nearby statements are `MeasureTheory.contDiffOn_convolution_right_with_param`, specific to
convolution, and the `continuous_parametric_*` family, which stops at continuity).

So the hierarchy needs *two* keystones, not one, and this is the second.

## The mechanism

`contDiff_infty` reduces `ContDiff ℝ ∞` to every finite order, and the finite orders are a plain
induction on the order. At `n + 1`, `contDiff_succ_iff_hasFDerivAt` asks for a candidate derivative
that is `ContDiff ℝ n`; the candidate is the integral of `fderiv ℝ (F s)`, its `HasFDerivAt` property
is the interchange, and its smoothness is the **inductive hypothesis at the target `E →L[ℝ] G`**,
with the derivative bounds re-indexed by `norm_iteratedFDeriv_fderiv`.

That the induction changes the target is the whole reason item 1 has to be generalized away from the
landed `ℂ`-valued `Limit.hasFDerivAt_intervalIntegral_of_uniform_deriv_bound`, and it is also the
reason the statement carries a single universe (see below).

A **constant-in-time** dominator is admissible at each order because the interval of integration is
finite — the same observation that makes the landed order-`0` interchange work off an envelope class.

## Main theorems

- `hasFDerivAt_intervalIntegral_of_uniform_deriv_bound'` — the interchange, at general normed spaces
  `E` and `G`: an integrand differentiable in the parameter at every time of `Ι t0 t`, with a
  derivative bounded uniformly in the time and the parameter, has
  `∂_x ∫_{t0}^t F(s,x) ds = ∫_{t0}^t ∂_x F(s,x) ds`. Proof body transcribed verbatim from the landed
  `Limit.` version; both Mathlib inputs
  (`hasFDerivAt_integral_of_dominated_loc_of_lip_interval`,
  `Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le`) are already general in the spaces and in the
  base point.
- `contDiff_intervalIntegral_of_iteratedFDeriv_bound` — **keystone 2.** `ContDiff ℝ ∞` of
  `x ↦ ∫_{t0}^t F(s,x) ds` from (i) `ContDiff ℝ ∞ (F s)` on the interval, (ii) continuity in the
  *time* of every `iteratedFDeriv ℝ n (F s) x` at each frozen `x`, and (iii) a bound `B n` on
  `‖iteratedFDeriv ℝ n (F s) x‖` uniform in `s ∈ [[t0, t]]` and in `x`.

## Private scaffolding lemmas

- `continuousOn_of_iteratedFDeriv_zero` — the order-`0` extraction: continuity in the time of the
  integrand itself, read off the order-`0` slot of the continuity package through
  `iteratedFDeriv_zero_eq_comp` and the linear isometry `continuousMultilinearCurryFin0`.
- `continuousOn_iteratedFDeriv_fderiv` — the continuity package transported to `fderiv`, one order
  up, across the linear isometry of `iteratedFDeriv_succ_eq_comp_right`
  (`continuousMultilinearCurryRightEquiv'`).
- `continuousOn_fderiv_of_iteratedFDeriv_one` — the order-`1` extraction, i.e. the order-`0` one
  applied to `fderiv`'s own package.
- `hasFDerivAt_intervalIntegral_of_package` — item 1 fed by keystone 2's hypothesis package. Used at
  both ends of the induction: it supplies the base case's differentiability (hence continuity) and
  the step's `HasFDerivAt`.
- `contDiff_nat_intervalIntegral` — the finite-order induction, with the statement quantified over
  the target so that the step may apply it at `E →L[ℝ] G`.

## Compatibility notes

- **Namespace.** Top-level `CoordSobolev`, no `namespace LandauDamping` wrapper — matching
  `FrechetFromCoord.lean` and `WordDeriv.lean`.
- ⚠ **Single universe, disclosed.** `contDiff_intervalIntegral_of_iteratedFDeriv_bound` and its
  private induction are stated at `{E G : Type u}` rather than at two independent universes. The
  induction step instantiates the statement at `G' := E →L[ℝ] G`, which lives in `Type (max u v)`;
  with independent universes the induction is not expressible. Every call site is `Type 0`, so the
  restriction is invisible in use. No source statement is involved (this module carries no source
  `label:`), so no fidelity verdict changes.
- Item 1 keeps two independent universes — it needs no induction — and is therefore the maximally
  general form, which is the one that should be promoted.
- `[CompleteSpace G]` is needed for the Bochner integral to exist and is carried by both theorems.
- The landed `Limit.hasFDerivAt_intervalIntegral_of_uniform_deriv_bound` is **left untouched**; this
  module does not re-derive it as an instance (the blueprint marks that cleanup optional).

## Promotion

Register entry `PROM-P20b-param-integral`: both theorems are general-purpose and belong in
`AnalysisBase`.

⚠ Item 1 **overlaps `PROM-P20b-analysis-atoms`**, which already carries the landed `Limit.` version
it generalizes. The two are the *same* promotion and must move together; do not file item 1
separately.

## Downstream users

`LandauDamping/Base/CoordSobolev/ParamIntegralCoord.lean` (part 2), and through it the graded Picard
iteration of `Limit/Existence/`.

## Deferred tasks

`PROM-P20b-param-integral`, `PROM-P20b-analysis-atoms`.
