---
module_path: LandauDamping/Limit/EpsilonLimit/JointRegularity/SpaceDeriv.lean
import_path: LandauDamping.Limit.EpsilonLimit.JointRegularity.SpaceDeriv
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - classical-reconstruction
  - fourier-inversion
  - derivative
  - regularity
---

# The reconstruction is `C¹` in `(x, v)` jointly, with the derivative continuous in `(t, x, v)`

## Main definitions

- `profileIntegrandFDeriv` — **the joint `(z,v)`-derivative of the inversion's integrand**, by Leibniz: the velocity multiplier `iη` on the velocity slot plus the differentiated lattice series on the position slot.
- `derivBound` — the `(z,v)`-free majorant of that derivative: the `n = 1` and `n = 0` velocity moments of the Gevrey profile, with the two lattice constants.
- `profileReconstructionFDeriv` — **the joint `(x,v)`-derivative of the reconstruction**: the inversion of the differentiated integrand, with the same `(2π)^{-d}` normalization.

## Main theorems

- `integrable_derivBound` — the majorant is integrable, being a sum of the two landed Gevrey velocity moments.
- `HasMixedGevreyDecay.hasFDerivAt_profileIntegrand` — the integrand is differentiable in `(z,v)` jointly, with the Leibniz derivative.
- `HasMixedGevreyDecay.norm_profileIntegrandFDeriv_le` — the differentiated integrand obeys the `(z,v)`-free majorant.
- `HasMixedGevreyDecay.continuous_profileIntegrandFDeriv_freq`, `HasMixedGevreyDecay.integrable_profileIntegrand` — the measurability and integrability inputs of the parametric-integral theorem, in the operator-norm space `(X d × ℝ^d) →L[ℝ] ℂ`.
- `HasMixedGevreyDecay.hasFDerivAt_profileReconstruction` — **the reconstruction has a genuine joint Fréchet derivative in the position and the velocity**, by `hasFDerivAt_integral_of_dominated_of_fderiv_le`.
- `HasMixedGevreyDecay.continuous_profileReconstructionFDeriv` — that derivative is continuous in `(x,v)` at a frozen time.
- `HasMixedGevreyDecay.contDiff_one_profileReconstruction` — **`F(t,·,·) ∈ C¹(T^d × ℝ^d)` jointly**, through `contDiff_one_iff_fderiv`.
- `continuousOn_profileReconstructionFDeriv_prod` — **the space derivative is continuous in `(t,x,v)` simultaneously**, by dominated convergence in the operator-norm space against the same majorant.

## Mathematical role

Stage 2d of `_formalization/r8_classical_reconstruction.blueprint.md`, and the part of blueprint
Checkpoint 2 that does not pass through `∂_t`.

Stage 1 proved `F(t,x,·)` smooth and `F(t,·,v)` continuous, each with the other space variable
frozen. Neither says anything about the pair — a function can be `C^∞` along every line through a
point and fail to be differentiable there — and the blueprint is explicit that the joint statement
is new argument work. This module produces the genuine joint Fréchet derivative in `(x,v)` as one
parametric-integral statement, and then shows it continuous in all three variables, which is what
"`C¹` in the space variables, locally uniformly in the time" means.

The mechanism is entirely the two frequency multipliers of `ProfileDeriv.lean` assembled by
Leibniz, plus two dominated-convergence steps against a majorant free of the space variables. No
new estimate and no new hypothesis: everything runs on the `HasMixedGevreyDecay` data Stage 1
already discharges at the landed `ε`-limit, plus the horizon-uniform pair of
`JointRegularity/Uniform.lean` for the statements that quantify over the time.

## Downstream users

`JointRegularity.lean`, which instantiates all of it at the landed `ε`-limit; Stages 3–4 of R8 will
need `∇_x F` and `∇_v F` for the physical PDE.

## Compatibility notes

**The time derivative is deliberately absent from *this* module.** `∂_t F` differentiates under
the same sum and integral in `t`, which needs a pointwise decay bound on `∂_t â₀ = unregProfileRhs`;
that bound is `JointRegularity/RhsDecay.lean` and the differentiation is
`JointRegularity/TimeDeriv.lean`, which redoes the two interchanges of this module in the *single*
variable `(t,x,v)` rather than composing them slot by slot — separate differentiability in `t` and
in `(x,v)` would not give joint `C¹`. The uniform-convergence route never substituted for the
estimate, and still does not.

**The derivative is a Bochner integral of continuous-linear-map-valued data.** `(X d × ℝ^d) →L[ℝ] ℂ`
is complete because `ℂ` is, and the integrand's strong measurability comes from its continuity in
the frequency together with the second countability of `ℝ^d`; nothing exotic is used.

**`derivBound` is not sharp and is not meant to be.** It discards the operator norms of the two
projections against `1` and the character against `1`; all that matters is that it is free of
`(z,v)` and integrable.

## Deferred tasks

None. The `∂_t` direction, formerly `MATH-R8-time-derivative-decay`, is
`JointRegularity/RhsDecay.lean` through `JointRegularity/TimeContinuity.lean`.
