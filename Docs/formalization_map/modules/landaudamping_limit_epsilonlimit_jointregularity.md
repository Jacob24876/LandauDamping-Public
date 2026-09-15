---
module_path: LandauDamping/Limit/EpsilonLimit/JointRegularity.lean
import_path: LandauDamping.Limit.EpsilonLimit.JointRegularity
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - classical-reconstruction
  - epsilon-limit
  - regularity
  - derivative
---

# Joint regularity of the classical reconstruction, at the landed `ε`-limit

## Main theorems

- `EpsilonLimitSetup.continuousOn_classicalReconstruction` — **`F` is continuous in `(t,x,v)` simultaneously** on `[0,T] × T^d × ℝ^d`. Unconditional.
- `EpsilonLimitSetup.continuousOn_classicalReconstruction_time` — its `t`-section: `F(·,x,v)` is continuous on the horizon. This is the statement `MATH-R8-reconstruction-time-continuity` names.
- `EpsilonLimitSetup.hasFDerivAt_classicalReconstruction` — **`F(t,·,·)` has a genuine joint Fréchet derivative in `(x,v)`** at every horizon time.
- `EpsilonLimitSetup.contDiff_one_classicalReconstruction` — **`F(t,·,·) ∈ C¹(T^d × ℝ^d)`**, jointly in the two space variables.
- `EpsilonLimitSetup.continuousOn_classicalReconstructionFDeriv` — that derivative is continuous in `(t,x,v)` simultaneously.

## Mathematical role

Stage 2 of `_formalization/r8_classical_reconstruction.blueprint.md` — the packet's genuinely new
content — instantiated at the landed `α = 0` representative, with **no hypothesis beyond the
`EpsilonLimitSetup`**.

Stage 1 built `F` and proved it separately `C^∞` in `v` and separately continuous in `x`, at a
frozen time, and deliberately claimed nothing joint. Everything here is joint. The time direction
became available because `JointRegularity/Uniform.lean` replaced Stage 1's per-time Gevrey pair by
a single horizon-wide one; the space directions are the two Fourier multipliers of
`JointRegularity/ProfileDeriv.lean` assembled and integrated in
`JointRegularity/SpaceDeriv.lean`.

## Downstream users

Stages 3–4 of R8 (the density/field identification and the everywhere physical PDE) will need
`∇_x F` and `∇_v F` and the joint continuity. Nothing consumes it yet.

## Compatibility notes

**Blueprint Checkpoint 2 is met, but its `∂_t` half is not in this file.** When this module first
landed, the `∂_t` slot was a genuine obstruction recorded as `MATH-R8-time-derivative-decay`, and
the diagnosis was exact: what was missing was *one estimate*.

Differentiating `F(t,x,v) = (2π)^{-d}∫(∑_k â₀(t,k,η)e_k(x))e^{i⟪η,v⟫}dη` in `t` means
differentiating under both the lattice sum and the velocity integral, and each step needs a
majorant for `∂_t â₀` that is summable in `k` and integrable in `η`, locally uniformly in `t`. What
was landed about `∂_t â₀` was `EpsilonLimitSetup.hasDerivAt_limitCoeffRep` — the pointwise equation
`∂_t â₀ = unregProfileRhs W f⁰ t â₀ 0` at each fixed `(k,η)` — and **no size bound on its
right-hand side**; the landed bounds on those terms
(`Limit/CauchyRepair/Product.lean`'s `sobolevWeight_mul_enorm_shearDot_le` and siblings) are `L²`,
Sobolev-weighted and in `ℝ≥0∞`, none of them pointwise.
`Limit/EpsilonLimit/JointRegularity/RhsDecay.lean` supplies exactly that missing bound and
`RhsClass.lean`/`RhsLimit.lean` package and discharge it, after which
`JointRegularity/TimeDeriv.lean` runs the two interchanges in the single variable `(t,x,v)`.

The uniform-convergence route that carried P15e's Stage D′ never substituted for the estimate:
`hasDerivAt_of_tendstoUniformlyOn` converts a *uniform limit of derivatives* into a derivative of
the limit, and producing those derivatives for the truncated reconstructions already requires
differentiating the `ε`-regularized inversion under its own integral — the same majorant, one scale
earlier.

The entry's *second* shortfall had the same root and is closed the same way. Continuity of `∂_t F`
needs continuity of `t ↦ unregProfileRhs(t,k,η)`, whose terms evaluate `â₀` at the *moving* points
`(ℓ,tℓ)` and `(k−ℓ,η−tℓ)` — i.e. it needs the **joint** continuity of `(t,η) ↦ â₀(t,k,η)`, which
`Limit/EpsilonLimit/PointwiseEquation.lean` records as unavailable because "a modulus in `t` uniform
in `η` is again a bound on `∂_t â₀`". It is: `JointRegularity/TimeContinuity.lean` gets that modulus
from the new bound by the mean value inequality and runs the standard two-term argument.

**The `∂_t` statements live on the open horizon `(0,T)`**, one interval narrower than the `C⁰` and
`(x,v)`-`C¹` statements of this file, because `hasDerivAt_limitCoeffRep` is available only there.

**Everything of Checkpoint 2 that does not pass through `∂_t` is established here**, in the joint
form the blueprint demands — and the joint `C⁰_{t,x,v}` statement is strictly stronger than the
three separate continuity statements of Checkpoint 1 together.

**Target type is still `ℂ`.** Reality of the reconstruction is `MATH-R8-reconstruction-real-valued`
and is untouched by this stage.

## Deferred tasks

- `MATH-R8-reconstruction-real-valued` — inherited from Stage 1, untouched here.

(`MATH-R8-time-derivative-decay` is **closed**: `JointRegularity/RhsDecay.lean` through
`JointRegularity/TimeContinuity.lean`.)
