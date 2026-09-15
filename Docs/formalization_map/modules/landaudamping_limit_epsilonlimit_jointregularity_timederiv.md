---
module_path: LandauDamping/Limit/EpsilonLimit/JointRegularity/TimeDeriv.lean
import_path: LandauDamping.Limit.EpsilonLimit.JointRegularity.TimeDeriv
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - classical-reconstruction
  - epsilon-limit
  - derivative
  - fourier-inversion
---

# The classical reconstruction is Fréchet differentiable in `(t, x, v)` jointly

## Main definitions

- `timeSpaceProj`, `velProj` — the `(time, position)` and velocity projections of `ℝ × T^d × ℝ^d`, as continuous linear maps.
- `latticeProdTermFDeriv` — the `(t,z)`-derivative of one term of the lattice series: the time slot differentiates the coefficient (to the equation's right-hand side) and the position slot the character (pulling down `ik`).
- `latticeProdTermBound` — its `(t,z)`-free majorant, `latticeTermFDerivBound + latticeTermBound`.
- `latticeProfileProdFDeriv` — the `(t,z)`-derivative of the lattice series, as the `tsum` of the differentiated terms.
- `latticeProdFDerivConst` — the total mass of that majorant.
- `profileIntegrandProdFDeriv` — the joint `(t,x,v)`-derivative of the inversion's integrand.
- `timeDerivBound` — its `(t,x,v)`-free majorant: `SpaceDeriv.lean`'s `derivBound` plus one more copy of the zeroth velocity moment.
- `reconstructionProdFDeriv` — the joint derivative of the reconstruction, as the inversion of the differentiated integrand.
- `EpsilonLimitEquationSetup.coeffFamily`, `EpsilonLimitEquationSetup.rhsFamily` — the `ε`-limit's coefficient family and its time derivative, as time-indexed fields.
- `EpsilonLimitEquationSetup.jointConst`, `EpsilonLimitEquationSetup.jointRate` — their common Gevrey pair.
- `EpsilonLimitEquationSetup.classicalReconstructionProdFDeriv` — the joint derivative at the landed `ε`-limit.

## Main theorems

- `HasMixedGevreyDecay.mono` — the decay class is monotone in the amplitude and antitone in the rate; what puts `â₀` and `∂_t â₀` at one common pair.
- `timeSpaceProj_apply`, `velProj_apply`, `norm_timeSpaceProj_le`, `norm_velProj_le` — the projections' values and their operator norms `≤ 1`.
- `summable_latticeProdTermBound`, `norm_latticeProdTermFDeriv_le` — the joint majorant is summable and dominates the differentiated term uniformly in `(t,z,η)`.
- `hasFDerivAt_latticeProfile_prod` — **the lattice series is differentiable in `(t,z)` jointly**, by `hasFDerivAt_tsum_of_isPreconnected` on the open preconnected `S × T^d`. No splitting of the series into a time part and a position part is ever performed.
- `norm_latticeProdTermFDeriv_le_jbr`, `norm_latticeProfileProdFDeriv_le` — the differentiated series inherits the velocity-frequency decay, with the two lattice constants added.
- `continuous_latticeProfileProdFDeriv_freq` — it is continuous in the velocity frequency.
- `integrable_timeDerivBound` — the joint majorant is integrable.
- `hasFDerivAt_profileIntegrand_prod`, `norm_profileIntegrandProdFDeriv_le`, `continuous_profileIntegrandProdFDeriv_freq` — the integrand is jointly differentiable, obeys the majorant, and is continuous in `η`.
- `hasFDerivAt_reconstruction_prod` — **blueprint Checkpoint 2's differentiability, at abstract data**: differentiation under the velocity integral in the single variable `(t,x,v)`.
- `EpsilonLimitEquationSetup.jointRate_pos`, `EpsilonLimitEquationSetup.hasMixedGevreyDecay_coeffFamily`, `EpsilonLimitEquationSetup.hasMixedGevreyDecay_rhsFamily` — the two fields at the common pair.
- `EpsilonLimitEquationSetup.hasFDerivAt_classicalReconstruction_prod` — **`F` is Fréchet differentiable in `(t,x,v)` jointly** at every interior horizon time, with no hypothesis beyond the setup.
- `EpsilonLimitEquationSetup.hasDerivAt_classicalReconstruction_time` — **the `∂_t` slot explicitly**, read off the joint derivative along the line `r ↦ (r,x,v)`.
- `EpsilonLimitEquationSetup.differentiableAt_classicalReconstruction_time`, `EpsilonLimitEquationSetup.differentiableOn_classicalReconstruction_prod` — the `DifferentiableAt`/`DifferentiableOn` forms.

## Mathematical role

Stage 2h of `_formalization/r8_classical_reconstruction.blueprint.md`, and the point of
`_formalization/r8_time_deriv_decay.blueprint.md`. With `RhsClass.lean`'s bound in hand, `∂_t â₀`
lies in the *same* joint Gevrey decay class as `â₀`, so the two interchanges Checkpoint 2 needs run
against majorants of exactly the shape Stage 1 already produces.

The construction is carried out in the single variable `p = (t,x,v)` throughout, because separate
differentiability in `t` and in `(x,v)` would **not** give `C¹_{t,x,v}`: a function can have every
partial derivative at a point and fail to be differentiable there. The lattice series is
differentiated jointly in `(t,z)` by `hasFDerivAt_tsum_of_isPreconnected` on the open preconnected
`(0,T) × T^d` — the time slot paid for by `latticeTermBound` through the equation and its new
bound, the position slot by `latticeTermFDerivBound` through `ik` — and the velocity integral by
`hasFDerivAt_integral_of_dominated_of_fderiv_le` on the same open set.

## Downstream users

`JointRegularity/TimeContinuity.lean`, which adds continuity of this derivative and so upgrades the
statement to `ContDiffAt ℝ 1`.

## Compatibility notes

**The interval is the open horizon `(0,T)`, and that is inherited, not chosen.**
`EpsilonLimitEquationSetup.hasDerivAt_limitCoeffRep` is a two-sided derivative statement available
only there, because `limitCoeffRep` is totalized by zero off the horizon (see
`PointwiseEquation.lean`'s "The interval, disclosed"). The global assembly of `Main.lean` puts every
positive time strictly inside a later horizon, so the endpoint `T` is not a real restriction; `t=0`
is.

**One rate for two fields.** `â₀(t)` and `∂_t â₀(t)` arrive with different Gevrey pairs, so
`HasMixedGevreyDecay.mono` puts both at `(max C C′, min λ λ′)` before any majorant is written.
Weakening is free: every use is an upper bound.

**Target type is still `ℂ`** — `MATH-R8-reconstruction-real-valued` is untouched.

## Deferred tasks

- `MATH-R8-reconstruction-real-valued` — inherited from Stage 1, untouched here.
