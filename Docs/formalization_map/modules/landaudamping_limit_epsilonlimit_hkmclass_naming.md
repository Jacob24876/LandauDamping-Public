---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/Naming.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.Naming
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - epsilon-limit
  - velocity-moments
  - uniform-convergence
  - uniqueness
---

# The velocity-moment naming identity at the epsilon limit

## Main definitions

- `EpsilonLimitSetup.limitMomentFDeriv` — the candidate Fréchet derivative of the limiting `β`-th fibre, assembled coordinatewise from the limiting `(β + e_i)`-th moments.
- `EpsilonLimitSetup.regMomentFDeriv` — the same expression at a regularized profile, where it **is** the Fréchet derivative.

## Main theorems

- `EpsilonLimitSetup.hasFDerivAt_regMoment` — the regularized fibre has that coordinatewise derivative, at every retained `β` with one order of headroom.
- `smulRight_proj_sub` — rank-one operators on the sup-normed carrier subtract in their scalar slot.
- `norm_sum_smulRight_proj_le` — a rank-one sum is bounded by `d` times the largest scalar slot.
- `EpsilonLimitSetup.tendstoUniformlyOn_regMomentFDeriv` — the assembled derivatives converge **uniformly on all of `X d`**.
- `EpsilonLimitSetup.hasFDerivAt_limitMomentRep` — hence the limiting fibre is Fréchet differentiable, with the coordinatewise derivative.
- `EpsilonLimitSetup.differentiable_limitMomentRep` — the `hdiff` slot of `Limit.iteratedCoordDerivX_of_step`.
- `EpsilonLimitSetup.coordDerivX_limitMomentRep` — one coordinate derivative of a limiting moment is the next limiting moment.
- `EpsilonLimitSetup.isVelocityMomentFamilyOn_limitMomentRep` — **the naming identity `∂_η^γ â_0 = i^{|γ|} â_γ` for the epsilon-limit family**, at every order `m` with `m + 1 + q ≤ ⌊P.m⌋` and `d < 2q`.

## Mathematical role

This is the statement four previous R9 attempts identified as the single missing fact, and that
register entry `MATH-R9-sobolev-trace-obstruction`'s trigger names verbatim: *"the finite
`η`-derivative naming identities `∂_η^α a_0 = i^{|α|} a_α` … land for the epsilon-limit family at
some order `q > d/2`."* It is also the first of the four facts `MATH-R9-order-zero-gronwall` records
as unavailable at the limit.

The mechanism is a uniform-convergence-of-derivatives argument, and it introduces **no new
estimate**. `HkmClass/MomentRep.lean` supplies, for every retained `β`, a pointwise limit whose
convergence is uniform in the velocity frequency on all of `ℝ^d`, because the scalar majorant of the
Sobolev sup trace depends on the two regularization scales alone. Each regularized fibre is smooth,
and its Fréchet derivative in the position-space chart is, coordinate by coordinate,
`i·a^ε_{β+e_i}` (`Limit.coordDerivX_moment`). Those `d` coordinate families converge uniformly too,
so `hasFDerivAt_of_tendstoUniformlyOnFilter` transfers the derivative. Evaluating at the `i`-th
coordinate direction gives the one-step equations, and `Limit.iteratedCoordDerivX_of_step`
(`HkmClass/Fold.lean`) turns those into the full identity without Clairaut — which is essential,
since the limiting fibre is differentiable only as far as the budget reaches.

## What is deliberately absent

Anything dynamical. This module says only that the limiting retained moments *name* the velocity
derivatives of the limiting zeroth moment. It says nothing about their time evolution, and in
particular is neither the closed per-moment equation that R4
(`MATH-P15E-nonlinear-graph-identification`, closed as superseded) was about, nor a substitute for
it. The register already separates the two: `hvel`-shaped kinematic naming versus `heqn`-shaped
dynamics.

## Interval and regime

Every horizon time `t ∈ [0,T]`, every lattice mode, every velocity frequency. The two arithmetic
side conditions are the trace order `d < 2q` and the budget `m + 1 + q ≤ ⌊P.m⌋`; both are conditions
on the **parameters**, not on the solution, and neither strengthens any hypothesis of the
Gevrey-existence workflow (R2/R3/R6/R7/R8).

## Downstream users

`HkmClass/Uniqueness.lean`. More importantly, it is the input the still-open class-membership work
needs (`MATH-R9-limit-class-membership`): with the naming identity in hand,
`FieldTrace.fiber_sup_le_moment_sum_on` and hence the field bound
`Limit.bareFieldCoeff_l1_le_xlowNorm` become applicable to the **limit** family and to differences
of limit families, which is what every prior R9 route needed and none had.

## Compatibility notes

- ⚠ `CoordSobolev.fderiv_eq_sum_coordDerivX` and `CoordSobolev.norm_projSmulRight_le` were `private`
  in `Base/CoordSobolev/ParamIntegralCoord.lean` and are made public by this packet. No statement
  changed; the reason is recorded on both declarations and on that module's page.
- The uniform-limit lemma used is `hasFDerivAt_of_tendstoUniformlyOnFilter`, **not**
  `hasFDerivAt_of_tendstoUniformlyOn`: the latter demands `HasFDerivAt` at *every* index, and the
  regularized profiles carry their class data only at strictly positive scales. The filter form
  takes the hypothesis eventually, which is exactly the available shape.
