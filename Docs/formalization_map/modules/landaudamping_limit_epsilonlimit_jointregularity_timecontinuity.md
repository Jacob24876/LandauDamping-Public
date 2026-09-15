---
module_path: LandauDamping/Limit/EpsilonLimit/JointRegularity/TimeContinuity.lean
import_path: LandauDamping.Limit.EpsilonLimit.JointRegularity.TimeContinuity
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

# Joint continuity in `(t, η)`, and `F ∈ C¹(t, x, v)`

## Main theorems

- `continuousOn_uncurry_of_lipschitz` — **a modulus in the first variable uniform in the second, plus continuity in the second, is joint continuity.** The two-term estimate, at a general metric second factor and normed target.
- `limitRhsConst_nonneg` — the right-hand side's amplitude is nonnegative.
- `EpsilonLimitEquationSetup.norm_limitCoeffRep_sub_le` — **`t ↦ â₀(t,k,η)` is Lipschitz on `(0,T)` with a constant free of `k` and `η`**: the mean value inequality against the new bound. This is the `η`-uniform `t`-modulus the register entry says does not exist.
- `EpsilonLimitEquationSetup.continuousOn_limitCoeffRep_prod` — **`(t,η) ↦ â₀(t,k,η)` is jointly continuous** on `(0,T) × ℝ^d`, the property `PointwiseEquation.lean` records as unavailable.
- `EpsilonLimitEquationSetup.continuousOn_limitCoeffRep_shift`, `EpsilonLimitEquationSetup.continuousOn_bareTrace_time` — the coefficient field at the shear's two **moving** evaluation points `(k-ℓ, η-tℓ)` and `(ℓ, tℓ)`, continuous in the time.
- `EpsilonLimitEquationSetup.continuousOn_bareFieldCoeff_time` — the bare field coefficient is continuous in the time.
- `EpsilonLimitEquationSetup.continuousOn_shearDot_gradVCoeff_time`, `EpsilonLimitEquationSetup.continuousOn_shearDot_dtMul_time` — the background and quadratic terms are continuous in the time; the second by uniform convergence of the internal-mode series against the `t`-free majorant of `RhsDecay.lean`.
- `EpsilonLimitEquationSetup.continuousOn_rhsFamily_time` — **the profile equation's right-hand side is continuous in the time**, the second shortfall of `MATH-R8-time-derivative-decay`.
- `continuousOn_latticeProfileProdFDeriv` — the `(t,z)`-differentiated lattice series is continuous in `(t,z)`.
- `continuousOn_reconstructionProdFDeriv` — **the joint derivative of the reconstruction is continuous in `(t,x,v)`**, by dominated convergence against the same `timeDerivBound`.
- `EpsilonLimitEquationSetup.continuousOn_classicalReconstructionProdFDeriv` — that statement at the landed `ε`-limit.
- `EpsilonLimitEquationSetup.contDiffAt_one_classicalReconstruction_prod` — **blueprint Checkpoint 2 in full: `F ∈ C¹` in `(t,x,v)` jointly**, at every interior horizon time, with no hypothesis beyond the setup.
- `EpsilonLimitEquationSetup.contDiffOn_one_classicalReconstruction_prod` — the `ContDiffOn` form on the open horizon slab.

## Mathematical role

The register entry `MATH-R8-time-derivative-decay` names **two** shortfalls with one root. The
first — no size bound on `∂_t â₀` — is closed by `RhsDecay.lean`/`RhsLimit.lean`. This module closes
the second, exactly as the entry predicted it would have to be closed: "a modulus in `t` uniform in
`η` is again a bound on `∂_t â₀`".

It is. The horizon-uniform `‖unregProfileRhs …‖ ≤ C′` makes `t ↦ â₀(t,k,η)` Lipschitz with a
constant independent of `η` (mean value inequality on the convex `(0,T)`), and Lipschitz-in-`t`
uniformly in `η` together with continuity in `η` at each frozen `t` — which `RegClass` already
supplies — is joint continuity. That in turn gives continuity in `t` of the right-hand side at its
two *moving* evaluation points, hence continuity of the joint derivative of the reconstruction,
hence `ContDiffAt ℝ 1`.

## Downstream users

Stages 3–4 of R8 (the density/field identification and the everywhere physical PDE), which need
`F ∈ C¹_{t,x,v}` in the source's own sense. Nothing consumes it yet.

## Compatibility notes

**The interval is the open horizon `(0,T)`** — the same restriction as `TimeDeriv.lean`, and for
the same reason: the modulus comes from the equation, which lives there.

**`continuousOn_uncurry_of_lipschitz` is not Landau-damping-specific** and is a promotion candidate
for `AnalysisBase`; it is kept here for now because it has exactly one consumer.

**Target type is still `ℂ`.** `C¹` here is `ContDiffAt ℝ 1` of a `ℂ`-valued function of `(t,x,v)`;
the source's classical-solution definition is about a **real** function, which is
`MATH-R8-reconstruction-real-valued` and is untouched.

## Deferred tasks

- `MATH-R8-reconstruction-real-valued` — inherited from Stage 1, untouched here.
