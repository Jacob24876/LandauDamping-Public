---
module_path: LandauDamping/Limit/EpsilonLimit/PhysicalPDE/Inversion.lean
import_path: LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Inversion
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - classical-reconstruction
  - fourier-inversion
  - epsilon-limit
  - density
---

# The two orders of the double inversion, Fourier inversion, and the density

## Main definitions

- `synthesisDilation` — the dilation `−2π` that undoes the repo convention's `(2π)⁻¹`.

## Main theorems

- `HasMixedGevreyDecay.integrable_fiber_zero`, `HasMixedGevreyDecay.integrable_fiber_fun`, `HasMixedGevreyDecay.integrable_fiber_velocityMode`, `HasMixedGevreyDecay.integral_norm_fiber` — the `n = 0` integrability of a single lattice fibre, in the shapes the interchanges consume.
- `HasMixedGevreyDecay.profileReconstruction_eq_tsum` — **the deferral `MATH-R8-inversion-order-bridge`, closed**: summing the lattice series inside the velocity integral and outside it give the same number. `integral_tsum_of_summable_integral_norm` against `summable_fiberMass`; the entry anticipated `ℝ≥0∞` bookkeeping, and the real-summability form of the interchange avoids it entirely.
- `EpsilonLimitSetup.classicalReconstruction_eq_tsum` — the same at the landed `ε`-limit, unconditionally.
- `synthesisDilation_ne_zero`, `velocitySynthesis_dilation`, `integrable_fourier_of_velocitySynthesis` — the dilation bridge between the repo synthesis and Mathlib's `𝓕`.
- `integral_velocitySynthesis_mul_conjMode` — **Fourier inversion in this repository's velocity convention**: `∫ (𝒮 g)(v)e^{−i⟪ξ,v⟫}dv = g(ξ)`. Mathlib's `Continuous.fourierInv_fourier_eq` through `velocitySynthesis_eq_fourier`, with the dilation Jacobian `(2π)^d` cancelling the synthesis normalization exactly — the consistency check of the `2π`-free convention against its own `(2π)^{-d}`.
- `fourierMode_sub_smul` — the position character at the characteristic point `x − t·v` factors as the character at `x` times the *conjugate* velocity character at the trace frequency `t·k`. This is P00's change of variables `z = x − tv`, on the Fourier side.
- `HasMixedGevreyDecay.continuous_velocitySynthesis_fiber` — each inverted fibre is continuous.
- `HasMixedGevreyDecay.integral_pullbackReconstruction` — **blueprint Stage 3, item 5**: `∫ h(t,x,v)dv = ∑_k â₀(t,k,t·k)e_k(x)`, i.e. the velocity integral of the reconstructed perturbation is `Limit.bareTrace`'s inverse Fourier series. **Conditional**: see Deferred tasks.

## Mathematical role

Stage 3 of `_formalization/r8_classical_reconstruction.blueprint.md`, item 5, plus the order bridge
as a value-add. The statement is about the reconstructed **perturbation**; the equilibrium adds a
`v`-integral that is constant in `x`, and such a constant lives at the mode `k = 0`, where
`Limit.bareFieldCoeff_zero` makes the field coefficient vanish — so no reading of `n₀` is needed
for the field, and `cleanLD.tex`'s `E_f = ∇W ∗ (ρ − n₀)` sees exactly `ρ_h`. The identification is P00's own derivation of `eq:P00-density`
(`ρ̂(t,k) = f̂_k(kt)`) read backwards: the free-transport change of variables turns the position
character at `x − t v` into the conjugate velocity character at `t k`, after which the `v`-integral
of each mode is Fourier inversion evaluated exactly on the characteristic line `η = t k`. That is
why `bareTrace b t k = b k (t·k)` — the *definition* the repository carries — is the density and
not merely a trace of one.

## Downstream users

Nothing yet consumes `integral_pullbackReconstruction`. `PhysicalPDE/Equation.lean` is independent
of this module: the everywhere PDE never integrates in the velocity.

## Compatibility notes

`Real.fourierChar`'s `Circle`-valued scalar action is used through `Real.fourierInv_eq` unchanged;
the only convention reconciliation is `velocitySynthesis_eq_fourier`, already landed in
`ClassicalReconstruction/Synthesis.lean`, so no second `2π` decision is taken here.

## Deferred tasks

**`integral_pullbackReconstruction` carries two hypotheses, and they are the same missing fact.**
`hsyn` and `hmass` say the inverted fibres are integrable in the velocity with summable masses —
i.e. that `F(t,x,·) ∈ L¹_v`, which is what makes `ρ` exist at all. This is **not** available from
the joint Gevrey decay of `â₀`: exponential decay in `η` gives smoothness in `v` and nothing else,
and decay in `v` is *regularity in `η`*, i.e. the retained velocity-moment hierarchy
`a_α = i^{|α|}∂_η^α a_0` at `|α| ≥ 1`. The `ε`-limit carries that hierarchy only as an `L²`
norm-closure (`Limit.IsClosedVelocityMomentFamily`), never pointwise, and
`Limit/EpsilonLimit/PointwiseRep.lean` records the `α = 0`-only scope as a locked decision.
Registered as `MATH-R8-velocity-integrability`.
