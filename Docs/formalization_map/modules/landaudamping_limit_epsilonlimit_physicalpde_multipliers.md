---
module_path: LandauDamping/Limit/EpsilonLimit/PhysicalPDE/Multipliers.lean
import_path: LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Multipliers
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - classical-reconstruction
  - gevrey
  - epsilon-limit
  - nonlinearity
---

# The two multiplicands of the profile equation are Gevrey

## Main definitions

- `dtMulConst` — the Gevrey amplitude of `dtMul t a j`: one bracket power at half the rate, times the horizon factor of the shear.
- `gradVGevreyConst` — the Gevrey amplitude of `gradVCoeff f⁰ 0 j`.

## Main theorems

- `dtMulConst_nonneg`, `gradVGevreyConst_nonneg` — the two named constants are nonnegative.
- `HasMixedGevreyDecay.dtMul` — **the streaming multiplier is Gevrey**, at half the rate: the shear estimate `‖η − tk‖ ≤ (1+T)⟨k,η⟩` followed by the one-power absorption `⟨k,η⟩e^{−λ⟨k,η⟩^s} ≤ gevreyTailConst(λ/2,s,1)e^{−(λ/2)⟨k,η⟩^s}`.
- `hasMixedGevreyDecay_f0Zero` — **the equilibrium's zeroth moment is Gevrey**: only the zero mode carries content, and there the linear exponential decay `e^{−λ₀‖ξ‖}` converts to bracket form.
- `hasMixedGevreyDecay_gradVCoeff` — **the equilibrium's velocity gradient is Gevrey**, at half the equilibrium rate.

## Mathematical role

Stage 4 of `_formalization/r8_classical_reconstruction.blueprint.md`. The `α = 0` profile equation
contracts the field against exactly two coefficient fields, and `PhysicalPDE/ShearInversion.lean`
needs each of them in a `HasMixedGevreyDecay` class in order to invert the convolution. Neither
membership is landed upstream: `JointRegularity/RhsDecay.lean` bounds the *assembled* shear sums,
never the multiplicands on their own, because the `ε`-limit packet never had to invert anything.

Both multiplicands are the coefficient field times a symbol of order one, so both cost one power of
the bracket, paid for by halving the Gevrey rate. The streaming multiplier pays an extra `(1 + T)`
for the shear; the equilibrium gradient pays an extra `e^{λ₀}` for converting linear exponential
decay into bracket decay, and that is the one place `s ≤ 1` is genuinely needed.

## Downstream users

`PhysicalPDE/Equation.lean`.

## Compatibility notes

`gradVCoeff f⁰ 0 j` vanishes at every `k ≠ 0` because `f⁰` is spatially homogeneous
(`EpsilonLimitSetup.f0_eq_zero_of_ne`, from `RegProfileSolution.hf0hom`), so the bound at `k ≠ 0`
is `0 ≤ RHS` and only the zero mode carries content — where `mixedBracket 0 η = ⟨η⟩`. That is why a
hypothesis about the single fibre `f̂⁰₀(0, ·)` suffices for a bound uniform in `k`.

## Deferred tasks

None.
