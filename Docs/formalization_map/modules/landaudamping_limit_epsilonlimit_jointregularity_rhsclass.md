---
module_path: LandauDamping/Limit/EpsilonLimit/JointRegularity/RhsClass.lean
import_path: LandauDamping.Limit.EpsilonLimit.JointRegularity.RhsClass
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - classical-reconstruction
  - epsilon-limit
  - gevrey
  - estimate
---

# The profile equation's right-hand side belongs to the joint Gevrey decay class

## Main definitions

- `rhsGevreyRate` — the rate `min(λ,λ₀)/4` of the right-hand side's bound.
- `rhsGevreyConst` — its amplitude: background plus quadratic.

## Main theorems

- `rhsGevreyRate_pos`, `rhsGevreyRate_le_quad`, `rhsGevreyRate_le_bg` — the common rate is positive and below each term's own rate.
- `quadGevreyConst_nonneg`, `bgGevreyConst_nonneg` — the two amplitudes are nonnegative.
- `unregProfileRhs_zero_eq` — `eq:unreg-profile` at `α = 0` and a constant moment family, written as the difference of the two terms `RhsDecay.lean` estimates. `unregQuad_zero` is the unconditional collapse of the quadratic binder.
- `norm_unregProfileRhs_zero_gevrey_le` — **the register entry's missing estimate**: `‖unregProfileRhs W f⁰ t (fun _ => b) 0 (k,η)‖ ≤ C′·e^{-λ′⟨k,η⟩^s}` for every `t ∈ [0,T]`, with `C′` and `λ′ > 0` free of `t`, `k` and `η`.
- `continuous_shearDot_gradVCoeff_freq` — the background fibre is continuous in the velocity frequency: the homogeneous collapse makes it a finite `j`-sum of the equilibrium's own fibre at the shifted point.
- `continuous_shearDot_dtMul_freq` — the quadratic fibre is continuous in the velocity frequency, by `continuous_tsum` against an **`η`-free** majorant — available precisely because `RhsDecay.lean` already absorbed the `η`-growing factor.
- `continuous_unregProfileRhs_zero_freq` — the whole right-hand side's fibre is continuous.
- `hasMixedGevreyDecay_unregProfileRhs_zero` — **`∂_t â₀` is a member of `HasMixedGevreyDecay`**, at the rate `min(λ,λ₀)/4`.

## Mathematical role

The packaging step. `RhsDecay.lean` bounds the two terms of `eq:unreg-profile` separately; this
module adds them, supplies the fibre continuity the class also asks for, and concludes that
`∂_t â₀` lies in the *same* hypothesis class `ClassicalReconstruction.lean` and
`JointRegularity/*.lean` are written against.

That is the point of the packaging: every consequence already proved for a coefficient field —
velocity-moment integrability of every fibre, lattice summability of the fibre masses, continuity
and differentiability of the double inversion — then applies to the time derivative verbatim, and
the `∂_t` direction of the reconstruction costs no estimate beyond `RhsDecay.lean`'s.

Fibre continuity is free here for a slightly subtle reason: the quadratic term's internal-mode
series converges *uniformly in* `η`, because the `(k,η)`-factor of the termwise estimate,
`‖η-tk‖·e^{-(λ/2)⟨k,η⟩^s}`, is bounded by the `η`-free `(1+T)·K(λ/4,s,1)`. It is the same
absorption that produces the decay, read at `η` fixed and `ℓ` summed.

## Downstream users

`JointRegularity/RhsLimit.lean`, which discharges every hypothesis at the landed `ε`-limit.

## Compatibility notes

**Still at abstract data.** The `ε`-limit appears only in `RhsLimit.lean`; nothing here mentions a
setup, so the statements survive any later change of carrier.

**The rate is a minimum of two independent constants** — the profile's Gevrey rate `λ` and the
equilibrium's analytic rate `λ₀` — because the two terms decay for genuinely different reasons.

## Deferred tasks

None.
