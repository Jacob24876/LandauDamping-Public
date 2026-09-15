---
module_path: LandauDamping/Limit/EpsilonLimit/JointRegularity/RhsDecay.lean
import_path: LandauDamping.Limit.EpsilonLimit.JointRegularity.RhsDecay
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - classical-reconstruction
  - epsilon-limit
  - gevrey
  - shear
  - estimate
---

# A pointwise Gevrey bound on the profile equation's right-hand side

## Main definitions

- `shearGevreyMass` — the internal-mode mass `∑_ℓ|ℓ|e^{-(λ/2)⟨ℓ⟩^s}`, the price of summing the shear.
- `quadGevreyConst` — the amplitude of the quadratic term's Gevrey bound.
- `bgGevreyRate`, `bgGevreyConst` — the rate `min(λ,λ₀)/2` and the amplitude of the background term's Gevrey bound.

## Main theorems

- `rpow_mul_exp_neg_two_mul_rpow_le` — **`x^q·e^{-2c·x^s} ≤ K(c,s,q)·e^{-c·x^s}`**: the sharp maximum `Analysis.rpow_mul_exp_neg_rpow_le` spent on half the exponent, so a polynomial factor still leaves a genuine Gevrey factor. Every absorption below is this.
- `jbr_rpow_le_one_add_norm` — `⟨x⟩^s ≤ 1 + ‖x‖` for `s ≤ 1`.
- `exp_neg_mul_norm_le_exp_neg_mul_jbr_rpow` — **the analytic-to-Gevrey bridge** `e^{-λ₀‖x‖} ≤ e^{λ₀}·e^{-λ₀⟨x⟩^s}`, which is what lets `ass:P10a-analytic` feed a bracket-weight estimate.
- `latticeNorm_le_mixedBracket`, `norm_le_mixedBracket` — the two legs of the joint bracket dominate their own norms.
- `norm_shift_le_mul_mixedBracket` — **`‖η-t·k‖ ≤ (1+T)⟨k,η⟩` for `t ∈ [0,T]`**: the only place the finiteness of the horizon enters, and what makes the streaming symbol a polynomial factor in the joint weight.
- `mixedBracket_rpow_le_shear_split` — **the joint weight is subadditive along the shear**, `⟨k,η⟩^s ≤ ⟨ℓ,tℓ⟩^s + ⟨k-ℓ,η-tℓ⟩^s`. `mixedBracket_rpow_add_le` at `(k,η) = (ℓ,tℓ)+(k-ℓ,η-tℓ)`; the single algebraic fact behind the module.
- `mixedBracket_rpow_le_line_split` — the same split at `ℓ = k`, where the second leg is the zero mode and `mixedBracket_zero_left` turns it into `⟨η-t·k⟩`.
- `norm_bareFieldCoeff_le_of_gevrey` — **`‖Ê[b](t,ℓ)_j‖ ≤ C_W·C_a·|ℓ|·e^{-λ⟨ℓ,tℓ⟩^s}`**: the field coefficient evaluated at the *first leg* of the shear split, with the kernel's decay exponent spent as `≤ C_W` off the origin and the symbol vanishing at it.
- `exp_mul_exp_le_shear_split` — **half the exponent becomes the answer's decay and half pays for the internal-mode sum**: `e^{-λA_ℓ^s}e^{-λB_ℓ^s} ≤ e^{-(λ/2)⟨k,η⟩^s}e^{-(λ/2)⟨ℓ⟩^s}`.
- `shift_mul_exp_le` — the streaming symbol's polynomial factor absorbed, taking the rate from `λ/2` to `λ/4`.
- `norm_shearTerm_dtMul_gevrey_le`, `norm_shearDot_dtMul_gevrey_le` — **the quadratic term of `eq:unreg-profile` at `α = 0`, termwise and summed**: `≤ quadGevreyConst·e^{-(λ/4)⟨k,η⟩^s}` on the horizon.
- `exp_mul_exp_le_line_split` — the profile's rate and the equilibrium's rate combine at their minimum.
- `latticeNorm_mul_shift_mul_exp_le` — the background's *quadratic* polynomial factor absorbed against half the exponent.
- `norm_gradVCoeff_zero_le_of_decay` — the equilibrium's velocity gradient inherits `ass:P10a-analytic` with one polynomial factor.
- `norm_shearDot_gradVCoeff_gevrey_le` — **the background term of `eq:unreg-profile` at `α = 0`**: `≤ bgGevreyConst·e^{-(min(λ,λ₀)/2)⟨k,η⟩^s}`, with **no `tsum`** because the equilibrium is homogeneous.

## Mathematical role

The one estimate the register entry `MATH-R8-time-derivative-decay` records as missing. Without a
pointwise bound on `∂_t â₀ = unregProfileRhs W f⁰ t â₀ 0` neither the lattice sum nor the velocity
integral of the classical reconstruction can be differentiated in the time, so blueprint
Checkpoint 2's `C¹_{t,x,v}` was unreachable.

The whole content is one algebraic fact spent twice. Along the shear decomposition
`(k,η) = (ℓ,t·ℓ) + (k-ℓ,η-t·ℓ)` the joint Gevrey weight is subadditive
(`mixedBracket_rpow_add_le`, valid exactly because `s ≤ 1`), so the field factor's weight at the
first leg times the profile factor's weight at the second dominates the answer's. Splitting the
exponent in half leaves `e^{-(λ/2)⟨k,η⟩^s}` as the decay and `e^{-(λ/2)⟨ℓ⟩^s}` for the internal
sum, which is `ProfileDeriv.lean`'s `|ℓ|`-weighted lattice series reused unchanged. The remaining
polynomial factors are absorbed against a further quarter, whence the final rate `λ/4`.

The background term is easier and different: the equilibrium is spatially homogeneous, so the
shear sum collapses onto `ℓ = k` and its second leg is the *zero* mode. Its whole `η`-decay
therefore comes from the equilibrium's own analytic localization `ass:P10a-analytic`, converted to
Gevrey order at the cost `e^{λ₀}`.

## Downstream users

`JointRegularity/RhsClass.lean` (adds the two terms and packages them as a decay class),
`JointRegularity/RhsLimit.lean` (discharges the hypotheses at the `ε`-limit),
`JointRegularity/TimeDeriv.lean` and `JointRegularity/TimeContinuity.lean` (spend it).

## Compatibility notes

**Everything is stated at abstract data**, not at the `ε`-limit: a coefficient field with a joint
Gevrey bound, a kernel with the source's decay, an equilibrium with analytic localization. The
shear splitting is about the weight and not about the construction, and the same statements will
serve any later carrier.

**The rate is not sharp and is not meant to be.** Three quarters of the exponent are spent. The
register entry asks for a bound "at any `λ′ > 0`", because every downstream use is a summability or
an integrability statement, and a sharper rate would buy nothing.

**`s ≤ 1` is essential**, not cosmetic: `mixedBracket_rpow_add_le` is false above `1`. The project's
own Gevrey order `P.s ∈ (1/3,1)` satisfies it strictly, so nothing is lost.

## Deferred tasks

None. `MATH-R8-time-derivative-decay` is closed by this module together with `RhsClass.lean` and
`RhsLimit.lean`.
