---
module_path: LandauDamping/Gevrey/Density/Reaction/MajorantSteps.lean
import_path: LandauDamping.Gevrey.Density.Reaction.MajorantSteps
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: production
source: p12-density-reaction-kernel
tags:
  - landau-damping
  - p12
  - gevrey
  - reaction-kernel
  - pointwise-majorant
---

# Steps 1–5 of `lem:P12-majorant`, and the `dτ dw` interchange

## Main theorems
- `norm_cdot_smul_I_cvec` — the bilinear pairing's left slot absorbs `i` without changing the
  modulus; the carrier bridge between `def:P12-THL`'s `i(ξ−kτ)` and `Density.prefactor_le`'s bare
  real vector.
- `exp_neg_mul_le_of_shift` — the scalar shape of `eq:P12-convert`: `e^{−aX} ≤ e^{abar·W}·e^{−aY}`
  whenever `Y ≤ X + W`, `0 ≤ a ≤ abar` and `0 ≤ W`.
- `mixedBracket_rpow_wshift` — `eq:P12-wshift` in `s`-power form, `⟨n, v+w⟩^s ≤ ⟨n,v⟩^s + ⟨w⟩^s`.
- `majorant_core` — **Steps 2–5 as one real inequality**: the streaming symbol `𝒜(t;k,kt)` is
  bounded by `2^{σ/2}(3/2)^σ` times the `w`-block, the density symbol at `(τ; ℓ, τℓ)` with the two
  retained exponentials taken at the `kt`-frame brackets, and `𝖡(τ; k−ℓ, ξ−τℓ)`.
- `enorm_THL_le` — **Step 1**: the modulus of `def:P12-THL`'s double Bochner integral is bounded by
  the double `lintegral` of the moduli of its `ℓ`-summands, with the outer regularizer discarded by
  `‖r‖ ≤ 1`.
- `Phisharp_le_Phiinfty` — a single fiber value of `Φ^♯` on `[0,T]` sits below `Φ_∞`.
- `measurable_wblockHL` — measurability of `eq:P12-majorant`'s `w`-block `Θ_ε(w)e^{μ_*⟨w⟩^s}⟨w⟩^σ`.
- `lintegral_wsep_comm` — the `dτ dw` interchange, for an inner family affine in `‖w‖`.

## Mathematical role
`lem:P12-majorant` is the packet's largest estimate. This module carries the part of its proof that
mentions **neither** kernel, so that the headline in `Reaction/Majorant.lean` stays a short
assembly. Step 2 is the landed P11 weight move `Density.streamSymbolA_le_weight_move`
(`lem:P12-symbol-split` at `X = (k,ξ)`, `Y = (0,w)`), Step 3 discards `⟨M⟩^{−σ−1} ≤ 1`, Step 4 is
P12 item 14 `Density.transfer_HL` — the one place the `HL` region is spent — and Step 5 is the pair
of conversions `eq:P12-convert` that move both brackets from the integration frequency `ξ` to the
streaming line `kt`.

## Compatibility notes

**Step 5 is where `Δ ≤ λ̄` is spent, and it is what removes the case split.**
`rem:P12-no-case-split` records that the tempting Peetre alternative `⟨K⟩ ≤ √2⟨K_ξ⟩⟨w⟩` makes the
retained gain coefficient `w`-dependent, forcing P06 to be instantiated at a `w`-dependent radius
`θ(w) → 0` whose constant no landed lemma tracks; it does not close. `exp_neg_mul_le_of_shift`
separates the running coefficient `a` from the `w`-free bound `abar` precisely so that the
surviving `w`-factor carries no `τ`-dependence — which is what makes both kernels of
`eq:P12-majorant` independent of `w` (`rem:P12-majorant-structure`(a)).

**Step 1 is the `HL` mirror of P11's `Density.enorm_Tnl_le` and shares no proof term with it.**
P11's version names the *complementary* indicator in its `hsplit`; here the region is `HLregion`
itself and `def:P12-THL` is a definition, so no naming hypothesis is needed. Both rely on
`enorm_integral_le_lintegral_enorm`, which is unconditional, so neither assumes integrability and
`ass:P10-D`'s absolute convergence of the `ℓ`-sum is never used.

**`lintegral_wsep_comm` avoids Tonelli.** `eq:P12-majorant` puts the `w`-integral outside while
`def:P12-THL` puts `τ` outside, so the estimate must cross the two orders. The general interchange
`lintegral_lintegral_swap` needs `AEMeasurable` of the uncurried integrand on a product measure;
because the `w`-dependence is affine, `S + ‖w‖·R`, both orders reduce by `lintegral` algebra to the
same pair of products and the only hypothesis is measurability in `τ` alone. Same mechanism as
P11's `Density.lintegral_lintegral_muw_comm`, at a different separation. The statement itself is
domain-neutral `[0,∞]` algebra and is a promotion candidate for `Base/`; it is kept beside its
single consumer, exactly as `Base/SchurTestENN.lean` keeps its own inlined `ENNReal` argument.

**No `alignment:` rows.** Every declaration here is a proof step of `lem:P12-majorant`, whose row
lives on `Gevrey/Density/Reaction/Majorant.lean` against `THL_majorant_le`. The displayed equations
the steps correspond to (`eq:P12-weight-move`, `eq:P12-fbound`, `eq:P12-step4`, `eq:P12-convert`,
`eq:P12-wshift`) are internal to that lemma's proof, not separately stated results.

## Downstream users
`Gevrey/Density/Reaction/MajorantSummand.lean` (`majorant_core`) and
`Gevrey/Density/Reaction/Majorant.lean` (`enorm_THL_le`, `Phisharp_le_Phiinfty`,
`measurable_wblockHL`, `lintegral_wsep_comm`) — i.e. P12 item 20 only.
