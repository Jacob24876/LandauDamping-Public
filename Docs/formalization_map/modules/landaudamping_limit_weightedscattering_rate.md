---
module_path: LandauDamping/Limit/WeightedScattering/Rate.lean
import_path: LandauDamping.Limit.WeightedScattering.Rate
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: xscatGevNorm_tendsto_zero
    status: partial
    divergence: "convergence in the source's Gevrey-weighted scattering norm but WITHOUT its rate:
      the source displays `<= C eps e^{-(lam1-lam2)<t>^s/10}` and this states only that the norm
      tends to `0`. Unconditional."
  - label: thm:MV
    declaration: xscatGevNorm_le_rate_of_decay
    status: partial
    divergence: "the source's scattering display with its exact exponent `(lam1-lam2)/10`, but
      under the ADDED hypothesis `hdecay` that the unweighted `X_scat` difference already decays
      like `e^{-g<t>^s}` at `g = scatDecayRate P`; the source assumes no such thing. Register entry
      `MATH-R6-unweighted-decay`."
tags:
  - scattering
  - gevrey
  - radius-gap
  - frequency-split
  - weighted-norm
  - r6
---

# R6 Stage 5 — spending the radius gap against `⟨t⟩^s`

`Interp.lean` leaves the split parameter `R` free. This module chooses it, `R = θ⟨t⟩^s`, and
records the two consequences that choice has — one unconditional, one not.

## Main definitions

- `scatRate` — the printed exponent `ρ = (λ₁−λ₂)/10`.
- `scatSplitFrac` — the split fraction `θ = (λ₁−λ₂)/(10(λ_∞−λ₂))`.
- `scatDecayRate` — the decay rate the *unweighted* difference must have, `g = (λ₁−λ₂)λ_∞/(10(λ_∞−λ₂))`. Strictly larger than `scatRate` by the factor `λ_∞/(λ_∞−λ₂) > 1`, which is precisely the price of the radius gap.

## Main theorems

- `lam1_sub_lam2_pos`, `lamInf_sub_lam2_pos`, `scatRate_pos`, `scatSplitFrac_pos`, `scatSplitFrac_nonneg` — positivity, from the hierarchy `0 < λ₂ < λ_∞ < λ₁` of `ass:P01-params`.
- `lamInf_gap_mul_scatSplitFrac` — the tail identity `(λ_∞−λ₂)·θ = ρ`, an **equality**: the high-frequency term lands exactly on the printed exponent, with no slack.
- `scatDecayRate_sub_lam2_mul_scatSplitFrac` — the coarse identity `g − λ₂·θ = ρ`, which is what fixes the decay rate the unweighted difference has to have.
- `xscatGevNorm_tendsto_zero` — **unconditional**: convergence in `cleanLD.tex`'s Gevrey-weighted norm, with no new analytic input. A genuine three-epsilon argument — the tail `e^{−(λ_∞−λ₂)R}·M` is made small by `R` alone, and then, at that fixed `R`, the factor `e^{λ₂R}` multiplies something the landed `Limit.scattering` already sends to `0`.
- `xscatGevNorm_le_rate_of_decay` — **conditional**: the source's display with the exact exponent `(λ₁−λ₂)/10` and the explicit constant `C_d + #{|α|≤N_scat}·4K_E`, given `hdecay`.

## Mathematical role

Write `ρ := (λ₁−λ₂)/10` and split at `R = θ⟨t⟩^s`. The two terms want `(λ_∞−λ₂)·θ ≥ ρ` (tail) and
`g − λ₂·θ ≥ ρ` (coarse, with `g` the decay rate of the unweighted difference). Taking
`θ := scatSplitFrac P` makes the first an equality, and the second then forces exactly
`g = scatDecayRate P`. Both identities are proved, nothing is approximated, so the constant in the
conclusion is `C_d + #{|α|≤N_scat}·4K_E` exactly.

The unconditional theorem is already a strict upgrade of `Limit.scattering`'s conclusion: same
limit, finer topology — it is the honest answer to "does the profile scatter in the *printed*
norm". It is not the source's full statement, which also asserts the rate.

Only the hierarchy `0 < λ₂ < λ_∞ < λ₁` is used; **no relation between `λ₁` and `λ_∞` beyond that**
is imposed, and in particular the `λ₁ > (3/2)λ₂` of the retired `Limit.damping_modewise` route
does not appear.

## Downstream users

`Limit/WeightedScattering/Assembly.lean`.

## Compatibility notes

Every `t ≥ 0`. The cutoff is the bundle's `N_scat` under its standing `hNscat : N_scat + 1 ≤ ⌊m⌋`.

## Deferred tasks

- **`hdecay` is not discharged in this module — it was discharged on 2026-09-05, downstream.**
  `hdecay` is the statement that the *unweighted* scattering difference already decays like
  `e^{−g⟨t⟩^s}` at `g = scatDecayRate P`. The landed `Limit.scattering` does not give it: that
  theorem's rate is `C·√(scatTail t)`, and `ScatteringData.rhoTail` bounds `scatTail` *uniformly*
  with no decay, so the landed chain yields only the polynomial decay of `scatWeightTail`.
- **Why no split can repair this, and what did.** `⟨t⟩` does not occur in the mixed bracket
  `⟨k,η⟩` at all, so no choice of split radius `R` manufactures time decay out of a frequency
  split; the `⟨t⟩^s` must already be present in the unweighted difference. It is:
  `Limit/WeightedScattering/PuncturedField.lean` deletes the zero mode from the density — which
  the field never sees, since `Ê = −ikŴρ̂` carries the factor `k` — and on the punctured lattice
  `⟨k,kτ⟩ ≥ ⟨τ⟩`, so dropping the Gevrey radius by `g` buys `e^{−g⟨τ⟩^s}` for every `g ≤ λ_∞`.
  `Limit/WeightedScattering/Decay.lean`'s `xscatNorm_le_decay` is `hdecay`;
  `Limit/WeightedScattering/Close.lean`'s `weighted_scattering_rate` is this module's conclusion
  with `hdecay` removed, under the radius budget `λ₁ + 9λ₂ ≤ 10λ_∞`.
- Register entry `MATH-R6-unweighted-decay` is **narrowed** to that radius-budget inequality — a
  comparison of the three radii, with no estimate left in it. `MATH-MAIN-quantitative-endpoints`
  tracks the packet-level endpoint.
