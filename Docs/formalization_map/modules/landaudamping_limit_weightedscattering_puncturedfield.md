---
module_path: LandauDamping/Limit/WeightedScattering/PuncturedField.lean
import_path: LandauDamping.Limit.WeightedScattering.PuncturedField
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: lem:P15-field
    declaration: field_le_streamNorm_decay
    status: partial
    divergence: "the source's field bound `||F[f](tau)||_{W^{1,inf}} <= (1+tau) C ||A rho(tau)||`
      with the ADDED stretched-exponential factor `e^{-g<tau>^s}` on the right, valid only for
      `0 <= g <= lamInf`; the source states the bound with no such factor and imposes no ceiling
      on any decay rate. At `g = 0` it is the landed `Limit.field_le_streamNorm` verbatim."
tags:
  - scattering
  - gevrey
  - field-bound
  - punctured-lattice
  - zero-mode
  - r6
---

# R6 Stage 6 — the punctured-lattice field bound

`Limit.field_le_streamNorm` bounds the pullback field by `(1+τ)·C·‖Aρ̂(τ)‖_{ℓ²_k}` and carries no
time decay, because `‖Aρ̂‖` is the density measured at the full Gevrey weight and is merely
bounded. This module extracts the missing `e^{−g⟨τ⟩^s}` and identifies exactly where it was
hiding: the **zero mode**.

## Main definitions

- `punctureZeroMode` — `ρ` with its `k = 0` entry set to `0`.

## Main theorems

- `punctureZeroMode_zero`, `punctureZeroMode_of_ne`, `norm_punctureZeroMode_le` — the elementary facts.
- `fieldSymbol_punctureZeroMode` — **the field does not see the zero mode**: `Ê(k) = −ikŴ(k)ρ̂(k)` carries the factor `k`, so `fieldSymbol W (punctureZeroMode ρ) = fieldSymbol W ρ` identically.
- `sobolevGevreyWeight_radius_drop_le` — the pointwise radius drop `W_{σ,λ−g,s}(k,kτ) ≤ e^{−g⟨τ⟩^s}·W_{σ,λ,s}(k,kτ)`, for `k ≠ 0`, `0 ≤ g`, `0 ≤ s`.
- `streamNormA_punctured_radius_drop_le` — the same on the `ℓ²_k` norm: `‖A_{λ−g}(τ)·ρ̂^♯‖ ≤ e^{−g⟨τ⟩^s}·‖A_λ(τ)ρ̂‖`, where `ρ̂^♯` is the punctured density.
- `field_le_streamNorm_decay` — `lem:P15-field` with the factor `e^{−g⟨τ⟩^s}`, at **the same constant** `scatFieldConst d P C_W`, for every `0 ≤ g ≤ λ_∞`.

## Mathematical role

`A(τ;k,kτ) = ⟨k,kτ⟩^σ e^{λ(τ)⟨k,kτ⟩^s}`. For `k ≠ 0` the free-transport bracket dominates `⟨τ⟩` —
the landed `lem:P08-Zlower`, `CylinderFourier.jbr_le_mixedBracket_onLine`, false at `k = 0` for
every `τ ≠ 0` and reused here unchanged —
so dropping the radius from `λ(τ)` to `λ(τ) − g` costs the density norm nothing and buys the factor
`e^{−g⟨τ⟩^s}`. At `k = 0` it buys nothing (`⟨0,0⟩ = 1`) — but the field's `k = 0` coefficient
vanishes identically, so the density can be punctured before
`Nonlinear.field_l1_le_one_bracket` is applied and the gain is free.

This is exactly why `cleanLD.tex` states its density and field estimates on `k ≠ 0`: the exclusion
records that the zero mode is a conserved, physically separate quantity, not a proof artifact.
`Limit.bareDensityHNorm` and `Limit.bareFieldHNorm` already sum over `{k ≠ 0}`;
`streamDensityNorm` is the one quantity in the scattering chain that does not, and this is where
that is repaired.

**Mean-zero is not used.** The route recorded in `MATH-R6-unweighted-decay` proposed threading R5's
total-mass-is-zero result (`Limit/EpsilonLimit/MeanZero.lean`) into `ScatteringData` so that the
`k = 0` term of `streamDensityNorm` would vanish. That is unnecessary: the zero mode never enters
the field, and the field is the only thing the Duhamel increment integrates. `ScatteringData` is
untouched — no new bundle field.

## Downstream users

`Limit/WeightedScattering/Decay.lean`, `Limit/WeightedScattering/Close.lean`.

## Compatibility notes

Every `τ ≥ 0`, at any `ScatteringData` bundle, for `0 ≤ g ≤ λ_∞`. The upper limit `λ_∞` is a
**genuine ceiling**, not slack: `lam P τ ↓ λ_∞`, so no larger `g` keeps `λ(τ) − g ≥ 0` uniformly
in `τ`. Radius hierarchy `0 < λ₂ < λ_∞ < λ₁` from `ass:P01-params`, used only through
`lamInf_lt_lam`.

## Deferred tasks

None. The ceiling `g ≤ λ_∞` is priced downstream, in
`Limit/WeightedScattering/Close.lean`'s radius-budget hypothesis; register entry
`MATH-R6-unweighted-decay` records the narrowed remainder.
