---
module_path: LandauDamping/Limit/WeightedScattering/Close.lean
import_path: LandauDamping.Limit.WeightedScattering.Close
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: weighted_scattering_rate
    status: partial
    divergence: "the source's scattering display with its exact exponent `(lam1-lam2)/10`,
      unconditional in the analysis but under the ADDED radius-budget hypothesis
      `hbudget : scatDecayRate P <= lamInf`, equivalently `lam1 + 9 lam2 <= 10 lamInf`; the source
      states the display with no relation between the three radii beyond `0 < lam2 < lamInf < lam1`.
      Register entry `MATH-R6-unweighted-decay`. Since 2026-09-11 the conclusion additionally
      exports the `ENNReal` finiteness of `f_infinity`'s Gevrey functional at `(sigma+1, lamInf)`,
      which was already proved inside; that is a strengthening, not a narrowing."
  - label: thm:MV
    declaration: weighted_scattering_rate_pinned
    status: partial
    divergence: "`weighted_scattering_rate`'s statement -- hence the same ADDED radius-budget
      hypothesis `hbudget : scatDecayRate P <= lamInf`, which the source does not have -- together
      with the two conjuncts that stop the display from being vacuous: `f_infinity` has finite
      Gevrey functional at the source's own `(0, lam2, s)` with `gevL2Norm lam2 s (f_infinity
      alpha) <= 2 K_E eps_0`, and the displayed difference has finite functional at every
      `|alpha| <= N_scat` and every `t >= 0`. Without those, `gevL2Norm` reads `ENNReal.toReal`'s
      junk value `0` at an infinite functional and the display holds of an arbitrary `L^2` profile
      with no Gevrey decay. The pins are a STRENGTHENING relative to `weighted_scattering_rate`;
      the row is `partial` only because `hbudget` travels unchanged."
  - label: thm:MV
    declaration: weighted_scattering_stretched
    status: partial
    divergence: "the source's scattering display, unconditional, but at the exponent
      `lamInf - lam2` in place of the source's printed `(lam1-lam2)/10`; the two coincide exactly
      when `lam1 + 9 lam2 = 10 lamInf` and the source's exponent is the smaller one precisely on
      `hbudget`."
tags:
  - scattering
  - gevrey
  - radius-gap
  - weighted-norm
  - headline
  - r6
---

# R6 Stage 8 — the printed scattering rate, discharged

`Assembly.lean`'s `Limit.weighted_scattering` left one input open: the hypothesis `hdecay`, that
the *unweighted* difference already decays like `e^{−g⟨t⟩^s}` at `g = scatDecayRate P`.
`Decay.lean` proves that statement for every `0 ≤ g ≤ λ_∞`. This module puts the two together.

## Main theorems

- `scatDecayRate_pos`, `scatDecayRate_nonneg`.
- `scatDecayRate_le_lamInf_iff` — the radius budget in closed form: `scatDecayRate P ≤ λ_∞ ↔ λ₁ + 9λ₂ ≤ 10λ_∞`, i.e. `λ₁ − λ_∞ ≤ 9(λ_∞ − λ₂)`.
- `scatRate_le_lamInf_sub_lam2_iff` — the same budget read on the printed exponent: `(λ₁−λ₂)/10 ≤ λ_∞ − λ₂`.
- `xscatGevNorm_le_of_decay` — the radius-gap split at a **free** budget `(θ, ρ, g)`: given `ρ ≤ (λ_∞−λ₂)θ` and `ρ ≤ g − λ₂θ`, the weighted difference obeys `≤ C·ε₀·e^{−ρ⟨t⟩^s}`. `Limit.xscatGevNorm_le_rate_of_decay` is the case where both are equalities.
- `weighted_scattering_stretched` — **unconditional** stretched-exponential scattering in `cleanLD.tex`'s Gevrey-weighted norm, at the exponent `λ_∞ − λ₂`, with the unweighted decay at the ceiling `g = λ_∞` and the split at `θ = 1`.
- `weighted_scattering_rate` — the source's printed display at the **exact** exponent `(λ₁−λ₂)/10`, under `hbudget`.
- `sobolevGevreyWeight_lam2_le_lamInf` — the source's weight `W_{0,λ₂,s}` is dominated by the internal `W_{σ+1,λ_∞,s}`, by `λ₂ ≤ λ_∞` and `0 ≤ σ+1`.
- `weightedCoeffSq_lam2_ne_top_of_lamInf` — finiteness at the internal radius descends to the source's radius.
- `gevL2Norm_lam2_le_gevreyNormBAt_lamInf` — and so does a bound, the finiteness sitting on the dominating side.
- `weighted_scattering_rate_pinned` — the printed display with the two **non-vacuity pins** at the source's own radius: `f_∞` lies in `e^{λ₂⟨∇⟩^s}L²` with norm `≤ 2K_Eε₀`, and the displayed difference has finite functional.

## Mathematical role

**What closed.** The analysis of `MATH-R6-unweighted-decay` — the stretched-exponential decay of
the unweighted scattering difference — is now proved from the `ScatteringData` bundle alone, with
no new bundle field and with `Limit.scattering` untouched.

**What is left, and why it is not analysis.** `Decay.lean`'s rate is capped at `λ_∞`, because
`λ(τ) ↓ λ_∞` and the radius drop cannot exceed what the solution carries. The printed exponent
`ρ = (λ₁−λ₂)/10` costs `g = scatDecayRate P = ρ·λ_∞/(λ_∞−λ₂)` in the unweighted norm, so the
printed display is reached exactly on

    scatDecayRate P ≤ λ_∞   ⟺   λ₁ + 9λ₂ ≤ 10λ_∞   ⟺   λ₁ − λ_∞ ≤ 9(λ_∞ − λ₂) .

That is a comparison of the three radii, not an estimate. It says the outer gap `λ₁ − λ_∞` — which
`ass:P01-params` already ties to the small radius drop `δ` through
`hdelta_top : (1+a)δ < λ₁ − λ_∞` — is at most nine times the inner gap `λ_∞ − λ₂`, which holds
throughout the source's own regime. `LDParameters` records only the *lower* bound on `λ₁ − λ_∞`,
so it cannot be derived and is carried as the explicit hypothesis `hbudget` rather than added as a
structure field (which would touch every packet in the tree).

**Nothing is vacuous.** `weighted_scattering_stretched` has no hypothesis at all and still gives
stretched-exponential convergence in the printed norm, at `λ_∞ − λ₂`. And `λ_∞ − λ₂` is the best
exponent the radius gap can produce from *any* admissible `g`: the split `R = θ⟨t⟩^s` yields
`min((λ_∞−λ₂)θ, g − λ₂θ)`, maximized at `θ = g/λ_∞` with value `g(λ_∞−λ₂)/λ_∞`, and `g ≤ λ_∞`. So
`scatDecayRate P` is not a lossy choice — it is the unique `g` for which the split lands on the
printed `ρ` with no slack in either term.

## Downstream users

None yet; this is the R6 headline. `Limit.weighted_scattering` (`Assembly.lean`) remains the
bundle-level statement with `hdecay` explicit, and is unchanged.

## Compatibility notes

Every `t ≥ 0`, at any `ScatteringData` bundle. Radius hierarchy `0 < λ₂ < λ_∞ < λ₁` from
`ass:P01-params`, plus `hbudget` where stated. Cutoff `N_scat` under the bundle's standing
`hNscat : N_scat + 1 ≤ ⌊m⌋`.

## The non-vacuity pins (R11 audit, 2026-09-11)

`xscatGevNorm λ₂ s` is a finite sum of `gevL2Norm λ₂ s`, each `Real.sqrt ∘ ENNReal.toReal` of an
`ℝ≥0∞`-valued functional, so each reads the **junk value `0`** at a field whose functional is `⊤`.
`weighted_scattering_rate`'s display alone is therefore satisfied by an arbitrary `L²` profile with
no Gevrey decay whatever — the R11 audit found exactly that vacuity in the public headline's
scattering clause. `weighted_scattering_rate_pinned` adds the two conjuncts that remove the
reading, and re-proves nothing: the profile's finiteness is
`gevreyNormBAt_lamInf_le_of_scattering`'s first output pushed down to `(0,λ₂)`, and the
difference's is `weightedCoeffSq_sub_ne_top` off the bundle's own `hfinB`.

## Deferred tasks

- **`MATH-R6-unweighted-decay`, narrowed 2026-09-05.** What remains is the parameter inequality
  `λ₁ + 9λ₂ ≤ 10λ_∞` alone. Closing it means either adding it to `LDParameters` (a tree-wide
  change: every instance and every downstream constant would have to be rechecked against it) or
  showing it follows from the packet that fixes `λ₂`. No estimate remains.
- Register entry `MATH-MAIN-quantitative-endpoints` tracks the packet-level endpoint.
