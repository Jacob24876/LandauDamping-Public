---
module_path: LandauDamping/Gevrey/Density/Majorant.lean
import_path: LandauDamping.Gevrey.Density.Majorant
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: production
source: p11-density-source-easy-terms
alignment:
  - label: lem:P11-majorant
    declaration: pointwise_majorant_core
    status: partial
    divergence: Steps 2, 3 and 4 of the lemma composed -- the full POINTWISE core of the estimate, at
      fixed `(tau, xi, l)`. The headline's `dxi dtau` double integral is not formalized (Step 1, the
      substitution `xi = kt - w`, the `tau`/`w` interchange and the reassembly of the `ell`-sum into
      `Vsum` remain); see `MATH-P11-slice2`.
  - label: lem:P11-majorant
    declaration: streamSymbolA_le_weight_move
    status: partial
    divergence: Step 2 of the lemma in isolation -- the weight move `A(t;k,kt) <= 2^(sigma/2)
      A(t;k,kt-w) e^(lambda_bar <w>^s) <w>^sigma` -- and, since P09 Slice B, restricted to `t >= 0`,
      because freezing the radius at `lam(0)` is `lam_le_lam_zero`, which the derivative-first
      radius supplies only for nonnegative times.
  - label: lem:P11-majorant
    declaration: jbr_rpow_mul_exp_gap_le_muw
    status: partial
    divergence: Step 4 of the lemma in isolation -- the retained Gevrey gain paid for in `mu_w`,
      `<t>^b e^(-theta_s Delta) <= mu_w(t,tau) <tau>^b`.
  - label: lem:P11-time-schur-kernels
    declaration: time_branch_dichotomy
    status: partial
    divergence: the exhaustiveness of the lemma's two time branches `I'`/`II'` on `0 <= tau <= t`,
      stated as a discrete dichotomy on the literal `if`-conditions of `timeKernel1`/`timeKernel2`.
      The lemma's kernel estimates themselves are the four suprema on `Gevrey/Density/Easy.lean`.
tags:
  - landau-damping
  - p11
  - gevrey
  - density-source
  - symbol-calculus
---

# `lem:P11-majorant`'s Step 2 and the time dichotomy (P11 item 22)

## Main theorems
- `streamSymbolA_le_weight_move` — **Step 2**, the weight move
  `𝒜(t;k,kt) ≤ 2^{σ/2}·𝒜(t;k,kt−w)·e^{λ̄⟨w⟩^s}·⟨w⟩^σ`. Regime `t ≥ 0` (every mode, every `w`).
- `time_branch_dichotomy` — the branch conditions of `N₁` and `N₂` are **exhaustive** on `0 ≤ τ ≤ t`.
- `muw_nonneg` — `μ_w ≥ 0`.
- `jbr_rpow_mul_exp_gap_le_muw` — **Step 4**, the retained Gevrey gain paid for in `μ_w`:
  `⟨t⟩^b·e^{−θ_s(λ(τ)−λ(t))⟨k,kt−w⟩^s} ≤ μ_w(t,τ)·⟨τ⟩^b`.
- `pointwise_majorant_core` — **Steps 2, 3 and 4 composed**, the full pointwise core of
  `lem:P11-majorant` at fixed `(τ, ξ, ℓ)`.
- `Amu`, `tk2base`, `Bmu` — the two `τ`-coefficients of `eq:P11-mu`, and the `w`-free part of `N₂`.
- `Amu_nonneg`, `tk2base_nonneg`, `Bmu_nonneg` — their nonnegativity.
- `timeKernel2_eq_base` — `N₂`'s only `w`-dependence is the single power `⟨w⟩^{sα}`.
- `muw_eq_separated`, `ofReal_muw_separated` — **`μ_w` separates**:
  `μ_w(t,τ) = A_μ(t,τ) + ⟨w⟩^{sα}·B_μ(t,τ)`, in `ℝ` and in `ℝ≥0∞`.
- `measurableSet_branch1`, `measurableSet_branch2` — the two branch sets are measurable.
- `measurable_jbr_rpow`, `measurable_Amu`, `measurable_Bmu` — measurability of both `τ`-coefficients.
- `lintegral_lintegral_muw_comm` — **the `dτ dw` interchange, without Tonelli.**

## Mathematical role
Step 2 is `eq:P11-majorant`'s only use of item 1 (the Gevrey weight's subadditivity), at the split
`X = (k, ξ)`, `Y = (0, w)` with `ξ + w = kt`. The point of that particular split is that the `Y` leg's
bracket is `⟨0,w⟩ = ⟨w⟩`, a **pure velocity** bracket, which is what lets the heat kernel absorb it
later; `λ(t) ≤ λ(0)` then freezes the exponential's radius so the constant is `t`-independent.

The two time branches are recorded as a dichotomy **separately from any estimate**, because whether
`(t ≤ 2τ ∨ t ≤ 2)` and `(2τ < t ∧ 2 < t)` are exhaustive on `0 ≤ τ ≤ t` is a discrete fact
independent of the analysis — and it is exactly the kind of step where a case-analysis slip would hide
inside a long estimate. They are exhaustive but **not disjoint** (at `t = 2τ ≤ 2`); nothing downstream
needs disjointness, because `μ_w` *adds* the two kernels rather than selecting one.

## Compatibility notes

**Scope: the pointwise core and the interchange are complete; Step 1 and the reassembly are not.**
Steps 2, 3 and 4 are composed into `pointwise_majorant_core`, and the `dτ dw` interchange is
`lintegral_lintegral_muw_comm`. What is absent is Step 1 (taking the norm of the `dξ dτ` double
Bochner integral into a double `lintegral`, with `sepsSymbol_le_one` twice), the substitution
`ξ = kt − w`, and the reassembly of the `ℓ`-sum into `Vsum`. The `alignment:` rows say so.

**`μ_w` separates in `(w, τ)`, and that is what makes the interchange cheap.** This is invisible from
`eq:P11-mu`, which writes `μ_w = ⟨τ⟩^{ν}(N₁ + N₂)`: the *only* `w`-dependence anywhere in it is the
single factor `⟨w⟩^{sα}` inside `N₂`. Pulling it out gives `μ_w = A_μ(t,τ) + ⟨w⟩^{sα}·B_μ(t,τ)`, so the
`dτ dw` double integral of `Φ(w)·μ_w·V(τ)` evaluates to the **same** pair of products
`(∫Φ)(∫A_μV) + (∫Φ⟨w⟩^{sα})(∫B_μV)` in either order. No product measure is formed, no Tonelli theorem
is invoked, and no joint measurability in `(τ,w)` is needed — only measurability **in `τ` alone**.

**One hypothesis beyond the source's: `Measurable V`, i.e. measurability in `τ` of
`τ ↦ Vsum P a ρ τ k`.** It is genuinely needed and it is not automatic: `Vsum` is a `tsum` over `kstar`
whose summand contains `Phisharp P a τ (k−ℓ) = ⨆_η …`, an **uncountable** supremum, and `varrho`'s
`‖ρ̂(τ,ℓ)‖`. Neither is measurable in `τ` without assumptions on `a` and `ρ` that the source does not
state. Carrying it in this narrow form — `τ` only, never `(τ,w)` — rather than as a blanket joint
measurability assumption was a deliberate decision, and it is the reason the separation was worth
extracting.

**The exponent accounting was verified by hand first and then in Lean, and it closes exactly.** Item
16 contributes `⟨L⟩^{-σ}`; item 17's prefactor contributes `⟨L⟩^{+1}`; together `⟨L⟩^{1-σ}`, which is
exactly the weight inside `Vsum`. Item 17's other factor `⟨M⟩` multiplies `𝒜(τ;k−ℓ,ξ−τℓ)` to give
`𝖡(τ;k−ℓ,ξ−τℓ)` (since `𝖡 = ⟨·⟩·𝒜`), which against `‖â(τ,k−ℓ)‖` is one fiber of `Φ^♯(τ,k−ℓ)`. The
`⟨τ⟩^b` on the left pairs with `𝒜(τ;ℓ,ℓτ)·‖ρ̂(τ,ℓ)‖` to form `ϱ(τ,ℓ)`. And `μ_w = ⟨τ⟩^{ν}(N₁+N₂)`
cancels the `⟨τ⟩^{-ν}` that both kernels carry, leaving `5^{b/2}` on branch `I'` and
`C_gap⟨w⟩^{sα}⟨t⟩^{-2}` on branch `II'` — precisely the two bounds for `⟨t⟩^b·e^{-θ_sΔ⟨K_ξ⟩^s}`
available there (`⟨t⟩ ≤ √5⟨τ⟩` with the exponent `≤ 0` on `I'`, item 18 on `II'`). Nothing is left
over in either direction, and `pointwise_majorant_core`'s proof needs exactly two algebraic
identities to see it: `⟨L⟩^{1−σ} = ⟨L⟩/⟨L⟩^σ` and `𝖡 = ⟨M⟩·𝒜`.

**Step 4's two branches are paid for by genuinely different mechanisms**, which is why the dichotomy
is stated separately. On `I'` the exponential is discarded (`≤ 1`, because `λ` is antitone on `[0,∞)`
so the exponent is `≤ 0`) and the whole cost is `⟨t⟩ ≤ √5⟨τ⟩`. On `II'` the exponential is the *only*
thing paying, through item 18, and `⟨τ⟩^b ≥ 1` absorbs the leftover. A formalizer who tried to handle
both branches with one argument would fail on either.

## Downstream users
`lem:P11-majorant`'s headline (item 22), and `thm:P11-easy` (item 23) through it.
