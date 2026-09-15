---
module_path: LandauDamping/Gevrey/Density/Splitting.lean
import_path: LandauDamping.Gevrey.Density.Splitting
namespace: LandauDamping
dependency_layer: Kinetic
status: production
source: p11-density-source-easy-terms
alignment:
  - label: def:P11-frequencies
    declaration: HLregion
    status: partial
    divergence: the region is a `Prop`-valued predicate on `(k, l, tau, xi)` and carries **no**
      `LDParameters` argument, because no parameter enters its definition; the blueprint's signature
      had a dead `P` slot. Correction C1 is in the signature - the region is defined at the
      integration variable `xi`, never at `eta = kt`.
  - label: def:P11-frequencies
    declaration: LHregion
    status: partial
    divergence: as `HLregion`, the mirror region, with no `LDParameters` argument.
  - label: def:P11-split
    declaration: HHregion
    status: partial
    divergence: spelled as the conjunction of the two negations rather than as the source's
      two-sided comparability display; the two are the same set, and only `lem:P11-partition` is
      ever used downstream (correction C2).
  - label: lem:P11-partition
    declaration: indicator_LH_add_indicator_HH
    status: proved
  - label: eq:P11-KM
    declaration: mixedBracket_le_three_mul_of_not_HL
    status: proved
  - label: lem:P11-transfer
    declaration: symbolA_le_of_not_HL
    status: proved
  - label: lem:P11-prefactor
    declaration: norm_sub_smul_le_two_mul
    status: proved
  - label: lem:P11-field
    declaration: norm_fieldSymbol_le_of_sup
    status: proved
  - label: eq:P11-alpha
    declaration: alphaP11
    status: proved
  - label: eq:P11-timegap
    declaration: Cgap
    status: proved
  - label: lem:P11-timegap
    declaration: jbr_rpow_mul_exp_gap_le
    status: partial
    divergence: `a < s` is carried as an explicit hypothesis `has` rather than read off the
      parameter hierarchy, because `LDParameters` does not contain it (`LBL-P11-a-lt-s`); this is
      the source's own `N6` instruction ("until then P11's statements carry `a < s` explicitly")
      and not a weakening of the inequality.
tags:
  - landau-damping
  - p11
  - density
  - frequency-splitting
  - gevrey
  - schur-preparation
---

# The frequency splitting, the weight transfer and the prefactor (P11 items 15, 16, 17)

## Main definitions
- `HLregion` — **`def:P11-frequencies`**, high-`L`/low-`M`: `⟨k−ℓ, ξ−τℓ⟩ < ½⟨ℓ, τℓ⟩`. This is the
  piece P11 does **not** bound; it is P12's `T_HL` (`MATH-P11-THL`).
- `LHregion` — the mirror region `⟨ℓ, τℓ⟩ < ½⟨k−ℓ, ξ−τℓ⟩`.
- `HHregion` — **`def:P11-split`**, neither: the two brackets comparable within a factor `2`.

## Main theorems
- `not_HL_and_LH` — `HL` and `LH` are disjoint: `⟨M⟩ < ½⟨L⟩` and `⟨L⟩ < ½⟨M⟩` force `⟨M⟩ < ¼⟨M⟩`
  against `⟨M⟩ ≥ 1`. This is what keeps the indicator sum from ever being `2`.
- `not_HL_iff` — the complement of `HL` is `LH ∪ HH`.
- `indicator_LH_add_indicator_HH` — **`lem:P11-partition` (`eq:P11-partition`)**:
  `1_{LH} + 1_{HH} = 1_{HL^c}`. **Correction C2 made usable** — after it no later item mentions
  `LH` or `HH`, and item 16 can be stated with the single hypothesis `¬ HLregion …`.
- `mixedBracket_le_three_mul_of_not_HL` — **`eq:P11-KM`**: off `HL`, `⟨k,ξ⟩ ≤ 3⟨k−ℓ, ξ−τℓ⟩`, by
  the *triangle* inequality (not Peetre) plus `⟨L⟩ ≤ 2⟨M⟩`.
- `symbolA_le_of_not_HL` — **`lem:P11-transfer` (`eq:P11-transfer`)**: for `0 ≤ τ ≤ t`, off `HL`,
  `𝖠(t;k,ξ) ≤ 3^σ·(𝖠(τ;ℓ,τℓ)/⟨ℓ,τℓ⟩^σ)·𝖠(τ;k−ℓ,ξ−τℓ)·e^{−3^{−s}(λ(τ)−λ(t))⟨k,ξ⟩^s}`.
- `norm_sub_smul_le_two_mul` — **`lem:P11-prefactor`**: `‖ξ − τk‖ ≤ 2⟨ℓ,τℓ⟩⟨k−ℓ,ξ−τℓ⟩` for
  `ℓ ≠ 0`, `τ ≥ 0`. **This is where `lem:P11-bracket`(vi) and hence `ℓ ≠ 0` are spent**; the bound
  is false at `ℓ = 0`.
- `norm_fieldSymbol_le_of_sup` — **`lem:P11-field` (`eq:P11-HW`)**: `‖Ê(ℓ)‖ ≤ C_W‖ρ̂(ℓ)‖` from
  `(H_W)` in the form `sup_{ℓ≠0}|ℓ|‖Ŵ(ℓ)‖ ≤ C_W` alone.

- `alphaP11`, `alphaP11_pos`, `sub_mul_alphaP11` — **`eq:P11-alpha`**: `α = (b+2)/(s−a)`, its positivity, and the identity `(s−a)α = b+2` that forces the exponent − kept as a named lemma so no later Schur bound re-derives it.
- `two_mul_jbr_le_mul_sqrt_five` — `2⟨t⟩ ≤ t√5` for `t > 2`, i.e. `t/⟨t⟩ ≥ 2/√5`; the step that
  removes the last `t` from the time-gap lower bound. Content: `4(1+t²) ≤ 5t²`.
- `lam_sub_ge_const_mul` — **step 1**: `λ(τ) − λ(t) ≥ (aδ/(4√5))⟨τ⟩^{−a}` for `t > 2`,
  `0 ≤ τ < t/2`, from the landed `lam_sub_ge_timegap_quarter` (whose `1 ≤ t` gate `t > 2` supplies).
- `jbr_div_le_mixedBracket_shift` — **step 2**: `⟨k, tk−w⟩ ≥ ⟨t⟩/(√2⟨w⟩)`, from Peetre at the
  split `(k,tk) = (k,tk−w) + (0,w)` and `lem:P11-bracket`(v); `k ≠ 0` is spent here.
- `Cgap`, `Cgap_pos` — **`eq:P11-timegap`'s constant** `(α/e)^α·3^{sα}·(aδ/(4√5))^{−α}·2^{sα/2}`,
  one factor per step.
- `jbr_rpow_mul_exp_gap_le` — **`lem:P11-timegap` (`eq:P11-timegap`)**:
  `⟨t⟩^b·e^{−3^{−s}(λ(τ)−λ(t))⟨k,tk−w⟩^s} ≤ C_gap·⟨w⟩^{sα}·⟨t⟩^{−2}` on the far branch
  `0 ≤ τ < t/2`, `t > 2`.

## Mathematical role
Layer C of the density source: the three-way split of the `ℓ`-sum, and the two pointwise
inequalities that turn the split into an estimate. The transfer is the hinge — it moves the
bootstrap symbol from `(t; k, ξ)` to a product of symbols at the earlier time `τ`, at polynomial
cost `3^σ` and **no Gevrey constant** (`rem:P11-one-lemma`), and it *keeps* the residual gain
`e^{−3^{−s}Δ⟨k,ξ⟩^s}`. That residual is the packet's whole source of time decay, and item 18
converts it into `⟨t⟩^{−2}` — the packet's **only** source of polynomial decay in `t`.

**The `−2` is forced, not chosen.** `α = (b+2)/(s−a)` is exactly the exponent for which
`b + aα − sα = b − (s−a)α = b − (b+2) = −2`. `sec:P11-machine`(5) records that the first draft used
`α = (b+1)/(s−a)`, which passes the **row** Schur supremum of `lem:P11-time-schur-kernels` and
**fails the column** one because `∫_{2τ}^∞⟨t⟩^{−1}dt` diverges. The two Schur directions are
separate items (21) and must not be collapsed.

## Compatibility notes
**`(H_W)` is correction C3 and the hypothesis is strictly weaker than the repository's other
copy.** `norm_fieldSymbol_le_of_sup` assumes only `sup_{ℓ≠0}|ℓ|‖Ŵ(ℓ)‖ ≤ C_W`, whereas the landed
`LandauDamping.norm_fieldSymbol_le_mul_norm` (`Gevrey/Background/Field.lean`) reaches the same
conclusion from P07's `ass:P07-W` decay `‖Ŵ(k)‖ ≤ C_W|k|^{−(1+γ_W)}`. That hypothesis implies this
one and is not implied by it, so the two are not duplicates: the version here is the general one
and is the one P11's statements carry. The landed one additionally covers `k = 0`, which P11 does
not need (the `ℓ`-sum is over `ℓ ≠ 0`).

**The three region predicates dropped the blueprint's `LDParameters` argument.** No parameter
occurs in any of the three definitions, so the slot would have been dead weight on every call
site; the probe carried no `P` either. Recorded as a `divergence:` on each row since it is a
signature change from the approved blueprint.

⚠ `TOOL-estimate-lint-bracket`: two of that server's bracket rules are false under this project's
`⟨x⟩ = (1+|x|²)^{1/2}` convention. Items 16 and 17 are bracket inequalities and neither is closed
by citing the linter.

## Downstream users
`lem:P11-timegap` (item 18) consumes the transfer's residual gain; `lem:P11-majorant` (item 22)
consumes all four theorems. Neither is landed — see `MATH-P11-slice2`.

## Deferred tasks
`MATH-P11-slice2`: items 19, 20, 21, 22, 23 of the P11 blueprint are not built. Item 21 is
buildable against what is landed; items 19, 20, 22 and 23 additionally need `lem:P11-sup`
(items 11a-11b), which is `MATH-P11-symbolderiv` — itself now blocked on
`MATH-coordderiv-leibniz`.
`MATH-P11-THL`: the `HL` region defined here is the one P11 deliberately does not bound.
