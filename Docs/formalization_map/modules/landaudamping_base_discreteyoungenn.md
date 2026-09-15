---
module_path: LandauDamping/Base/DiscreteYoungENN.lean
import_path: LandauDamping.Base.DiscreteYoungENN
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p11-density-source-easy-terms
tags:
  - landau-damping
  - p11
  - ennreal
  - discrete-convolution
  - young-inequality
  - cauchy-schwarz
  - promotion-candidate
---

# Discrete Young and Cauchy–Schwarz for `ℓ²` sequences, in `ℝ≥0∞`

## Main theorems
- `sq_iSup_le_iSup_sq` — `(⨆ g)² ≤ ⨆ g²` for a monotone family in `ℝ≥0∞`, with **no continuity
  input**: `ENNReal.iSup_mul` and `ENNReal.mul_iSup` are unconditional, so the square expands to
  `⨆_s ⨆_t g s · g t` and monotonicity replaces the pair `(s,t)` by the single index `s ⊔ t`.
- `le_sq_of_rpow_half_le`, `rpow_half_le_of_le_sq` — the two directions of `x^{1/2} ≤ y ↔ x ≤ y²`
  in `ℝ≥0∞`, used to move the estimate in and out of its rooted form.
- `tsum_mul_le_rpow_mul_rpow` — **Cauchy–Schwarz** `∑ f·g ≤ ‖f‖₂‖g‖₂` over a countable index,
  hypothesis-free.
- `tsum_sq_sub_right` — shift invariance of the `ℓ²` mass.
- `rpow_tsum_sq_tsum_le` — **discrete Young `ℓ¹ ∗ ℓ² → ℓ²`** over an arbitrary countable abelian
  group, hypothesis-free.

## Mathematical role
The `ℝ≥0∞` counterparts of two estimates the project already had over `ℝ`. Item 20 of P11 needs both,
and needs them in `ℝ≥0∞`.

## Compatibility notes

**Why `ℝ≥0∞` versions were written rather than the landed `ℝ` ones reused.** The `ℝ`-valued originals —
`AnalysisBase.DiscreteConvolution.discrete_young_l1_l2` and
`CylinderFourier.weighted_l1_le_latticeBracketConst_mul_l2` — both carry `Summable` hypotheses, while
every object P11 measures the density source with (`Vsum`, `varrho`, `gfun`, `Phisharp`, `Phiflat`) is
`ℝ≥0∞`-valued and **total** by design. Routing item 20 through them was priced first and rejected: it
needs a case split on `gfun = ⊤` / `Phiflat = ⊤`, four degenerate branches (each factor being `0`
against the other being `⊤`), and a `toReal` conversion with a finiteness side condition at every
step. In `ℝ≥0∞` there is nothing to assume — a divergent sum is `⊤` and the estimate is then trivially
true — so the two devices here are hypothesis-free and item 20 becomes a two-step composition.

**Where each Mathlib entry point sits.** Cauchy–Schwarz is `ENNReal.lintegral_mul_le_Lp_mul_Lq` at
`p = q = 2` over `Measure.count`, with `lintegral_count` translating `∫⁻ ∂count` into `∑'`. Young is
`ENNReal.tsum_eq_iSup_sum` for the inner sum, `sq_iSup_le_iSup_sq`, then
`ENNReal.finsetSum_iSup_of_monotone` to exchange the finite outer sum with the supremum, and finally
`FieldTrace.rpow_tsum_sq_finset_sum_le` (the finite `ℓ²` Minkowski inequality of item 11b) plus shift
invariance. No monotone-convergence theorem and no `Filter.Tendsto` argument appears anywhere.

**General-purpose, and staged for promotion.** Neither statement mentions Landau damping; both belong
beside `DiscreteConvolution.discrete_young_l1_l2` in `AnalysisBase`. The import of
`Base/GevreySymbol/MomentSum.lean` — for `enn_rpow_two`, `rpow_tsum_sq_finset_sum_le` and
`rpow_tsum_sq_const_mul`, which that file happens to carry because item 11b needed them first — is a
**placement artifact** of the order these files were written in, not a real dependency. On promotion
the three devices travel first and this file loses the import. Recorded in
`_formalization/analysisbase_promotion_ledger.md`.

## Downstream users
`lem:P11-lsum` (item 20), and `thm:P11-easy` (item 23) through it.
