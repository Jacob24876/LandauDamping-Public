---
module_path: LandauDamping/Gevrey/Density/Lsum.lean
import_path: LandauDamping.Gevrey.Density.Lsum
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: production
source: p11-density-source-easy-terms
alignment:
  - label: lem:P11-lsum
    declaration: eLpNorm_Vsum_le
    status: proved
tags:
  - landau-damping
  - p11
  - gevrey
  - density-source
  - discrete-convolution
  - ennreal
---

# `lem:P11-lsum` — the `ℓ`-sum of the density source (P11 item 20's estimate)

## Main theorems
- `lweight`, `varrho0` — the `ℓ¹` weight and the density profile, each **extended by zero** off the
  punctured lattice `kstar`.
- `d_div_two_lt_qP`, `zero_le_qP` — the Cauchy–Schwarz exponent `(d+1)/2` is above the critical `d/2`,
  unconditionally in `d`.
- `latticeBracket_pos'` — `0 < ⟨ℓ⟩`.
- `rpow_neg_le_rpow_neg` — `x ↦ x^{-c}` is antitone on the positives for `c ≥ 0`.
- `mixedBracket_onLine_rpow_le` — **the weight split** `⟨ℓ,τℓ⟩^{1−σ} ≤ ⟨τ⟩^{−ν}·⟨ℓ⟩^{−(d+1)/2}`, and
  the only place `ℓ ≠ 0` is spent.
- `rpow_tsum_ofReal_latticeBracket_sq_eq` — the Cauchy–Schwarz constant **is** `latticeBracketConst`.
- `rpow_tsum_varrho0_sq_eq` — the zero-extended `ℓ²` mass of `ϱ` is exactly `g(τ)`.
- `tsum_lweight_le` — the weighted `ℓ¹` bound.
- `eLpNorm_Vsum_le` — **`lem:P11-lsum` (`eq:P11-lsum`), the deliverable.**

## Mathematical role
`Vsum` is a discrete convolution in the mode. Discrete Young `ℓ¹ ∗ ℓ² → ℓ²` moves the convolution onto
its two factors; Cauchy–Schwarz turns the weighted `ℓ¹` norm into `latticeBracketConst · ‖ϱ‖_{ℓ²}`
after the weight is split. The source calls this the composition of P05's atoms (b) and (c) and
nothing else, and that is what it is — once both atoms exist in the right carrier.

## Compatibility notes

**Two hypotheses of the blueprint's signature are absent, both strengthenings.** The blueprint carries
`(q) (hq)` and `h0 : 0 ≤ tau`. The exponent `q` is pinned to the concrete `(d+1)/2` (as the blueprint's
own faithfulness line instructs), so `hq : d/2 < q` is discharged internally by `d_div_two_lt_qP`
rather than assumed. And `0 ≤ τ` is not needed at all: `τ` enters only through `jbr`, and
`jbr_le_mixedBracket_onLine` holds at every real `τ`. The result is **hypothesis-free**.

**The estimate is `ℝ≥0∞`-native, and that is what made it short.** The two inputs are used in their
`ℝ≥0∞` forms from `Base/DiscreteYoungENN.lean`, not the `ℝ`-valued
`DiscreteConvolution.discrete_young_l1_l2` / `weighted_l1_le_latticeBracketConst_mul_l2` the blueprint
names in its `deps:`. Those carry `Summable` hypotheses that every object here fails to satisfy
syntactically — `Vsum`, `varrho`, `gfun`, `Phisharp`, `Phiflat` are all total `ℝ≥0∞` quantities — so
using them would have forced a case split on `gfun = ⊤` / `Phiflat = ⊤` with four degenerate branches
and `toReal` conversions throughout. The substitution changes nothing about the statement: the
constant is still literally `latticeBracketConst d ((d+1)/2)`, which **is** the `ℓ²` norm of the
Cauchy–Schwarz weight (`rpow_tsum_ofReal_latticeBracket_sq_eq` proves exactly that).

**Zero-extension is the `kstar`-to-`ℤ^d` crossing, and it is exact in both directions.** `Vsum` and
`gfun` sum over `kstar` while Young and Cauchy–Schwarz are stated over the whole group. Going up
(`Vsum ≤ ∑' over ℤ^d`) needs only `ENNReal.tsum_comp_le_tsum_of_injective` — an inequality suffices,
since `Vsum` is being bounded from above. Coming back down (`∑' varrho0² over ℤ^d = gfun²`) needs the
genuine equality, which is `tsum_subtype_eq_of_support_subset` against the zero-extension's support.
Contrast item 14, where the analogous relaxation could only be done *after* the pointwise estimate.

## Downstream users
`thm:P11-easy` (item 23), which spends this on the `dτ`-integrand of the nonlinear source.
