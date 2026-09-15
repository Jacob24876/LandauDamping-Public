---
module_path: LandauDamping/Limit/GlobalData/QuadPairingSameExponent.lean
import_path: LandauDamping.Limit.GlobalData.QuadPairingSameExponent
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - p22
  - global-data
  - gevrey
  - pairing
  - same-exponent
---

# `LandauDamping/Limit/GlobalData/QuadPairingSameExponent.lean`

`Limit/GlobalData/QuadPairing.lean`'s two pairing splits, restated **at the single Gevrey exponent
`P.s`** and with the raw slot's Gevrey hypothesis removed entirely. Stage C of the R2 effort against
register entry `MATH-MAIN-same-exponent`.

## Main theorems

- `sobolevGevreyWeight_mul_add` — two Sobolev–Gevrey weights at a common radius multiply to one:
  `Ψ_{r,μ,s}·Ψ_{r',μ,s} = Ψ_{r+r',2μ,s}`.
- `exists_prod_norm_gevreyMul_everyRadius_exp_le` — the product majorant, with the **second** factor
  paying for all of the decay: `‖gevreyMul r x̂‖·‖gevreyMul r' ŷ‖ ≤ K·S·e^{−λ'⟨k,η⟩^{P.s}}` whenever
  `‖x̂‖ ≤ S` pointwise and `ŷ` has an envelope at every radius at `P.s`.
- `pairingSplit_gevreyMul_of_everyRadius` — `Limit.PairingSplit` at those hypotheses, plus fibrewise
  measurability of both slots.
- `summable_norm_integral_gevreyMul_of_everyRadius` — the mode-series half, with **no** measurability
  hypothesis.

## Mathematical role

`Limit.pairingSplit_gevreyMul_of_gevBound` and `Limit.summable_norm_integral_gevreyMul_of_gevBound`
ask for a Gevrey envelope on **each** of the two paired slots, at the larger exponent `P.sstar`, and
reach the pinned `Limit.exists_sobolevGevreyWeight_gevBound_exp_le` — which is false once the two
exponents agree (the counterexample is on `MATH-MAIN-same-exponent`). They spend the *first* factor's
decay and throw the second's away.

Both licence bundles of `Limit/GlobalData/` always pair a **raw** data slot `a α` against a slot that
is `S_ε`-**regularized** — a `Limit.sepsMoment`, a `Limit.sepsMomentTerm`, or a
`Limit.shearMulCoeff` built on one. The regularized slot carries an envelope at every radius
(`Limit.GevBoundEveryRadius P.s`, from `Limit.gevBoundEveryRadius_sepsMoment`), so reversing the
bookkeeping costs nothing and buys everything:

    ‖gevreyMul P t r x̂‖·‖gevreyMul P t r' ŷ‖ = (Ψ_{r+r', 2λ(t), P.s}·‖ŷ‖)·‖x̂‖ .

The whole product is beaten by `Limit.exists_sobolevGevreyWeight_everyRadius_exp_le` at order
`r + r'` and radius `2λ(t)` — both free — leaving the raw slot to contribute only a sup bound, which
is what the order-`0` polynomial envelope `Limit.EnvBound 0` already supplies everywhere in
`Limit/GlobalData/`. That is why `Limit.regQuadLicence_of_gevBound` now carries no Gevrey hypothesis
at all, and why nine of `Limit.QuadEstLicence`'s eleven analytic fields need none either.

`LDParameters.hs` is used nowhere in this file.

## Compatibility notes

- **The margin is pinned at `1` in the two consumer-facing lemmas.** `Limit.PairingSplit` and the
  mode-series summability are qualitative, so there is nothing to optimize; the product majorant
  keeps `λ'` free for a caller that wants a specific rate.
- **`sobolevGevreyWeight_mul_add` is general-purpose.** It is a pure identity about
  `CylinderFourier.sobolevGevreyWeight` and belongs beside `sobolevGevreyWeight_mono_sigma` /
  `_mono_lam` in `AnalysisBase`; it is kept here for the same reason
  `Density.sobolevGevreyWeight_mono_exponent` is, and its promotion is registered as
  `DEBT-R2-weight-mul-add`.
- **This module does not supersede `Limit/GlobalData/QuadPairing.lean`.** Its splits remain the right
  statement when *both* slots are regularized and a single `P.sstar` envelope is already in hand —
  `Limit.regQuadLicence_of_gevBound`'s `hSplitI` and `hSplitV` are exactly that, and nothing in the
  datum's exponent budget reaches them.
- **The constant depends on the data.** `K` is produced *from* `ŷ` at the radius the every-radius
  hypothesis is read at, so it cannot be hoisted outside `ŷ`; every consumer instantiates at a single
  datum.

## Downstream users

- `LandauDamping/Limit/GlobalData/QuadForcing.lean` — `regQuadLicence_of_gevBound`'s `hSplitO`.
- `LandauDamping/Limit/GlobalData/QuadEst.lean` — `quadEstLicence_of_gevBound`'s four `habs` and
  four `hsp` fields.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **No `alignment:` rows.** These are same-exponent forms of `Limit/GlobalData/QuadPairing.lean`'s
  own helpers, which carry no source label either; the labelled statements they serve carry their
  rows on the pages of the modules that state them.
- **`DEBT-R2-weight-mul-add`** — `sobolevGevreyWeight_mul_add` is owed to `AnalysisBase`.
- **`MATH-MAIN-same-exponent` is CLOSED (2026-09-04).** What this module left open when it was
  written -- `Limit.GevData.hingev` and the whole `Limit/Existence/Gevrey/` carrier chain it seeds
  -- moved to `P.s` in the entry's final stage, and the two-envelope forms recorded below are part
  of that stage.

## R2 — the two-envelope forms (`MATH-MAIN-same-exponent`, closed 2026-09-04)

The three declarations above spend the *regularized* slot's every-radius envelope and let the raw
slot drop its Gevrey hypothesis altogether. One pairing in the tree has no regularized slot: the
background row of `Limit/GlobalData/ForcingPair.lean`, whose second factor is `Limit.regBg`. Three
further declarations serve it, at the same single exponent `P.s`:

- `exists_norm_gevreyMul_sameExponent_exp_le` -- `Limit.norm_gevreyMul` followed by
  `Limit.exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le` at the weight radius `lam P t`,
  under the radius gap `lam P t < lam0`.
- `exists_prod_norm_gevreyMul_sameExponent_exp_le` -- the product majorant with only the **first**
  factor's decay spent, the second bounded by its own constant. This is the bookkeeping of the
  pinned `Limit.exists_prod_norm_gevreyMul_exp_le`, at one exponent; it needs a gap in each slot,
  unlike `exists_prod_norm_gevreyMul_everyRadius_exp_le` above.
- `pairingSplit_gevreyMul_of_gevBound_sameExponent` -- the same-exponent replacement for
  `Limit.pairingSplit_gevreyMul_of_gevBound`.

Both gaps are free at the call site: the solution slot's comes from
`Limit.gevWindowRadius P > lam P 0 >= lam P t`, and `Limit.regBg`'s is built at
`(lam P t + P.lam1)/2` because `Limit.gevBound_gradVCoeff_total` admits every radius below
`P.lam1`.
