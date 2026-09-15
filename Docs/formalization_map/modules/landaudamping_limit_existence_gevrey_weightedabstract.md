---
module_path: LandauDamping/Limit/Existence/Gevrey/WeightedAbstract.lean
import_path: LandauDamping.Limit.Existence.Gevrey.WeightedAbstract
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p13-density-bootstrap-improvement
tags:
  - landau-damping
  - r11
  - reg-profile
  - existence-theory
  - gevrey
  - envelope
  - sobolev-gevrey-weight
---

# `LandauDamping/Limit/Existence/Gevrey/WeightedAbstract.lean`

R11 **Part A, items A4–A5**: the weighted-envelope estimate of P20b's Layer G4, restated at a
**free** weight order, radius pair, Gevrey exponent and truncation degree, so that the initial
datum can spend it as well as the solution carrier.

`Gevrey/Weighted.lean` and `Gevrey/Fields.lean` prove

    ||d_eta^beta( Psi_{sigma+1, lam(tau), s}(k, .) . f(t,k,.) )(zeta)|| <= C . e^{-delta(tau) <k,zeta>^s}

and its two `L^p` consequences, hard-wired to the Sobolev order `sigma + 1` and to the radius pair
`(lam Pp tau, gevUpgradeRadius Pp tau)`. The datum class of `Limit.InitialClassAt` needs the same
estimate at the **datum's** order `sigma + b + 5` and at the radius pair `(lam', lambda_1)`, and
there is no cheap transfer between weight orders inside `FieldTrace.S3RegX` (its
`Integrable`/`MemLp` conjuncts are conditions on iterated coordinate derivatives). So the estimate
is stated once here at a free quadruple `(r, mu, lamBig, q)` and the datum reading is an
instantiation.

## Main definitions

- `gevGapAt` — `gap = (lamBig - mu)/2`, half the radius surplus. One half survives into the
  conclusion as stretched-exponential decay, the other absorbs the polynomial factor
  `<k,eta>^{r}`.
- `gevWeightedMomentConstAt` — the envelope times the polynomial absorption at rate `gap`,
  `Ghat . polyGevAbsorbConst r gap p`.
- `gevAbsWeightedDerivConstAt` — the Leibniz lead constant of
  `FieldTrace.norm_iteratedCoordDerivX_weightMul_le` times `#{|alpha| <= q}` copies of the
  weighted-moment constant.

## Main theorems

- `gevGapAt_pos`, `gevGapAt_nonneg`, `sub_gevGapAt_sub` — positivity and the bookkeeping identity
  `lamBig - gap - mu = gap` the absorption runs on.
- `gevWeightedMomentConstAt_nonneg`, `gevAbsWeightedDerivConstAt_nonneg` — the two constants'
  positivity lemmas.
- `weighted_gevBound_le_abstract` — **the workhorse**:
  `Psi_{r,mu,p}(k,eta) . ||b(k,eta)|| <= C . e^{-gap <k,eta>^p}` for any `b` carrying
  `Limit.GevBound lamBig p Ghat`. The two exponentials combine **at the same exponent**, so this is
  a pure radius gap and no Gevrey exponent is ever traded.
- `weighted_le_gevWeightedMomentConstAt` — the same with the surviving exponential discarded, i.e.
  a bound by a constant **independent of the mode `k`**. This is strictly more than a per-mode
  `BddAbove` needs.
- `pointwise_weighted_gevBound_le_abstract` — R11 item A4: the weighted-**derivative** bound, the
  Leibniz step followed by the workhorse termwise.
- `S3RegX_gevrey_of_gevBound_abstract` — R11 item A5: the three conjuncts of `FieldTrace.S3RegX`
  at the weighted fibre, with the `L^1`/`L^2` clauses dominated by
  `Limit.integrable_exp_neg_mixedBracket_rpow_chart` at rate `gap` and at rate `2 gap`.
- `integrable_weighted_sq_of_gevBound` — the squared pointwise bound integrated on the velocity
  fibre, at a **free** coefficient with continuity as the only regularity hypothesis. R11 item A7
  is this lemma at `b := f_in alpha`.
- `integrable_gevrey_of_gevBound_abstract` — the same at `b := Limit.momentOf C t alpha`.

## Mathematical role

### Why these are not instances of the landed forms, and vice versa

The landed `Limit.gevUpgradeRadius Pp tau = (3 lambda_1 + lam Pp tau)/4` spends its surplus over
the weight's radius in the ratio `2 : 1` — one `gevUpgradeGap` to the conclusion and a spare half
to the absorption — while the abstract statements here split the surplus evenly. At the same
radius pair the two conclusions therefore decay at different rates
(`(lambda_1 - lam)/2` against `3(lambda_1 - lam)/8`), so neither is a literal instance of the
other. Both are kept, and the landed names and statements are **unchanged**.

### Interval and regime

Every `d`; every weight order `r >= 0`; every radius pair `0 <= mu < lamBig`; every Gevrey
exponent `0 < p <= 1`; one field time `t` (the hypotheses are read at that time only, since
`Limit.momentOf C t` depends on `C` only through `C t`); the truncated multi-index range
`multiIndexLeDeg d q`. No `tau`, no `eps`, and no `LDParameters` field beyond what the caller
supplies.

## Downstream users

`LandauDamping/Limit/DatumRadius.lean` (R11 items A6–A9, the datum class at the reduced radius).

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- No source label of its own: this is the abstract form of P20b's items 52–54, whose labelled
  readings stay in `Gevrey/Weighted.lean` and `Gevrey/Fields.lean` and whose `alignment:` rows are
  on those pages.
