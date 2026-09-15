---
module_path: LandauDamping/Limit/Existence/HiLimit.lean
import_path: LandauDamping.Limit.Existence.HiLimit
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - moment-hierarchy
  - smoothness
---

# `LandauDamping/Limit/Existence/HiLimit.lean`

P20b **Layer I6** — the limit of the graded iteration. Blueprint items 31–34: the Picard limit's
velocity fibres are `C^inf` at every window time, its moments obey the same order-indexed budget as
the iterates', and it therefore lies in the graded class `Limit.RegIterHi`.

## Main theorems

- `contDiff_of_contDiff_chart`, `iteratedCoordDerivX_momentOf_chart` — the two chart helpers.
  The first transports smoothness *back* across the re-norming (keystone 1 is stated for maps out of
  `EuclideanSpace R (Fin d)`); the second reads `momentOf` backwards as a coordinate
  multi-derivative, which is the form keystone 1 and its evaluation companion consume.
- `summable_picardIterZero_diff`, `tsum_picardIterZero_telescope` — **item 31.** The limit is the
  datum plus the telescoping series of the increments. The partial sums are `a^{(n)} - a^{(0)}`
  (`Finset.sum_range_sub`), converging by the landed `Limit.tendsto_picardIterZero`; summability of
  the norms (geometric, ratio `P.hbase.theta <= 1/2`) upgrades that `Tendsto` to Mathlib's `tsum`,
  which is the form keystone 1 requires (risk R-A5).
- `norm_iteratedCoordDerivX_picardIterZero_diff`, `contDiff_picardIterZero_diff_euclid`, `summable_diffBudget_geometric` —
  the majorant package keystone 1 and its evaluation companion consume, assembled once from item 30.
- `contDiff_picardLimitZero_fibre` — **item 32, the packet's headline analytic step.** `ContDiff R inf`
  of the limit's velocity fibre. This is the input `DEC-P20-moment-construction` identified as
  missing, and with it `Limit.RegIterHi`'s new field `hsm` closes at the limit.
- `tendsto_momentOf_picardIterZero` — **where risk R-A6 is spent**, and it is one line of it: the
  evaluation companion `CoordSobolev.iteratedCoordDerivX_tsum_of_iteratedCoordDerivX_le` moves
  `d_eta^beta` through the telescoping series, after which the partial sums telescope back to the
  iterates' moments.
- `envBound_momentOf_picardLimitZero` — **item 33.** `le_of_tendsto'` against item 29's
  uniform-in-the-iterate envelope. No summation of constants: the budget is the same at every
  iterate, so the limit inherits *the same* budget, not a larger one.
- `momentOf_picardLimitZero_base_time` — item 34's addendum, the graded analogue of the landed
  `Limit.picardLimitZero_base_time`. Item 37's pinning conjunct needs it.
- `regIterHi_picardLimitZero` — **item 34.** `hsm` is item 32, `henv` item 33, `hlip` by
  `le_of_tendsto'` on item 29's Lipschitz field at each order.

## Mathematical role

Mathlib has no "uniform limit of smooth maps is smooth", and its `UniformLimitsDeriv` concludes
nothing above `HasFDerivAt`. So the limit is written as a telescoping **series** and keystone 1
converts item 30's per-order geometric bound on the increments into `C^inf` of the sum. Item 30's
ratio is the *constant* `3/4`, so the majorant `u n i = Shat_delta(n) . (3/4)^i` is summable in the
**iterate** index at each fixed order — exactly, and only, what the keystone asks for.

## Compatibility notes

- **Risk R-A6, discharged upstream.** Item 33 needs the *value* of `d_eta^beta` of the limit, not
  just its existence. The blueprint flags that getting there from Mathlib's
  `iteratedFDeriv_tsum_apply` needs the **evaluation** direction of the Frechet/coordinate bridge,
  not the norm direction. That is now landed once and for all beside the keystone, as
  `CoordSobolev.iteratedCoordDerivX_tsum_of_iteratedCoordDerivX_le` — under identical hypotheses.
  With it, item 33 is a telescoping identity plus `le_of_tendsto'`, and no multilinear bookkeeping
  appears in this file at all.
- No new smallness condition: the limit inherits the iterates' budget verbatim, because the budget
  is already uniform in the iterate index.
- No `alignment:` rows: blueprint items 31–34 all carry `label:—`. The limit is a construct of the
  existence proof.

## Downstream users

`Limit/Existence/MomentEqn.lean` (Layer I7).

## Deferred tasks

None of its own.
