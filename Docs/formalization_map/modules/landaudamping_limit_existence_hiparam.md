---
module_path: LandauDamping/Limit/Existence/HiParam.lean
import_path: LandauDamping.Limit.Existence.HiParam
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
  - continuity
---

# `LandauDamping/Limit/Existence/HiParam.lean`

P20b **Layer I4, part 3** — the parameter package of the graded Duhamel integrand. Blueprint item 23,
and the general-`beta` time-continuity it needs (risk **R-A3**, the packet's flagged hard item). This
is the single hypothesis package that `CoordSobolev.contDiff_intervalIntegral_of_iteratedCoordDerivX_bound`
(item 3) and `CoordSobolev.iteratedCoordDerivX_intervalIntegral` (item 5) consume, assembled once so
that Layer I5 never re-derives it.

## Main definitions

- `rhsMomentBound` — the order-indexed derivative bound `Bmom(n) = Top(T).Shat(n) + Low(T,n).Shat(n-1)`
  that items 3 and 5 take as their `B : N -> R`. It is *literally* the right-hand side of
  `Limit.momentBudget_ball`'s conclusion, so that item 28's ball estimate closes with no arithmetic
  between the two.
- `rhsMomentBound_nonneg` — nonnegativity of the above, from its two summands'.
- `rhsBound` — `rhsMomentBound` at the setup's own budget: the Duhamel integrand's order-indexed
  envelope, and the output class's Lipschitz budget in blueprint item 28. Exactly as at order `0`,
  the output's Lipschitz constant does not depend on the input's, which is why one `L` serves.
- `rhsBound_nonneg` — nonnegativity of the above.
- `sin_le_budget` — the datum's budget is dominated by the solution's, at every order: the graded
  counterpart of the landed `Limit.PicardSetup.sin_le`, read off the ball inequality by dropping its
  nonnegative elapsed term.

## Main theorems

- `continuousOn_shearPath`, `continuousOn_dtSymbol_path`, `continuousOn_sepsDerivSymbol_path` — the
  three atoms. The streaming symbol needs **no** `Nonlinear.dtSymbol_shift`: along a continuous
  frequency path `i(phi(s) - s.m)_j` is continuous in `s` for its own reasons, whatever the path. The
  landed order-`0` proof routes through `dtSymbol_shift` because it wants the symbol independent of
  the summation mode for the *estimate*; continuity does not need that.
- `continuousOn_shearDot_time` — **the common skeleton of `Existence/Continuity.lean`'s two
  `continuousOn_*_time` lemmas, with the sheared family made a time-dependent parameter.** Both terms
  of `eq:reg-profile` are instances at every multi-index, because `Limit.regBg` *is* a
  `Limit.shearDot` by definition and `Limit.regQuadMoment` is a Leibniz sum of `shearDot`s with
  time-independent coefficients.
- `continuousOn_regBg_time_gen` — the background term at every multi-index. A **strict**
  generalization of the landed `Limit.continuousOn_regBg_time`, which is stated only at
  `gradVCoeff f0 0` because its proof rewrites by `Limit.gradVCoeff_zero_apply`.
- `continuousOn_sepsMoment_momentOf`, `continuousOn_dtMoment_sepsMoment_momentOf` — `S_eps`'s moment
  and its streaming bracket, along a continuous frequency path. **This is where `RegIterHi.hlip` is
  spent** (through `RegIterHi.continuousOn_comp` at the lower index `delta - gamma`), and it is why
  `hlip` is a field of the graded class.
- `continuousOn_regQuadMoment_time` — the quadratic term at every multi-index; the general-`beta`
  analogue of the landed `Limit.continuousOn_regQuad_time`, which reaches only `beta = 0` through the
  collapse `regQuadMoment eps W t b 0 = regQuad eps W t (b 0)`. The outer Leibniz sum's coefficients
  are time-independent because its symbol factor is read at the **outer** frequency `(k, eta)`, which
  no shear touches.
- `continuousOn_regProfileRhs_time` — **item 23's continuity half at every multi-index**, i.e. the
  general-`beta` counterpart of the landed `Limit.continuousOn_regProfileRhsZero_time`. This is the
  whole of risk R-A3.
- `envBound_regProfileRhs_momentOf` — the Duhamel integrand's envelope at order `beta`, read at the
  total order: item 10 at the graded class's own data, then the collapse
  `rhsMomentEnvConst_le_of_order` from the multi-index constant to `rhsMomentBound`. Item 23's third
  conjunct is this with the weight dropped, and item 28's ball estimate is this fed to
  `Limit.envBound_intervalIntegral`; landing it once keeps the two consistent.
- `intervalIntegrable_regProfileRhs_momentOf` — the Duhamel integrand at order `beta` is
  interval-integrable on every window sub-interval, from continuity on the compact `Set.uIcc t0 t`
  alone. The graded counterpart of the landed `Limit.intervalIntegrable_regProfileRhsZero`.
- `paramPackage` — **blueprint item 23**, in the `Limit.RegIterHi` namespace. For a graded iterate in
  the class at the setup's own budget and any window time `t`, the three facts items 3 and 5 ask of
  the integrand on the integration range `Set.uIcc t0 t`: every fibre is `C^inf`; every `d_eta^beta`
  of it is continuous in the time; every `d_eta^beta` of it is bounded by `rhsMomentBound` at the
  total order, uniformly on the range and in the frequency.

## Mathematical role

Blueprint risk R-A3 asked whether the per-order time-continuity — the one part of the package with
no landed general-`alpha` counterpart — would cost 150–250 lines. **It did not, and the reason is
worth recording.** The blueprint's prediction that the `hlip`+`hfib` decomposition of
`RegIterZero.continuousOn_comp` "generalizes verbatim" is confirmed: it is already landed at index
`beta` as `RegIterHi.continuousOn_comp`, and it is the only nontrivial input. What did *not*
generalize is the pair of `continuousOn_*_time` lemmas themselves, both hard-specialized to
`alpha = 0`. Their general-`beta` re-run is **shorter** than the landed pair, because factoring the
shear out first (`continuousOn_shearDot_time`, one lemma serving both terms) removes the duplicated
`Finset`-sum bookkeeping the two landed proofs each carry, and because continuity along the shear
path needs no shear-invariance of the streaming symbol.

## Downstream users

Layers I5–I7 of blueprint Part A: item 26 (`momentOf_duhamelMapZero`), item 27
(`contDiff_duhamelMapZero_fibre`) and item 36 (`momentOf_picardLimitZero_hasDerivAt`, whose
interval-integrability and endpoint continuity come from the package's second conjunct).

## Compatibility notes

- **The blueprint targets item 23 at `Limit/Existence/HiClass.lean`; it is landed here instead**, one
  import above. Two reasons, neither mathematical: `HiClass.lean` is already at the
  one-idea-per-file size band, and the package is naturally stated at a `Limit.PicardSetupHi` — the
  object items 26–30 and 36 all carry — which lives in `HiSetup.lean` and therefore cannot be
  mentioned from `HiClass.lean`. The declaration is unchanged: still `Limit.RegIterHi.paramPackage`,
  in the `Limit.RegIterHi` namespace, with the three conjuncts the blueprint lists.
- **GATE P20b-E branch (E-i).** The continuity lemmas are stated on the window
  `Set.Icc (t0 - r) (t0 + r)`; the package is stated on `Set.uIcc t0 t` for a `t` in that window,
  reached by the landed `Limit.uIcc_subset_window` (the retired `uIcc_zero_subset_Icc` is not cited).
- **Role check (blueprint §2, risk R-A0), done by hand because a green build cannot do it.** The
  bound's absolute slot keeps the horizon `T` — `rhsMomentTop d _ q0 T _ _` and
  `rhsMomentLow d _ q0 T _ _ _` — and is reached from window membership through
  `Limit.abs_le_of_mem_window`, never through the elapsed radius. No elapsed factor appears in this
  file at all: the `r` of `Limit.envBound_intervalIntegral` enters one layer later, at item 28.

## Deferred tasks

None. Blueprint item 23 is closed by `RegIterHi.paramPackage`; risk R-A3 is retired.
