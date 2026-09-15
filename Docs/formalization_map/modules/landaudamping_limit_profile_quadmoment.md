---
module_path: LandauDamping/Limit/Profile/QuadMoment.lean
import_path: LandauDamping.Limit.Profile.QuadMoment
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: def:P15-eqn
    declaration: regQuadMoment
    status: proved
  - label: def:P15-eqn
    declaration: regQuadMoment_zero
    status: proved
  - label: lem:P00-Smap
    declaration: isVelocityMomentFamily_regQuadMoment
    status: partial
    source: p00-reg-vp-gwp
    divergence: "Conditional on the term-by-term differentiation license `hcomm` of `M5`: `d_eta^alpha`
      must commute with the shear product's lattice `tsum`, which is differentiation of an infinite
      series and needs a locally uniform summable bound on the derivatives (Mathlib's
      `contDiff_tsum` / `iteratedFDeriv_tsum`). Blueprint finding F5, resolved as `GATE-E(gamma)`;
      register entry `MATH-P10-shear-momentderiv`. The label itself names a norm bound on `X_*`,
      which this module does not prove -- see the two rows on
      `Docs/formalization_map/modules/landaudamping_limit_profile_moments.md` for that mismatch."
  - label: lem:P00-Smap
    declaration: isVelocityMomentFamily_shearDot_dtMoment
    status: partial
    source: p00-reg-vp-gwp
    divergence: "The vector-valued analogue of the landed `isVelocityMomentFamily_shearDot`, which
      covers the SCALAR shear only. It carries the same single license `hcomm` (term-by-term
      differentiation of the lattice sum) plus standing `ContDiff` regularity; the translation half
      of the argument is PROVED here, not assumed, from the landed
      `FieldTrace.iteratedCoordDerivX_translation` plus `iteratedCoordDerivX_dtMul`. As above, the
      cited label's own conclusion is an `X_*` norm bound this module does not prove."
  - label: lem:P00-Smap
    declaration: iteratedCoordDerivX_regQuad
    status: partial
    source: p00-reg-vp-gwp
    divergence: "The blueprint's displayed spelling of `M5`'s identification,
      `d_eta^alpha(regQuad) = i^{|alpha|} regQuadMoment`. Conditional on the same `hcomm` license as
      `isVelocityMomentFamily_regQuadMoment`; `regQuadMoment_zero` is stated separately and is
      unconditional, so no consumer's `alpha = 0` content depends on the license. Same label
      mismatch as above."
tags:
  - landau-damping
  - p10
  - p15
  - velocity-moments
  - gate-e
---

# `LandauDamping/Limit/Profile/QuadMoment.lean`

P10 item `M5`: `eq:reg-profile`'s quadratic term at every velocity moment, and the one residual the
packet does not close — `GATE-E`, the term-by-term differentiation license for the shear product's
lattice sum.

## Main definitions

- `regQuadMoment` — the quadratic term at every moment,
  `sepsMoment eps (fun beta => shearDot t F_eps[b_0] (dtMoment t (sepsMoment eps b) beta)) alpha`.
  Three named layers deep, **deliberately**: each layer has its own `_zero` `simp` lemma, so the
  `alpha = 0` collapse is three rewrites.

## Main theorems

- `regQuadMoment_zero` — the `alpha = 0` collapse `regQuadMoment eps W t b 0 = regQuad eps W t (b 0)`.
  **Unconditional**, and stated separately for exactly that reason: every consumer's `alpha = 0`
  content is therefore independent of `GATE-E`.
- `contDiff_dtMul_fiber`, `contDiff_Seps_fiber` — smoothness of the two velocity fibres the
  translation chain rule needs.
- `isVelocityMomentFamily_shearDot_dtMoment` — the **vector-valued** analogue of the landed
  `isVelocityMomentFamily_shearDot`: the moment class is closed under `shearDot` against a
  `D_t`-bracket, conditionally on `hcomm`.
- `isVelocityMomentFamily_regQuadMoment` — `M5`'s identification in moment-family form: `M3`, then
  the shear closure, then `M3` again.
- `iteratedCoordDerivX_regQuad` — the same identification in the blueprint's displayed spelling.
- `regQuadComm_of_field_eq_zero` — **nonvacuity of the license**: whenever the field coefficient
  vanishes, both sides of `hcomm` are `0`.

## Mathematical role

`eq:reg-profile`'s quadratic term is `S_eps(F_eps[f_eps] . D_t S_eps f_eps)` — three of the
blueprint's closure-table operations composed. `regQuadMoment` performs that composition on the
*moment families* rather than on the `alpha = 0` member, which is what makes
`RegProfileSolution.heqn` an explicit formula at every multi-index instead of a naming hypothesis.

## Downstream users

`Profile/Solution.lean` (`heqn`'s right-hand side), `Profile/Algebra.lean` and `Profile/Mild.lean`
(through `regQuadMoment_zero`), `Profile/Unreg.lean` (through
`isVelocityMomentFamily_shearDot_dtMoment`).

## Compatibility notes

- ⚠ **Unaffected by the 2026-08-22 `alpha`-range truncation of `RegProfileSolution`
  (GATE P20-B branch (B-gamma)) — measured, not assumed.** No declaration here takes a
  `RegProfileSolution`; every lemma takes the **full** `FieldTrace.IsVelocityMomentFamily` as an
  explicit hypothesis. What the truncation changes is the *supply*: the truncated
  `RegProfileSolution.hvel` no longer discharges these lemmas' `hb`/`hu` slots, and a consumer that
  wants them at a constructed solution must supply the full predicate itself —
  `Limit.isVelocityMomentFamily_momentOf` does, for a moment family generated by a single field.

- **`GATE-E(gamma)`, and exactly where it enters.** The identification
  `regQuadMoment = i^{-|alpha|} d_eta^alpha(regQuad)` needs `d_eta^alpha` to pass the shear
  product's lattice sum term by term. Termwise the content is free — `E` carries no `eta`-dependence
  and the shift is a translation — and **that half is proved here**, from the landed
  `FieldTrace.iteratedCoordDerivX_translation` plus `iteratedCoordDerivX_dtMul`. The interchange
  with the `l`-sum is differentiation of an infinite series and is carried as the named hypothesis
  `hcomm` on the identification lemmas of this module **alone**: not a field of
  `RegProfileSolution`, not a derived estimate. Register entry `MATH-P10-shear-momentderiv`.
- **Why the landed scalar lemma is not enough.** `Limit/CauchyRepair/Shear.lean`'s
  `isVelocityMomentFamily_shearDot` is stated for `shearDot t E (fun _ => a alpha)` — every component
  of the sheared family equal. `eq:reg-profile`'s quadratic term shears the genuinely
  `Fin d`-indexed `dtMoment t u beta`, so the vector analogue is proved here rather than cited. It
  carries the same hypothesis, under the same name, with the same content.
- **`ContDiff` regularity is standing data, not a license.** `hureg` / `hshearreg` are the `S3RegX`
  bundle's content, already carried by every consumer in this development, and
  `iteratedCoordDerivX` is total, so smoothness is genuinely needed rather than cosmetic.
- **Nonvacuity is exhibited, not asserted** (`run_acceleration.md` §8.4).
  `regQuadComm_of_field_eq_zero` shows `hcomm` holds whenever `F_eps[b_0] = 0` — in particular at
  the zero-mode data of `Profile/Solution.lean`'s `regProfileSolution_of_zeroMode`, where spatial
  homogeneity and `bareFieldCoeff_zero`'s `k_j` prefactor kill the field. This is why `GATE-D(b)`
  stops being optional.
- **Do not inline `regQuadMoment`.** Written as one expression the `alpha = 0` collapse stops being
  `simp` and `Profile/Mild.lean` breaks.

## Deferred tasks

- `hcomm` — register entry `MATH-P10-shear-momentderiv`. The route to discharging it is branch
  (beta) of the blueprint's `GATE-E`: derive it from the standing energy, using
  `bareFieldCoeff_l1_le_xlowNorm` (the field coefficients are `l^1` with weights) plus a sup bound
  on the moment fibres, feeding Mathlib's `iteratedFDeriv_tsum`. That would make this packet contain
  a genuine estimate for the first time, which is why it was not done here. Note also that
  `iteratedCoordDerivX` is a *coordinate* fold rather than `iteratedFDeriv`, and the landed
  `norm_iteratedCoordDerivX_le_norm_iteratedFDeriv` runs the wrong way, so even with
  `SmoothSeries` in hand the bound must be supplied at the coordinate fold.
