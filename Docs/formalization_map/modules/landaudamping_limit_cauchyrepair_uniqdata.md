---
module_path: LandauDamping/Limit/CauchyRepair/UniqData.lean
import_path: LandauDamping.Limit.CauchyRepair.UniqData
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15a-cauchy-repair
tags:
  - landau-damping
  - p15a
  - uniqueness
  - velocity-moments
  - field-estimate
---

# `LandauDamping/Limit/CauchyRepair/UniqData.lean`

What the uniqueness class hands the assembly. `Limit.UnregClass` carries size, regularity and
symmetry data at the intermediate Sobolev order `p_mid` (and the fibre bundle at two orders,
`DEBT-P19-mid-order-class`) about **one** solution. The assembly of
`thm:P15a-uniqueness` consumes something else: order-`q_0` data about the *difference* of two
solutions, mode-sum bounds on the *fields* those solutions generate, and bounds on the three
*brackets* (`grad_v f0`, `D_t`, and the lower-moment remainder) applied to them. This file performs
that translation, once.

## Main definitions

- `uniqMomentCount` — the crude multi-index count `#{alpha : |alpha| <= floor m}.d.(1 + floor m)`
  that every data-factor bound of Layer H-D carries: one factor for the `alpha`-sum, one for the
  `Fin d`-sum, and `1 + floor m` for the two-term price of a bracket
  (`||c_alpha|| + alpha_j||c_{alpha-e_j}||` with `alpha_j <= floor m`). Deliberately crude: nothing
  downstream is sharp in it, and it appears in no source constant.

## Main theorems

- `uniqMomentCount_nonneg` — positivity bookkeeping.
- `mem_multiIndexLeDeg_sub_single` — `|alpha - e_j| <= |alpha|`, so truncated `N` subtraction keeps a
  multi-index inside `multiIndexLeDeg` and every lower-moment remainder is indexed inside the
  `X_low` sum.
- `UnregProfileSolution.measFibre` — every velocity fibre of every moment of a solution is
  a.e.-strongly measurable: the `coeffMeasure`-level `hmeas` field, sliced by
  `CylinderFourier.aestronglyMeasurable_slice_of_coeffMeasure` (exactly, not merely a.e. in `k`,
  because counting measure has no nonempty null set).
- `hfin1`, `hbound1`, `hf0fin1`, `hf0bound1`, `hL2low` — the class's `p_mid` data descended one
  step, to order `q_0 + 1` for the four size/finiteness fields (through
  `q0_add_one_le_pmidOf` and `CauchyRepair/Order.lean`) and to the weight order `q_0` for the
  fibrewise `L^2` integrability. `hL2low` is the only one that is not pure order arithmetic:
  `sobolevGevreyWeight` *increases* with its Sobolev order, so the `p_mid` integrand dominates
  the `q_0` one pointwise and `Integrable.mono'` applies — which is why the class carries `hL2`
  at `p_mid` and not at `q_0`. `hS3` does **not** descend this way and is a second field; see
  register entry `DEBT-P19-mid-order-class`.
- `hfin0`, `hbound0`, `hf0fin0`, `hf0bound0` — the class at order `q_0`, i.e. the four order-`q_0`
  projections of the class's order-`q_0+1` data, via `CauchyRepair/Order.lean`. Namespaced under
  `UnregClass`, so a consumer writes `CU.hfin0 t`.
- `hf0measFibre` — fibrewise measurability of the equilibrium datum.
- `dim_half_lt` — `d/2 < q_0`, the one inequality the mixed-norm comparison needs.
- `M_nonneg` — `0 <= M`, forced by the class's own size bound at `t = 0`, `xlowNorm` being a sum of
  norms. Recorded because every domination step multiplies by `M`.
- `diff_isVelocityMomentFamilyOn`, `diff_S3RegX`, `diff_integrable`, `diff_meas`, `diff_measFibre`, `diff_fin1`, `diff_fin0` — the **difference family's** data: blueprint item 40 and its three
  siblings from `CauchyRepair/DiffFamily.lean`, instantiated at the two solutions, plus the two
  measurability forms and the two finiteness orders. This is what makes the *field* factor of the
  estimate `O(||h||_{X_low})` rather than `O(M)` — the whole reason the Groenwall is quadratic.
- `bareField_modeSums` — **blueprint items 20 and 21 at once**, for any family carrying the four
  order-`q_0` data: the `l^1_k` mode sum is `<= fieldSumConst d floor(m) 0 q_0 C_W gamma_W`
  times the family's `X_low` norm, and the `l^2_k(<k>^{q_0})` mode sum's square root is
  `<= fieldL2Const d floor(m) q_0 C_W gamma_W` times it. Stated per component `j`, which is exactly
  the per-slot shape `shearDot_vector_sobolevNormQ_le` asks for.
- `sum_sobolevNormQ_gradVCoeff_le` — **group (i)'s data factor**:
  `sum_alpha sum_j ||(grad_v f0-hat)_alpha^j||_{H^{q_0}} <= uniqMomentCount d P . M`, by
  `sobolevNormQ_gradVCoeff_le` termwise, `alpha_j <= floor m`, and the class's size bound one order
  up.
- `sum_sobolevNormQ_dtMoment_le` — **group (ii)'s data factor**:
  `sum_alpha sum_j ||(D_t c)_alpha^j||_{H^{q_0}} <= (1+t) . uniqMomentCount d P . M`. The extra
  `(1+t)` is planner finding **M1**: the streaming symbol is `i(eta - t.k)`, so its multiplier bound
  grows linearly in `t`, which the source's `|p(xi)| <= <xi>` drops. This is the one factor of
  `(1+t)` group (ii) contributes to the displayed `(1+t)^{q_0+2}`.
- `sum_sobolevNormQ_lowerMoment_le` — **group (iv)'s data factor**:
  `sum_alpha sum_j ||alpha_j h_{alpha-e_j}||_{H^{q_0}} <= uniqMomentCount d P . ||h||_{X_low}`. The
  lower-moment remainder carries no bracket at all, so its data factor is controlled by the
  *difference*'s own `X_low` norm — which is what makes group (iv) quadratic rather than linear
  (the source's `rem:P15a-vbeta-Jeps`, "one lower moment, no extra derivative").

## Mathematical role

Four groups of translation:

**Fibres.** Every landed product estimate wants its data fibrewise in `eta`, while a solution
carries the `coeffMeasure`-level form; the slicing lemma converts, exactly in `k`.

**Orders.** The class asserts finiteness and size only at the intermediate order
`p_mid = q_0 + d + 1` (`eq:P15-pmid`); `hfin1`/`hbound1`/`hf0fin1`/`hf0bound1` descend them to
`q_0 + 1` and `CauchyRepair/Order.lean`
descends both to `q_0`.

**Differences.** `CauchyRepair/DiffFamily.lean`'s four closure lemmas turn the two solutions'
regularity into the difference family's, which is what makes the field factor `O(||h||_{X_low})`.

**Brackets.** `sobolevNormQ_gradVCoeff_le`, `sobolevNormQ_dtMoment_le` and
`sobolevNormQ_natCast_mul_le` price the three brackets; summed over `|alpha| <= floor m` and over
`j` they give the three data-factor bounds above.

## Downstream users

`CauchyRepair/LinPairing.lean` (`bareField_modeSums` inside `sum_shear_pairing_le`) and
`CauchyRepair/Uniqueness.lean` (everything else — items 43-45).

## Compatibility notes

- Size statements are asserted on the horizon `Set.Icc 0 T`; regularity statements at every real
  `t`, because `U.a` is defined for every time.
- `uniqMomentCount` is a **crude** bound and deliberately so: a sharp count would have to
  distinguish `sum_alpha sum_j 1` from `sum_alpha sum_j alpha_j`, and no source constant is being
  matched (the source's `C` depends on `(d, q_0, C_W, gamma_W)` and on the horizon only).
- `bareField_modeSums` is a repackaging of two landed theorems and inherits both of their disclosed
  divergences (`MATH-P15a-aniso-Hq0` for the `l^2` half, and the `hq : d < 2 floor m` idiom for
  `ass:P01-params`); it adds none.
- `mem_multiIndexLeDeg_sub_single` duplicates `Gevrey/Background/Equilibrium/Bounds.lean`'s
  `sub_single_mem_multiIndexLeDeg` (three lines, different namespace). It is restated rather than
  imported to avoid pulling the Gevrey background layer into `Limit/CauchyRepair/`.

## Deferred tasks

- `PROM-P15a-shear`: `mem_multiIndexLeDeg_sub_single` belongs in `Base/MultiIndex.lean` beside
  `mem_multiIndexLeDeg` (and would then supersede the Gevrey copy); `uniqMomentCount` is a
  Landau-damping constant and stays. Not moved in this packet.
- The three data-factor sums are stated with `uniqMomentCount`'s crude count. If a later slice needs
  a sharp constant in `floor m`, they are the three declarations to revisit; nothing downstream of
  them is sharp.
