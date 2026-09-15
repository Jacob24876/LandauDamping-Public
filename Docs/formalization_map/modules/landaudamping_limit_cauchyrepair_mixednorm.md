---
module_path: LandauDamping/Limit/CauchyRepair/MixedNorm.lean
import_path: LandauDamping.Limit.CauchyRepair.MixedNorm
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
tags:
  - landau-damping
  - p15a
  - mixed-norm
  - minkowski
---

# `LandauDamping/Limit/CauchyRepair/MixedNorm.lean`

P15a Layer D: the `ℓ^1_k L^2_eta` mixed norm and the **dual** sheared Minkowski bound — the
coefficient-side content of blueprint finding M3's repair.

## Main definitions

- `l1L2Norm` — the mixed norm `sum_k ||a k||_{L^2_eta}`, `ℝ≥0∞`-valued so that it is total,
  matching `weightedCoeffSq`'s convention.

## Main theorems

- `l1L2Norm_def`, `l1L2Norm_nonneg`, `l1L2Norm_congr_ae`, `l1L2Norm_add_le` — the norm's
  elementary algebra; `_add_le` needs a.e.-strong measurability of both fibre families.
- `l1L2Norm_le_sobolevNormQ` — the `ℓ^2 -> ℓ^1` comparison `(l1L2Norm a).toReal <= S_p .
  sobolevNormQ p a` for any `p > d/2`. This is the `d/2` fixed orders the smooth factor of the
  product estimate pays, and both `grad_v f^0` (Schwartz) and `D_t S_{eps'} f_{eps'}` (order
  `sigma+1 >> q_0+d`) have them to spare.
- `mixedL2_le_l2_weight_mul_l1L2` — the dual sheared Minkowski bound: an `ℓ^2` lattice weight
  against `ℓ^1_k L^2_eta` data, where the landed `Nonlinear.ennMixedL2_enorm_shearConv_le` has an
  `ℓ^1` weight against `ℓ^2_k L^2_eta` data.
- `ennMixedL2_shearConv_l2_le` — the same bound stated **directly on the convolution sum** rather
  than on a field dominated by it. This is the form `lem:P15a-product` needs (it holds the
  convolution itself, not a majorant for it), and `mixedL2_le_l2_weight_mul_l1L2` is now a two-line
  corollary of it via `ennMixedL2_mono`.
- `ennMixedL2_add_le` — two-term Minkowski for `ennMixedL2` in `[0,∞]`. `lem:P15a-product` needs
  exactly this and no more: its majorant splits into two pieces closed by *different* engines — the
  `ℓ¹`-weighted `Nonlinear.ennMixedL2_enorm_shearConv_le` on the piece landing on the data, and
  `ennMixedL2_shearConv_l2_le` on the piece landing on the field — so the two must be recombined.
  Route: expand `(F+G)²`, push `∫⁻` and `∑'_k` through (both additive in `[0,∞]`), bound the cross
  term by Hölder at `p = q = 2` then discrete Cauchy–Schwarz.
- `ennMixedL2_tsum_le`, `tsum_shearWeight_reindex`, `ennMixedL2_shearWeightTerm` — `private`, the
  three steps of the bound above: countable subadditivity of `ennMixedL2` proved **without** a
  Minkowski inequality (bilinear expansion plus Cauchy–Schwarz in `[0,∞]`), the `l |-> k - l`
  reindex of the shear sum, and the exact factorization
  `ennMixedL2 (F m) = ofReal(sqrt(sum H^2)) . eLpNorm (Psi m) 2` by translation invariance in `eta`.
  The first is the promotion-worthy piece and should lose its `private` when promoted.

## Mathematical role

Blueprint finding **M3**: `eq:P15a-aniso-Hq0` is false as displayed, because the free-transport
pullback of a torus field is not square-integrable over `T^d x R^d`, so `lem:P15a-product`'s
symmetric Moser split has an infinite factor and is vacuous. The repair (GATE-A branch (i)) is an
**anisotropic** product estimate: Hölder in `z` at fixed `v`, then `L^2` in `v`, which on this
carrier pairs the field's `ℓ^2_k`-weighted mode sum against the smooth factor's `ℓ^1_k L^2_eta`
mixed norm. This file is that second factor and the Minkowski bound that consumes it. The repair
closes sub-gap (b) with **no** hypothesis on `gamma_W` beyond the standing `gamma_W >= 1`, in every
dimension — Coulomb at `d = 3` included — which the isotropic route cannot do (it needs
`gamma_W > d/2`, failing at `gamma_W = 1, d >= 2`).

## Downstream users

`Limit/CauchyRepair/Product.lean` — blueprint item 23 (`shearDot_sobolevNormQ_le`, the repaired
product estimate), **landed**, together with item 24 (`xlowNorm_shearDot_le`). It consumes
`ennMixedL2_shearConv_l2_le` on the field-side piece of the Peetre split and `ennMixedL2_add_le` to
recombine the two pieces, and `l1L2Norm` appears in the conclusion of both items. The companion
finiteness lemma `l1L2Norm_ne_top_of_weightedCoeffSq_ne_top` lives in `Product.lean` and belongs in
the same promotion batch as this file.

## Compatibility notes

- **No `alignment:` rows and no `source:`.** None of items 17–19 carries a source label: items 17
  and 19 are new objects the blueprint marks "new object; no source label", and item 18 has no
  `label:` field. The register entry that records why they exist is `MATH-P15a-aniso-Hq0`.
- `mixedL2_le_l2_weight_mul_l1L2` is proved **without any countable Minkowski inequality**, which
  neither repository has. The route is bilinear expansion plus Cauchy–Schwarz, entirely in
  `[0,∞]` where `tsum`/`lintegral` interchange is unconditional: `(sum_m F_m)^2 = sum_m sum_m' F_m
  F_m'`, then Tonelli, then `ENNReal.lintegral_mul_le_Lp_mul_Lq` fibrewise and
  `CylinderFourier.ennL2_tsum_mul_le` in `k`. The private `ennMixedL2_tsum_le` is that argument
  isolated, and it is the promotion-worthy piece.
- `_hΦm` is unused in `mixedL2_le_l2_weight_mul_l1L2`: the left-hand side is a `∫⁻` in `[0,∞]`, so
  `ennMixedL2_mono` needs no measurability of `Φ`. It is retained for statement fidelity to the
  blueprint and for interface parity with the landed
  `memLp_summable_and_mixedL2_le_of_enorm_le_shearConv`, and it is **underscored** rather than
  linter-suppressed. `ennMixedL2_shearConv_l2_le` carries only `hΨm`, which **is** used (the
  termwise factorization goes through `measurePreserving_sub_right`); its docstring said otherwise
  and named a hypothesis `hΦm` that its signature never had, corrected 2026-08-20.
- **Placement divergence from the blueprint:** the blueprint files items 17–19 into
  `CauchyRepair/Shear.lean`. They are here instead, because `Shear.lean` was already landed when
  they were written and because a separate file is what a promotion of exactly these three
  declarations needs. No mathematical consequence.
- Nothing here mentions a Landau-damping object: every statement is about `ennMixedL2` / `l1L2Norm`
  on `LatticeVec d -> EuclideanSpace ℝ (Fin d) -> ℂ` with an arbitrary shear vector. Promotion
  candidate beside `ShearSum.lean` in `AnalysisBase` — register entry `PROM-P15a-shear`, which also
  records the `MATH-lq` restatement (`l1L2Norm` is this repository's first mixed-norm `ℓ^q_k`
  object). Not promoted in this packet.

## Deferred tasks

- `PROM-P15a-shear`: promote `l1L2Norm`, `l1L2Norm_le_sobolevNormQ` and
  `mixedL2_le_l2_weight_mul_l1L2` (plus `ennMixedL2_tsum_le`, which should lose its `private`) to
  `AnalysisBase` beside `ShearSum.lean`, batched with `PROM-P10a-neumann`, `PROM-P10-scalars` and
  `PROM-P10-causalconv` in one cross-repo round trip.
