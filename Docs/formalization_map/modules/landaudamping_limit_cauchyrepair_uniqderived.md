---
module_path: LandauDamping/Limit/CauchyRepair/UniqDerived.lean
import_path: LandauDamping.Limit.CauchyRepair.UniqDerived
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15a-cauchy-repair
tags:
  - landau-damping
  - p15a
  - uniqueness
  - product-estimate
  - measurability
---

# `LandauDamping/Limit/CauchyRepair/UniqDerived.lean`

The four shape lemmas the uniqueness assembly runs on. Layer H-D's four groups — the `grad_v f0`
term, the `D_t`-of-background term, the top-order transport term and its lower-moment remainder —
differ only in *which* coefficient family is sheared. This file isolates what they share, so that
each group is then two lines of bookkeeping rather than a re-derivation.

## Main definitions

*(none — this file declares only theorems)*

## Main theorems

- `sum_mul_le_sum_mul_sum` — a sum of products is at most the product of the sums, for nonnegative
  families on a `Finset`: the diagonal of the double sum is a sub-family of the whole. **This is what
  turns `sum_alpha ||h_alpha||.D_alpha` into `||h||_{X_low}(sum_alpha D_alpha)`, hence what makes the
  pairing bound quadratic in `||h||_{X_low}`.**
- `jbr_le_one_add` — `<t> <= 1 + t` for `t >= 0`.
- `one_le_one_add`, `one_add_rpow_le_rpow`, `one_le_one_add_rpow` — the three elementary facts about
  `(1+t)^p` the domination needs.
- `sqrt_two_jbr_rpow_le` — **the single `t`-domination of the packet**: for `0 <= t`, `0 <= p` and
  `p + 1 <= r`, `(sqrt 2 <t>)^{p} <= (sqrt 2)^{p}(1+t)^{r}`, so every `t`-factor produced by items
  25, 31 and `sobolevNormQ_dtMoment_le` is dominated by the single power `(1+t)^{q_0+2}` that
  blueprint item 43 displays.
- `measurable_dtSymbol_fibre`, `measurable_gradVSymbol_fibre` — the two symbols are measurable in the
  velocity frequency at a frozen lattice point.
- `aestronglyMeasurable_dtMul_fibre`, `aestronglyMeasurable_dtMoment_fibre`, `aestronglyMeasurable_gradVCoeff_fibre` — the three brackets have a.e.-strongly measurable fibres
  when their data does. `shearDot_vector_sobolevNormQ_le` asks for its data fibrewise in `eta` while
  the solution carries product-measure measurability, so each bracket needs its own fibre lemma.
- `aestronglyMeasurable_shearDot_coeffMeasure` — **a shear product is a.e.-strongly measurable
  against `coeffMeasure d d`.** `Limit.aestronglyMeasurable_shearDot` gives the fibre at every `k`;
  `CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice` glues the fibres, which is
  legitimate because the lattice factor of `CoeffIndex d d` is countable and discrete. This is where
  register entry `MATH-coeffmeasure-fibrewise`'s bridge is spent.
- `sobolevNormQ_natCast_mul_le` — a natural-number multiple costs nothing:
  `sobolevNormQ_symbol_mul_le` at `n = 0`, packaged because the lower-moment remainder of the moment
  split is exactly of this shape.
- `weightedCoeffSq_dtMul_ne_top` — the streaming multiplier costs one order, at the `dtMul`
  spelling: the finiteness clause of `sobolevNormQ_symbol_mul_le` at `n = 1`, `C = 1 + |t|`, so the
  top-order transport shear's data factor is finite without unfolding.
- `sobolevNormQ_shearDot_vector_le_of_field_bounds` — **blueprint item 31 with the field factors
  already bounded and the mixed norm already traded**:
  `||<grad>^{q_0}(Phi.u)||_{L^2} <= 2^{q_0}(A + (sqrt 2 <t>)^{q_0} B S_{q_0}) sum_j ||u_j||_{H^{q_0}}`,
  with `S_{q_0} = latticeBracketConst d q_0` the constant of the `l^1_kL^2_eta <- H^{q_0}`
  comparison. Its right-hand side is a single number depending only on `(t, A, B)` times the plain
  `Fin d`-sum of Sobolev norms, which is the shape all four groups of item 43 consume.
  `Limit.l1L2Norm_le_sobolevNormQ` at `p := q_0` is what trades the mixed norm, and it is the **one
  place `d/2 < q_0` is spent**.

## Mathematical role

Three of item 43's four groups are instances of one statement, and this file is why. Without
`sobolevNormQ_shearDot_vector_le_of_field_bounds` each of groups (i), (ii) and (iv) would have to
re-run the two mode-sum bounds, the mixed-norm comparison and the `t`-domination; with it, each
supplies only the two field bounds `A`, `B` and the data sum, and
`CauchyRepair/LinPairing.lean`'s `sum_shear_pairing_le` handles the rest once.

`aestronglyMeasurable_shearDot_coeffMeasure` is the one place the new `AnalysisBase` bridge is
consumed. Every shear product is built from fibrewise data and
`Limit.aestronglyMeasurable_shearDot` is fibrewise, while the pairing side
(`abs_re_coeffPairing_le`, `memLp_coeffMeasure_of_tsum_lintegral_lt_top`) needs the product-measure
form — which is exactly what `MATH-coeffmeasure-fibrewise` records as missing and what this packet
supplied.

## Downstream users

`CauchyRepair/UniqData.lean` (the three bracket data sums use the `sobolevNormQ_*_le` prices and the
`mem_multiIndexLeDeg` bookkeeping), `CauchyRepair/LinPairing.lean` (all of it) and
`CauchyRepair/Uniqueness.lean` (the fibre-measurability lemmas, one per group).

## Compatibility notes

- `ht : 0 <= t` is needed **only** by the `t`-domination lemmas (`jbr t <= 1 + t` is false for
  `t < 0`); everything else holds for every real `t`.
- `sobolevNormQ_shearDot_vector_le_of_field_bounds` inherits blueprint item 31's unused `ht` and its
  disclosed divergence from the source (the anisotropic norms in place of the joint
  `H^{q_0}_{z,v}` Moser split, register entry `MATH-P15a-aniso-Hq0`); it adds none of its own.
- `sum_mul_le_sum_mul_sum` is stated for an arbitrary `Finset` and arbitrary nonnegative real
  families: no multi-index structure is used.

## Deferred tasks

- `PROM-P15a-shear`: `sum_mul_le_sum_mul_sum`, the four `(1+t)`-domination lemmas and
  `aestronglyMeasurable_shearDot_coeffMeasure` carry no Landau-damping object beyond `shearDot`
  itself, and belong with items 17-19 and 28-32 in the cross-repo batch. The bracket lemmas mention
  `dtMoment`/`gradVCoeff` and stay here. Not promoted in this packet.
- `MATH-coeffmeasure-fibrewise` closes with this packet: the forward bridge
  `CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice` is landed in `AnalysisBase`
  beside its converse `ae_slice_of_ae_coeffMeasure`, and
  `aestronglyMeasurable_shearDot_coeffMeasure` is its first consumer.
