---
module_path: LandauDamping/Limit/CauchyRepair/VectorProduct.lean
import_path: LandauDamping.Limit.CauchyRepair.VectorProduct
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15a-cauchy-repair
tags:
  - landau-damping
  - p15a
  - product-estimate
  - anisotropic
  - minkowski
---

# `LandauDamping/Limit/CauchyRepair/VectorProduct.lean`

P15a Layer H-A: the product estimate `lem:P15a-product` at **the shape the profile difference
equation actually has**. The landed `CauchyRepair/Product.lean` states it for the *scalar* shear
`shearDot t E (fun _ => g)` — every `Fin d` component of the sheared factor the same field —
whereas every term of `Limit.unreg_diff_hasDerivAt` is genuinely `Fin d`-indexed
(`shearDot t E (gradVCoeff f0 alpha)` carries `eta_j` in slot `j`, `shearDot t E (dtMoment t c alpha)`
carries `dtSymbol ... j`). Blueprint finding **N3**: no landed estimate applied to any term of that
equation. The repair is mechanical — decompose into `d` single-slot scalar shears and apply the
Peetre split to each — and it costs no constant and no hypothesis.

## Main definitions

- `singleField` — the `j`-th slot of a lattice field coefficient family with every other slot
  zeroed, `singleField E j (l) j' = if j' = j then E(l)_j else 0`. The vector shear is the
  `Fin d`-sum of the scalar shears against these.

## Main theorems

- `singleField_apply`, `sum_singleField_mul` — unfolding, and the termwise collapse of the
  `j'`-sum against a factor independent of `j'` (the shape both the shear and its summability slot
  have).
- `sum_norm_singleField` — **no constant is lost**: the `l^1`-in-`j` factor both landed engines
  consume, at the single-slot family, is *exactly* `||E(l)_j||`.
- `shearDot_singleField` — the scalar shear against a single-slot family is the plain
  `l`-convolution of that slot.
- `shearDot_eq_sum_singleField` — blueprint item 29, the decomposition
  `(Phi.u)^(k,eta) = sum_j (Phi_j . u_j)^(k,eta)`. The fibrewise summability hypothesis is what makes
  the identity **true**, not merely provable: `shearDot` is a `tsum`, so on a non-summable family
  both sides are Mathlib's junk value `0`.
- `sobolevNormQ_finsetSum_le` — blueprint item 30, subadditivity of `sobolevNormQ` over a `Finset`
  at the sharp constant `1`, by `Finset.induction` off `sobolevNormQ_add_le`. Both hypotheses are
  needed and sit where the landed two-term form puts them; see Compatibility notes for the
  hypothesis-shape divergence from the blueprint's display.
- `ennMixedL2_finsetSum_le` — Minkowski for `ennMixedL2` over a `Finset`, the two-term
  `ennMixedL2_add_le` iterated. Unconditional except for a.e.-measurability of the fibres (which
  the underlying Hoelder step needs); both sides may be `top`.
- `aestronglyMeasurable_coeffFinsetSum`, `mixedCoeffUncurry_sum_insert`, `weightedCoeffSq_coeffFinsetSum_ne_top` — the three bookkeeping steps of item 30's
  induction: `Finset.aestronglyMeasurable_sum` through the currying bridge, the `insert` splitting
  identity, and closure of finiteness under a `Finset` sum via the base's
  `weightedCoeffSq_add_ne_top` (which **already exists** in `AnalysisBase`, so the blueprint's
  possible 15-line prerequisite was not needed — see Deferred tasks). The first and third **lost
  their `private` at the P18 landing** so that `Limit/Smoothing/MomentSum.lean` could price the
  `Finset.Iic` Leibniz sum of `Limit.sepsMoment`, whose summands are not fields this module knows
  about; the alternative was a second copy of the same two-line induction, which is the duplication
  `run_acceleration.md` §1.3 records. `mixedCoeffUncurry_sum_insert` is still `private`, having no
  outside consumer.
- `ennMixedL2_le_of_peetre_majorant` — **public** (see Compatibility notes), the two-engine assembly at a scalar lattice
  weight `c`: anything dominated pointwise by the Peetre-split majorant of `c` obeys the product
  right-hand side. Both engines are the landed ones —
  `Nonlinear.ennMixedL2_enorm_shearConv_le` (`l^1` lattice weight against the *weighted* field
  `sobolevWeightedField q_0 g`) and `ennMixedL2_shearConv_l2_le` (`l^2` lattice weight against the
  unweighted `g`, output in `l1L2Norm`) — recombined by `ennMixedL2_add_le`. The landed scalar
  estimate is its instance at `c(l) = sum_j ||E(l)_j||` and the vector estimate is its instance at
  `c(l) = ||E(l)_j||`, one slot at a time.
- `peetre_vector_rhs_slot_nonneg`, `peetre_vector_rhs_nonneg` — nonnegativity of one slot of item
  31's right-hand side, and of the whole `Fin d`-sum. Named because both the `R>=0 inf`-level bound
  (which converts the sum with `ENNReal.ofReal_sum_of_nonneg`) and its real-valued corollary need
  them.
- `ennMixedL2_shearDot_vector_le` — **item 31 at the `R>=0 inf` level**, the majorant bound out of
  which both item 31 and its finiteness companion are read off. Everything analytic in item 31
  happens here, in `[0, inf]`, where there are no junk branches; the two real-valued consequences
  differ only in which fact they extract from `ENNReal.ofReal`-boundedness. Keeping it in the
  interface is what lets `CauchyRepair/Finiteness.lean` conclude
  `weightedCoeffSq (sobolevWeight q_0) ... != top` for a vector shear without restating item 31.
- `shearDot_vector_sobolevNormQ_le` — **blueprint item 31**, the vector-shear product estimate:
  `||<grad>^{q_0}(Phi.u)||_{L^2} <= sum_j 2^{q_0}[(sum_l ||E(l)_j||)||<grad>^{q_0}u_j||_{L^2}
  + (sqrt 2 <t>)^{q_0}(sum_l(<l>^{q_0}||E(l)_j||)^2)^{1/2}||u_j||_{l^1_k L^2_eta}]`, with each
  slot's field factor measured by its own two mode sums and the same `peetreConst q_0 = 2^{q_0}`.
- `xlowNorm_shearDot_vector_le` — blueprint item 32, item 31 summed over the velocity-moment
  multi-indices `|alpha| <= floor m`, exactly as `xlowNorm_shearDot_le` sums item 23. **The double
  sum is deliberately not collapsed into a product**: the `j`-sum's factors depend on `alpha`
  through `u alpha j`, and the collapse becomes available only after the field factors are
  discharged (blueprint items 36-38), which is where the landed `xlowNorm_shearDot_le`'s
  single-product shape comes from.

## Mathematical role

`prop:P15a-cauchy-repaired`'s and `thm:P15a-uniqueness`'s Groenwall consumes an `xlowNorm` bound on
each term of the profile difference equation. The three terms of `unreg_diff_hasDerivAt`'s
conclusion are vector shears; this file is what makes the landed anisotropic product estimate apply
to them. Everything upstream (the Peetre split, the two sheared Minkowski engines, the `l^1_kL^2_eta`
mixed norm, the `ennMixedL2`/`weightedCoeffSq` dictionary) is reused verbatim — this layer adds only
the `Fin d`-decomposition.

Blueprint finding **N3** also records the general lesson, on register entry
`MATH-P10-shear-momentderiv`: `shearDot`'s scalar specialization has now blocked two consumers in
two packets (at the identity level in P10, at the estimate level here), so the vector form should be
the default for any future `shearDot` lemma. `shearDot_vector_sobolevNormQ_le` and
`xlowNorm_shearDot_vector_le` are the estimate-level analogue of
`isVelocityMomentFamily_shearDot_dtMoment`.

## Downstream users

Blueprint items 43-46 (`unreg_lin_pairing_le`, `unreg_cauchy_stability`, `unreg_uniqueness`) —
P15a Layer H-D, not yet landed — and, under GATE-H3(B), item 51's regularized analogue.
`sobolevNormQ_finsetSum_le` has no consumer in this file (see Compatibility notes) and is landed
for item 43, which splits each difference-equation term into pieces of known finiteness.

## Compatibility notes

- **`ennMixedL2_le_of_peetre_majorant` was made public and item 31 was split into an
  `R>=0 inf`-level bound plus a thin descent, in the P15a Layer H-D pass.** Neither change touches
  item 31's or item 32's statement, so no `alignment:` row changes; the reason is that
  `sobolevNormQ` is a `toReal` and the descent discards finiteness of the left-hand side, which is
  what `abs_re_coeffPairing_le` needs on **both** slots. The companions live in
  `CauchyRepair/Finiteness.lean` (register entry `MATH-P15a-uniqueness-assembly`, blocker 1).

- **The `Fin d`-split is performed on the `ennMixedL2` carrier, not on `sobolevNormQ`, and the
  landed scalar estimate is therefore not cited.** The obvious route — item 29, then item 30, then
  `shearDot_sobolevNormQ_le` `d` times — does not close, and the obstruction is the one
  `Product.lean`'s page already flags ("Items 23-24 do not assert `!= top` for their left-hand side.
  Layer H is where that becomes load-bearing"). `sobolevNormQ` is a `toReal`, so the real-valued
  triangle inequality needs *finiteness* of each summand, and each summand here is a sheared
  convolution whose functional the landed estimate does not bound away from `top` (a `toReal` bound
  is vacuous on that branch). Running the split one level down, where there are no junk branches,
  needs no finiteness of the shears at all; the private `ennMixedL2_le_of_peetre_majorant` is the
  shared core, and the descent to `ℝ` happens exactly once, at the end.
- **Hypothesis-shape divergence from the blueprint's display, in two places, disclosed.** The
  blueprint states `sobolevNormQ_finsetSum_le`'s measurability slot fibrewise
  (`forall i, forall k, AEStronglyMeasurable (a i k) volume`); the landed form is the
  `coeffMeasure`-level `AEStronglyMeasurable (mixedCoeffUncurry (a i)) (coeffMeasure d d)`, which is
  what the dep `sobolevNormQ_add_le` consumes and what every landed carrier states
  (`UnregProfileSolution.hmeas`, `RegProfileSolution.hmeas`, `ScatteringData`). **No
  fibrewise-to-product bridge for `coeffMeasure = count (x) volume` exists in either repository**, so
  the fibrewise form is not usable at that dep. This is a change of hypothesis shape, not of
  strength. (Items 31-32 keep the blueprint's fibrewise shape, because their deps —
  `aestronglyMeasurable_shearDot` and the two `ennMixedL2` engines — are all fibrewise.)
- **One declaration beyond the blueprint's four for item 28**: `sum_singleField_mul`, the termwise
  `j'`-collapse. It is used three times (in `shearDot_singleField`, in item 31's summability slot
  for `aestronglyMeasurable_shearDot`, and implicitly through the first), and factoring it out is
  what keeps the `simp only [singleField_apply, ite_mul, ...]` incantation in one place.
- **`ht : 0 <= t` is carried and unused** in items 31-32, for interface fidelity with the landed
  `shearDot_sobolevNormQ_le` / `xlowNorm_shearDot_le`; `jbr t = <t>` is even. Item 31 carries
  `set_option linter.unusedVariables false in` for that reason and that reason only.
- **`1 <= q_0` and `l1L2Norm (u j) != top` are derived, not assumed**, exactly as in `Product.lean`:
  `LDParameters.hd` gives `1 <= d` and `q0Admissible` gives `d < q_0`, hence both `1 <= q_0` and
  `d/2 < q_0`, and the latter feeds `l1L2Norm_ne_top_of_weightedCoeffSq_ne_top`.
- **The two mode summabilities are per slot** (`hE1 j`, `hE2 j`). A consumer holding the vector
  forms `bareFieldCoeff_l1_le_xlowNorm` / `bareFieldCoeff_l2_weighted_le_xlowNorm`, whose statements
  are about `sum_j ||E(l)_j|| >= ||E(l)_j||`, gets these by domination.
- Nothing in this file mentions a field, a potential or a profile: only a lattice-indexed
  coefficient family, a `Fin d`-indexed family of coefficient fields, and the shear
  `(k, eta) -> (k - l, eta - t.l)`. It belongs with blueprint items 17-19 in the `PROM-P15a-shear`
  promotion batch.

## Deferred tasks

- `PROM-P15a-shear`: this whole file moves with `MixedNorm.lean` and `Product.lean`'s
  `l1L2Norm_ne_top_of_weightedCoeffSq_ne_top`. Not promoted in this packet.
  `weightedCoeffSq_add_ne_top`, which the blueprint flagged as a possible ~15-line `AnalysisBase`
  prerequisite for item 30, **already exists** there
  (`AnalysisBase/HarmonicAnalysis/Cylinder/Weighted/CoeffSq.lean`, item 22.12), so nothing was
  written here and nothing was added to that batch's inventory on its account.
- **A fibrewise-to-`coeffMeasure` measurability bridge is still missing from both repositories**
  (register entry `MATH-coeffmeasure-fibrewise`), and it is what would let item 30 and
  `Pairing.lean`'s `abs_re_coeffPairing_le` carry the blueprint's fibrewise hypothesis shape. The
  implication is **true** — the lattice factor of `count (x) volume` is countable and discrete — but
  no declaration states it; it belongs in `AnalysisBase` beside its landed converse
  `CylinderFourier.ae_slice_of_ae_coeffMeasure`, not here, and it was not written because every
  consumer in this packet holds the product form already.
- **Items 31-32 do not assert `!= top` for their left-hand side**, inheriting `Product.lean`'s
  deferral of the same. Harmless for the Groenwall (which needs the inequality, not finiteness); the
  private `ennMixedL2_le_of_peetre_majorant` is the statement a finiteness corollary would be read
  off, if a later consumer needs one.
- Layer H-C (items 35-39, the energy identity and the Groenwall engine) and Layer H-D (items 40-46,
  `thm:P15a-uniqueness`) are not landed. Items 47-52, the regularized half
  (`prop:P15a-cauchy-repaired`), are deferred to their own slice per blueprint gate **GATE-H3(A)**;
  register entry `MATH-P15-cauchy-derivloss`.
