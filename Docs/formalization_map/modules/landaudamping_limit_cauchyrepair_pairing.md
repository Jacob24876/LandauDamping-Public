---
module_path: LandauDamping/Limit/CauchyRepair/Pairing.lean
import_path: LandauDamping.Limit.CauchyRepair.Pairing
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15a-cauchy-repair
tags:
  - landau-damping
  - p15a
  - pairing
  - cauchy-schwarz
---

# `LandauDamping/Limit/CauchyRepair/Pairing.lean`

P15a Layer H-B: the signed coefficient pairing `<<a, b>> = sum_k int_eta conj(a_k(eta)) b_k(eta)`
and its Cauchy–Schwarz. Two declarations of naming and one estimate, and their whole purpose is to
let the packet's two exact statements be read as the two ends of one inequality.

## Main definitions

- `coeffPairing` — the signed pairing on coefficient fields, conjugate-linear in the **first** slot
  (the convention `CylinderFourier.coeffL2_inner_eq_tsum_integral` states, and the one this
  repository's `Lp` inner product uses). `ℂ`-valued and **total**: a `tsum` of Bochner integrals, so
  it takes a junk value where the lattice family fails to be summable or a fibre fails to be
  integrable — which is why every statement about it carries the standing finiteness hypothesis,
  exactly as `sobolevNormQ` does.

## Main theorems

- `coeffPairing_apply` — unfolding (`rfl`).
- `sobolevNormQ_zero_sobolevMulCoeff` — **the weight moves between the field and the functional**:
  `sobolevNormQ 0 (sobolevMulCoeff q g) = sobolevNormQ q g`. This is what makes
  `commCoeff_sobolevNormQ_le`'s left-hand slot — `sobolevNormQ 0` of the commutator — the
  *unweighted* slot of `coeffPairing`, the weight having already been spent on the other factor, and
  it is why the pairing needs no weighted variant.
- `abs_re_coeffPairing_le` — Cauchy–Schwarz, `|Re <<a,b>>| <= ||a||_{L^2} ||b||_{L^2}`. Route: the
  two finiteness hypotheses put both fields in `L^2(coeffMeasure d d)` via
  `CylinderFourier.memLp_coeffMeasure_of_tsum_lintegral_lt_top`;
  `CylinderFourier.coeffL2_inner_eq_tsum_integral` identifies the `Lp` inner product with
  `coeffPairing` (the slicing lemma `ae_slice_of_ae_coeffMeasure` supplying the fibrewise a.e.
  identification of the `Lp` representative); Cauchy–Schwarz is Mathlib's `norm_inner_le_norm` and
  `|Re z| <= ||z||` finishes. The `L^2` norm is `sobolevNormQ 0` because `sobolevWeight 0 = 1`.

## Mathematical role

`eq:P15a-exact-cancel` (`CauchyRepair/Cancellation.lean`,
`re_inner_sobolev_shear_eq_re_inner_comm`) says that pairing `<grad>^{q_0}g` against
`<grad>^{q_0}(Phi . D_t g)` leaves **exactly** the commutator — the top-order self-paired term is
not merely bounded but zero. `lem:P15a-commutator` (`CauchyRepair/Commutator.lean`,
`commCoeff_sobolevNormQ_le` and `commCoeff_bound_at_background`) bounds that commutator in
`sobolevNormQ 0`. Composing the two is one Cauchy–Schwarz, and this file is the declaration that
makes the composition a citation rather than a re-derivation: `coeffPairing` names the object both
statements are about, `sobolevNormQ_zero_sobolevMulCoeff` reconciles the two weight conventions, and
`abs_re_coeffPairing_le` is the inequality. That composition is the `Lin` bound of
`prop:P15a-cauchy-repaired`'s transport term.

## Downstream users

Blueprint items 37, 43-44 (`sq_xlowNorm_hasDerivAt`, `unreg_lin_pairing_le`,
`unreg_cauchy_stability`) — P15a Layers H-C and H-D, not yet landed. Item 36's energy identity is
stated with `coeffPairing` as its derivative, which is the other reason the pairing needs a name.

## Compatibility notes

- **Divergence from the blueprint's displayed signature for item 34, disclosed.** The blueprint
  states the two measurability hypotheses fibrewise
  (`forall k, AEStronglyMeasurable (a k) volume`); the landed form is
  `AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d)`, which is what the `MemLp` route
  consumes and what every landed `Limit/` carrier states (`UnregProfileSolution.hmeas`,
  `RegProfileSolution.hmeas`, `ScatteringData`). **No fibrewise-to-product bridge for
  `count (x) volume` exists in either repository.** This is a change of hypothesis shape, not of
  strength: the product form is what a consumer here actually holds. The same divergence is recorded
  on `CauchyRepair/VectorProduct.lean`'s item 30.
- **Both finiteness hypotheses are needed and neither can be moved to one side.** `coeffPairing` is
  a `tsum` of Bochner integrals and takes a junk value without them, while `sobolevNormQ` is a
  `toReal` and collapses to `0` on the infinite branch — so without them the inequality would be
  false, not merely vacuous.
- **The pairing is stated at weight `0` and the weight is carried on the fields.** The alternative —
  a weighted pairing `<<a, b>>_q` — would need its own Cauchy–Schwarz and its own algebra;
  `sobolevNormQ_zero_sobolevMulCoeff` buys the same expressiveness for one lemma, and it is the
  convention `commCoeff_sobolevNormQ_le` was already landed in.
- **No Cauchy–Schwarz on `CoeffIndex` existed before this file.** Confirmed absent in both
  repositories before planning: the only Hoelder-type statement on this carrier is the `ℝ≥0∞`
  interpolation layer (`AnalysisBase/.../Cylinder/Weighted/Interp.lean`), which is `lintegral`-valued
  and gives no signed pairing.
- Nothing here mentions a field, a potential or a profile: only coefficient fields and
  `coeffMeasure`. The file belongs with blueprint items 17-19 in the `PROM-P15a-shear` promotion
  batch.

## Deferred tasks

- `PROM-P15a-shear`: `coeffPairing`, `sobolevNormQ_zero_sobolevMulCoeff` (modulo `sobolevMulCoeff`,
  which lives in `CauchyRepair/Cancellation.lean`) and `abs_re_coeffPairing_le` carry no
  Landau-damping object and move with that batch. Not promoted in this packet.
- **A fibrewise-to-`coeffMeasure` measurability bridge is missing from both repositories** (register
  entry `MATH-coeffmeasure-fibrewise`). It is a true statement about `count (x) volume` over a
  countable discrete first factor and belongs in `AnalysisBase` beside its landed converse
  `CylinderFourier.ae_slice_of_ae_coeffMeasure`; not written, because every consumer in this packet
  holds the product form already. It is what would let this file and `VectorProduct.lean`'s item 30
  carry the blueprint's fibrewise hypothesis shape.
- The composition this file exists to enable — item 12 plus item 27 through one Cauchy–Schwarz — is
  blueprint item 43 (`unreg_lin_pairing_le`), Layer H-D, not landed. No declaration here states it.
