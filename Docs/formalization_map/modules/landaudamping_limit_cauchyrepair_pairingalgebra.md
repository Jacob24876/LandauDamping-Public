---
module_path: LandauDamping/Limit/CauchyRepair/PairingAlgebra.lean
import_path: LandauDamping.Limit.CauchyRepair.PairingAlgebra
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15a-cauchy-repair
tags:
  - landau-damping
  - p15a
  - pairing
  - cauchy-schwarz
  - lp
---

# `LandauDamping/Limit/CauchyRepair/PairingAlgebra.lean`

The coefficient pairing is additive where it is finite. `Limit.coeffPairing` is a `tsum` of Bochner
integrals, so it has **two** junk branches and its additivity in either slot is not formal:
`sum'_k int_eta conj(a)(b+c)` splits into two only when each half converges. Layer H-D needs exactly
that split, because the right-hand side of the profile difference equation
(`Limit.unreg_diff_hasDerivAt`) is a **four**-term combination of shear products and the Groenwall
pairs `<grad>^{q_0}h` against it term by term — three terms through Cauchy-Schwarz and the fourth,
the top-order transport term, through the exact cancellation `eq:P15a-exact-cancel`.

## Main definitions

*(none — this file declares only theorems)*

## Main theorems

- `measurable_sobolevWeight_uncurry` — the uncurried Sobolev symbol is measurable on
  `coeffMeasure d d`: the lattice factor of `CoeffIndex d d` is countable and discrete, so
  `measurable_from_prod_countable_right` reduces this to the landed per-`k` measurability.
- `aestronglyMeasurable_sobolevMulCoeff` — multiplying by the Sobolev symbol preserves
  a.e.-strong measurability against the product measure.
- `sobolevMulCoeff_add`, `sobolevMulCoeff_neg`, `sobolevMulCoeff_sub` — `simp` lemmas: the weight is
  `C`-linear.
- `weightedCoeffSq_zero_sobolevMulCoeff` — the `weightedCoeffSq` form of
  `sobolevNormQ_zero_sobolevMulCoeff`: a field is in `L^2` after multiplication by `<k,eta>^{q}`
  exactly when it has finite `H^{q}` functional. This is what the finiteness hypotheses need.
- `memLp_two_of_weightedCoeffSq_zero_ne_top` — a field with a.e.-strongly measurable uncurried form
  and finite **unweighted** coefficient square is in `L^2(coeffMeasure d d)`. Hoisted out of
  `abs_re_coeffPairing_le`'s proof.
- `coeffPairing_eq_inner` — the pairing **is** the `L^2` inner product of the two representatives:
  the `hpair` step of `abs_re_coeffPairing_le`, named, with `ae_slice_of_ae_coeffMeasure` supplying
  the fibrewise a.e. identification.
- `mixedCoeffUncurry_sub`, `mixedCoeffUncurry_neg` — the currying bridge commutes with subtraction
  and negation (`rfl`).
- `memLp_coeff_sub`, `memLp_coeff_neg` — `L^2(coeffMeasure d d)` is closed under subtraction and
  negation of coefficient fields.
- `coeffPairing_sub_right`, `coeffPairing_neg_right` — the pairing is subtractive and odd in its
  second slot, **for fields in `L^2`**. The `tsum` of Bochner integrals does not split on its own;
  the `Lp` inner product does, unconditionally, which is why membership in `L^2` is the only
  hypothesis.
- `memLp_two_sobolevMulCoeff` — the weighted field is in `L^2` exactly when the functional at that order
  is finite.
- `re_coeffPairing_sobolev_neg_sub_three` — the **four-term split**, in real parts, in the exact
  shape the difference equation has:
  `Re<<W^{q}x, W^{q}(-A-B-C-D)>> = -Re<<...A>> - Re<<...B>> - Re<<...C>> - Re<<...D>>`. Exactly four
  terms because `unreg_diff_hasDerivAt`'s right-hand side has three and its transport term splits
  into two under `shearDot_dtMoment_split`.
- `abs_re_coeffPairing_sobolev_le` — Cauchy-Schwarz at the Sobolev order,
  `|Re<<W^{q}a, W^{q}b>>| <= ||a||_{H^{q}}||b||_{H^{q}}`.
- `abs_re_coeffPairing_sobolev_zero_le` — Cauchy-Schwarz with only the first slot weighted, which is
  the shape the exact cancellation produces: it replaces the top-order transport pairing by a
  pairing against `commCoeff q t E g`, whose estimate is at the **unweighted** order `0`.

## Mathematical role

**Why the `L^2` class and not integrability licences.** The route taken here needs no integrability
hypothesis: `Pairing.lean` already identifies `coeffPairing` with the `L^2(coeffMeasure d d)` inner
product of the two representatives, and an inner product is additive unconditionally. So every
finiteness hypothesis is the standing `weightedCoeffSq ... != top` that every `Limit/` statement
carries, and nothing else — the split is paid for by membership in `L^2`, once, rather than by a
per-term integrability licence.

This is also why `CauchyRepair/Finiteness.lean` had to come first: the four terms of the difference
equation are shear products, and it is their `weightedCoeffSq ... != top` that puts them in `L^2`.

## Downstream users

`CauchyRepair/LinPairing.lean` (`sum_two_re_pairing_le`, which is the four-term split plus the four
Cauchy-Schwarz steps summed over the moment index) and `CauchyRepair/UniqClass.lean`
(`re_coeffPairing_shearDot_dtMul_eq_comm`, which restates `eq:P15a-exact-cancel` in this notation).

## Compatibility notes

- **Nothing here is Landau-damping-specific.** Only coefficient fields, `coeffMeasure` and the
  Sobolev symbol appear: no field, no potential, no profile, no time.
- The three additivity statements take `MemLp` hypotheses rather than `weightedCoeffSq ... != top`
  ones, because that is the form the `Lp` route consumes and the form the caller already has from
  `memLp_two_sobolevMulCoeff`; the four-term split takes the `!= top` form and converts internally.
- `re_coeffPairing_sobolev_neg_sub_three` is stated in real parts rather than in `C`, which is the
  only shape the Groenwall consumes and avoids a `Complex.re` bookkeeping step at every use.

## Deferred tasks

- `PROM-P15a-shear`: every statement here belongs with `Pairing.lean` in the promotion batch. They
  are stated about `Limit.coeffPairing` and `Limit.sobolevMulCoeff`, both of which are themselves
  promotion candidates; promoting the pairing without its algebra would leave the algebra
  unreachable. Not promoted in this packet.

## Main additive declarations

- `mixedCoeffUncurry_add`, `memLp_coeff_add`, `coeffPairing_add_right_l2` — addition of coefficient fields and the licensed right-slot pairing split used by item 22.
