---
module_path: LandauDamping/Limit/CauchyRepair/Product.lean
import_path: LandauDamping.Limit.CauchyRepair.Product
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15a-cauchy-repair
alignment:
  - label: lem:P15a-product
    declaration: shearDot_sobolevNormQ_le
    status: partial
    divergence: "The source states a symmetric Moser/tame product estimate in the joint norm
      `H^{q_0}_{z,v}`, one factor of which is `+infinity` for a free-transport pullback field (the
      pullback of a nonzero torus field is not square-integrable over `T^d x R^d`), so the source's
      right-hand side reads `||g||_{L^infinity} . infinity` and its Peetre/Moser proof -- which needs
      both factors in the same `L^2`-based space -- does not apply. The Lean statement is the
      ANISOTROPIC estimate the argument actually needs: Hoelder in `z` at fixed `v`, then `L^2` in
      `v`, which on the coefficient carrier measures the field by its `l^1_l` and
      `l^2_l(<l>^{q_0})` mode sums and the smooth factor by its `l^1_k L^2_eta` mixed norm
      `l1L2Norm`. The conclusion is the same and it is UNCONDITIONAL: no hypothesis on `gamma_W`
      beyond the standing `gamma_W >= 1`, in every dimension, Coulomb at `d = 3` included -- whereas
      the isotropic route the tex writes needs `gamma_W > d/2`. Blueprint finding M3, GATE-A branch
      (i); register entry `MATH-P15a-aniso-Hq0`."
  - label: eq:P15a-product
    declaration: shearDot_sobolevNormQ_le
    status: partial
    divergence: "Same divergence as the `lem:P15a-product` row: the displayed inequality is replaced
      by its anisotropic form, because the display's own right-hand side contains an infinite factor.
      The two `E`-side hypotheses `hE1`/`hE2` are the two field mode sums, discharged by
      `bareFieldCoeff_l1_le_xlowNorm` and `bareFieldCoeff_l2_weighted_le_xlowNorm`; the single
      finiteness hypothesis `hgfin` is the standing `weightedCoeffSq ... != top` and sits on the
      dominating side, as it must, since `sobolevNormQ` is a `toReal` and would otherwise collapse."
  - label: rem:P15a-vbeta-Jeps
    declaration: xlowNorm_shearDot_le
    status: partial
    divergence: "The source's remark states the `v^beta` extension as a claim about the moment
      FAMILY -- that `Phi . a` is again a velocity-moment family, and that its `X_low` norm obeys
      the product bound. Only the second half is landed, and only as the plain `alpha`-indexed `Finset`
      sum over `multiIndexLeDeg d (floor m)` of `shearDot_sobolevNormQ_le` applied to an ARBITRARY
      indexed family. Moment-class membership of the left-hand side is not asserted: a consumer
      needing it must additionally invoke `isVelocityMomentFamily_shearDot` and inherit its `hcomm`
      term-by-term differentiation license (`MATH-P10-shear-momentderiv`). And the `D_t`-composed
      form -- flag `F1`'s Leibniz remainder, blueprint item 9 `shearDot_dt_moment` -- is NOT LANDED
      at all (`MATH-P15a-moment-leibniz`), so `F1` is not discharged by this item; the blueprint's
      `deps:[8,9,23]` is therefore satisfied only by dropping the part that needed 8 and 9. The
      smooth factor is measured by the plain `Finset` sum of `(l1L2Norm (a alpha)).toReal`; no
      `X`-norm of the mixed norm is invented. The anisotropic-vs-Moser divergence of
      `shearDot_sobolevNormQ_le` is inherited and recorded there, not restated here."
tags:
  - landau-damping
  - p15a
  - product-estimate
  - anisotropic
---

# `LandauDamping/Limit/CauchyRepair/Product.lean`

P15a Layer F: the **repaired** product estimate `lem:P15a-product`. The source's symmetric
Moser/tame bound in the joint norm `H^{q_0}_{z,v}` is ill-posed on this object (blueprint finding
**M3**); what is proved here is the anisotropic estimate its own argument needs, and that estimate
is unconditional in `gamma_W`.

## Main definitions

- `peetreConst` — the Peetre-split constant `2^{q_0}` (`Real.rpow`, so meaningful at every real
  `q_0`). It is exactly the constant of `mixedBracket_rpow_sub_one_shear_le` at `q = q_0 + 1`.
- `sobolevWeightedField` — the Sobolev-weighted coefficient field `Psi(k,eta) = <k,eta>^{q_0} g(k,eta)`.
  This is what turns the data-side piece of the Peetre split into an *unweighted* sheared
  `l^1`-convolution: the shifted weight attached to the shifted argument of `g` **is** `Psi` there,
  which is the shape `Nonlinear.ennMixedL2_enorm_shearConv_le` consumes.

## Main theorems

- `peetreConst_pos`, `peetreConst_nonneg` — the constant's positivity.
- `sobolevWeightedField_apply`, `enorm_sobolevWeightedField` — unfolding, and the `ℝ≥0∞` norm
  identity `||Psi(k,eta)||_e = ofReal(sobolevWeight q_0 k eta) . ||g(k,eta)||_e` (the weight is
  positive, so no absolute value is lost).
- `l1L2Norm_ne_top_of_weightedCoeffSq_ne_top` — **finiteness of the `l^1_k L^2_eta` norm from the
  standing `weightedCoeffSq != top`**, above the critical order `d/2 < p`. This is the finiteness
  companion to `l1L2Norm_le_sobolevNormQ` (which bounds a `toReal` and so is vacuous at `top`), and
  it is why `shearDot_sobolevNormQ_le` carries **one** finiteness hypothesis rather than two.
  Route, entirely in `ℝ≥0∞`: discrete Cauchy–Schwarz (`ennL2_tsum_mul_le`) on the split
  `||a(k,.)||_{L^2} = <k>^{-p}(<k>^{p}||a(k,.)||_{L^2})`, the first factor summable by
  `summable_latticeBracket_rpow_neg` (the only place `d/2 < p` is spent), the second dominated
  termwise by the summands of `weightedCoeffSq` via `<k> <= <k,eta>`.
- `enorm_shearDot_scalar_le` — the unconditional pointwise majorant
  `||(Phi.g)^(k,eta)|| <= sum_l (sum_j ||E(l)_j||) ||g(k-l, eta-t.l)||` in `[0,∞]`. The only
  inequality used discards the `Fin d` pairing; the estimate does not exploit the dot product.
- `sobolevWeight_mul_enorm_shearDot_le` — **the Peetre split, performed before the convolution**, as
  the tex's own boldface warns it must be: `<k,eta>^{q_0}` is separated into a piece landing on the
  data (against an `l^1` lattice weight, carrying `sobolevWeightedField`) and a piece landing on the
  field (against the `l^2` lattice weight `(sqrt 2 <t> <l>)^{q_0}`). After the `l`-convolution
  `<k,eta>^{q_0}` no longer factors into a `t`-part times a lattice part.
- `shearDot_sobolevNormQ_le` — **blueprint item 23, the packet's repair of sub-gap (b)**:
  `||<grad>^{q_0}(Phi.g)||_{L^2} <= 2^{q_0}[(sum_l sum_j ||E(l)_j||) ||<grad>^{q_0} g||_{L^2}
  + (sqrt 2 <t>)^{q_0}(sum_l(<l>^{q_0} sum_j ||E(l)_j||)^2)^{1/2} ||g||_{l^1_k L^2_eta}]`. See the
  divergence rows.
- `xlowNorm_shearDot_le` — blueprint item 24, the same bound summed over the velocity-moment
  multi-indices `|alpha| <= floor m`. See its divergence row: this is the `alpha`-wise sum, not a
  statement about the moment class, and it does **not** discharge flag `F1`.

## Mathematical role

Sub-gap (b) of `MATH-P15-cauchy-derivloss` is the product estimate that bounds the two
field-inside terms of `Lin(t)[h]`. The tex closes it with a symmetric Moser split; finding **M3**
records that the split's field factor is `+infinity`, so the display is vacuous rather than lossy.
The repair (GATE-A branch (i)) is anisotropic: Hoelder in `z` at fixed `v`, then `L^2` in `v`. On
the coefficient carrier that pairs the field's two mode sums (`CauchyRepair/FieldXlow.lean`) against
the smooth factor's `l^1_k L^2_eta` norm (`CauchyRepair/MixedNorm.lean`), and it closes with **no**
hypothesis on `gamma_W` beyond the standing `gamma_W >= 1`, in every dimension including Coulomb at
`d = 3`. The isotropic route the tex writes is available only at `gamma_W > d/2`, i.e. never in the
physical case for `d >= 2`; that trade is the whole content of blueprint gate GATE-A.

## Downstream users

Blueprint item 29 (`lin_xlowNorm_le`, the `Lin(t)[h]` bound) and through it
`prop:P15a-cauchy-repaired` and `thm:P15a-uniqueness` — P15a Layer H, which waits on
`MATH-P10-regprofile`. A regularized consumer composes this file with
`CauchyRepair/Regularizer.lean`'s `xlowNorm_Jeps_le`/`xlowNorm_Seps_le` at the call site; nothing
here mentions a regularizer.

## Compatibility notes

- **The whole argument runs in `ℝ≥0∞` and descends to `ℝ` exactly once**, by
  `sobolevNormQ_le_of_ennMixedL2_le` (`CauchyRepair/NormBridge.lean`). `sobolevNormQ` is a `toReal`
  and takes the junk value `0` on the infinite branch, so no intermediate step can be stated in `ℝ`
  without a side condition; on the `ennMixedL2` carrier there are no junk branches and `top` is
  legal. The Peetre constant `2^{q_0}` is folded into each lattice weight rather than carried
  outside, so no `ennMixedL2` homogeneity lemma is needed.
- **`sobolevWeightedField` is not named `weightedField` on purpose.** The landed
  `LandauDamping.Background.weightedField` (`Gevrey/Background/Estimate/Pairing.lean:46`) is a
  *different* weight (the Gevrey `sobolevGevreyWeight sigma lam s`) on a different carrier
  (`CoeffIndex d d -> C`), and the fidelity index keys on bare declaration names, so the two would
  be an unallowlisted duplicate. Renamed 2026-08-20 rather than allowlisted, because the collision
  is real. `CauchyRepair/Cancellation.lean`'s `sobolevMulCoeff` is the same function written with
  `mixedBracket _ _ ^ q` in place of `sobolevWeight q _ _`; the two files do not import each other
  and neither is stated in terms of the other.
- **`1 <= q_0` and `l1L2Norm g != top` are derived, not assumed.** `LDParameters.hd` gives `1 <= d`
  and `q0Admissible` gives `d < q_0`, hence `1 <= q_0` and `d/2 < q_0`; the latter feeds
  `l1L2Norm_ne_top_of_weightedCoeffSq_ne_top`. This is why the blueprint's displayed
  `hgfin : l1L2Norm g != top` does not appear in the landed signature.
- **`ht : 0 <= t` is carried and unused**, for interface fidelity with the blueprint's displayed
  signature and with the sibling `commCoeff_sobolevNormQ_le`. `jbr t = <t>` is even and
  `mixedBracket_onLine_le_sqrt_two_latticeBracket` holds for every real `t`, so both items are true
  without it; the `set_option linter.unusedVariables false in` on item 23 is there for that reason
  and for that reason only.
- **No measurability of the sheared product is needed**, so `aestronglyMeasurable_shearDot` and its
  a.e.-summability license are not used: the descent lemma reads a `∫⁻`, and the measurability
  `ennMixedL2_add_le` needs is about the two *majorants*, which are lattice `tsum`s of shifted
  fibres of `g`.
- Items 23–24 do **not** assert `!= top` for the sheared product in their own conclusions. That is
  harmless while the consumer is Layer H's Grönwall (which needs the inequality, not finiteness),
  and is the first thing to revisit when Layer H is written.
- `l1L2Norm_ne_top_of_weightedCoeffSq_ne_top` mentions no Landau-damping object and belongs beside
  `CauchyRepair/MixedNorm.lean` in the `PROM-P15a-shear` promotion batch. Not promoted in this
  packet.

## Deferred tasks

- Blueprint item 9 (`shearDot_dt_moment`) is still unlanded (`MATH-P15a-moment-leibniz`), so
  `xlowNorm_shearDot_le` is the `alpha`-sum rather than the `D_t`-composed moment-family statement,
  and **flag `F1` is not discharged**. Closing item 9 plus
  `isVelocityMomentFamily_shearDot`'s `hcomm` (`MATH-P10-shear-momentderiv`) is what would upgrade
  this item to the source's reading.
- `PROM-P15a-shear`: `l1L2Norm_ne_top_of_weightedCoeffSq_ne_top` moves with `MixedNorm.lean`.
- **`lem:P15a-product`'s trailing "hence" clause is not landed as a single statement.** The source
  follows `eq:P15a-product` with the composed bound
  `||F[h](t) . g||_{H^{q_0}} <= (1+t)^{q_0} C_{q_0} C_an (||g||_{H^{q_0}} + ||g||_{L^infinity})
  ||h||_{X_low}`, i.e. `eq:P15a-product` with the field factors eliminated by `lem:P15a-aniso`.
  Both halves are landed — this file for the product step and `CauchyRepair/FieldXlow.lean` for the
  two field mode sums — and the composition is a hypothesis substitution rather than new
  mathematics, but no declaration states it. It is deliberately left to Layer H, whose Grönwall is
  its only consumer and which will want the constants in its own shape.
- Items 23–24 do not assert `!= top` for their left-hand side. Layer H is where that becomes
  load-bearing; see Compatibility notes.
</content>
</invoke>
