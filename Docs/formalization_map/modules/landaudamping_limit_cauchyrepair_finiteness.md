---
module_path: LandauDamping/Limit/CauchyRepair/Finiteness.lean
import_path: LandauDamping.Limit.CauchyRepair.Finiteness
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15a-cauchy-repair
tags:
  - landau-damping
  - p15a
  - product-estimate
  - commutator
  - finiteness
---

# `LandauDamping/Limit/CauchyRepair/Finiteness.lean`

The four labelled P15a estimates, with the finiteness clause their consumers need.
`Limit.sobolevNormQ` is `Real.sqrt (weightedCoeffSq ...).toReal`, so it reads the junk value `0`
whenever its functional is `top`; a bound on it is therefore **vacuous on the infinite branch**.
Every statement that consumes such a bound — `sobolevNormQ_add_le`, `sobolevNormQ_finsetSum_le`,
`l1L2Norm_le_sobolevNormQ`, and above all `abs_re_coeffPairing_le`, whose two slots must both be
`L^2` — requires `weightedCoeffSq ... != top` on the dominating side, and none of the four estimates
asserts it.

## Main definitions

*(none — this file declares only theorems)*

## Main theorems

- `weightedCoeffSq_shearDot_ne_top` — the finiteness clause of `lem:P15a-product` (blueprint item
  23, `CauchyRepair/Product.lean`): the scalar sheared product of a field with finite `H^{q_0}`
  functional again has finite `H^{q_0}` functional. Same hypotheses as the bound, minus its unused
  `ht`; same majorant, read for finiteness rather than for its value
  (`ennMixedL2_le_of_peetre_majorant` fed by `sobolevWeight_mul_enorm_shearDot_le`).
- `weightedCoeffSq_shearDot_vector_ne_top` — the finiteness clause of blueprint item 31, i.e. for
  **every term of the profile difference equation**. One line off
  `ennMixedL2_shearDot_vector_le`, which is the whole content of item 31 before its descent to `R`.
- `weightedCoeffSq_zero_commCoeff_ne_top` — the finiteness clause of `lem:P15a-commutator`
  (blueprint item 25). Route: `norm_commCoeff_lattice_term_le` termwise and
  `enorm_tsum_le_tsum_enorm` (both unconditional) give the `l^1`-convolution majorant against the
  *weighted* datum; the landed sheared Minkowski bound turns it into a product of the `l^1` mass and
  `ennMixedL2` of the weighted datum, and both factors are finite. Needs **no sign condition on
  `t`**, unlike the bound.
- `summable_bracket_rpow_mul_sum_norm_bareFieldCoeff` — `lem:P15-field` Steps 1-3 in the shape item
  25 asks for: the `<l>^{q_0+1}`-weighted `l^1` mode sum of the bare field coefficients is summable.
  `commCoeff_bound_at_background` derives this internally and does not expose it, yet every Layer
  H-D consumer needs it about the background field; naming it here stops the derivation from being
  written a third time.
- `weightedCoeffSq_zero_commCoeff_at_background_ne_top` — the finiteness clause of blueprint item
  27, at exactly item 27's hypotheses, by feeding the previous lemma to
  `weightedCoeffSq_zero_commCoeff_ne_top`.

## Mathematical role

Blocker 1 of register entry `MATH-P15a-uniqueness-assembly`. Blueprint item 43's Cauchy-Schwarz
(`abs_re_coeffPairing_le`, item 34) requires **both** slots in `L^2(coeffMeasure d d)`, and one slot
is always a shear product of the difference equation's right-hand side. Without the four statements
here that Cauchy-Schwarz cannot be applied at all, and the assembly stops.

Each of the four estimates establishes an `R>=0 inf`-valued majorant bound *first* — that is how it
is proved — and only then descends through `sobolevNormQ_le_of_ennMixedL2_le`, which throws the
finiteness away. `NormBridge.lean`'s `ennMixedL2_weighted_sq` says the functional **is** the squared
`ennMixedL2`, so the very same majorant returns the missing fact
(`weightedCoeffSq_ne_top_of_ennMixedL2_ne_top`).

**No landed statement changes**, so no `alignment:` row changes: the four estimates keep their exact
signatures and gain companions. The two `R>=0 inf`-level majorant statements this needs
(`ennMixedL2_le_of_peetre_majorant`, `ennMixedL2_shearDot_vector_le`) became part of
`VectorProduct.lean`'s interface for the same reason. `Limit.sobolevNormQ_symbol_mul_le`
(`CauchyRepair/Streaming.lean`) is the shape being matched: it returns the bound and the `!= top`
together, deliberately.

## Downstream users

`CauchyRepair/UniqClass.lean`, `CauchyRepair/UniqData.lean` and above all
`CauchyRepair/Uniqueness.lean`'s item 43, where all four are applied per multi-index to put the four
terms of the difference equation in `L^2` before the pairing is split.

## Compatibility notes

- **The commutator half is proved here rather than hoisted out of `Commutator.lean`, and it is
  *shorter* than the bound.** That module is at its size budget, so the finiteness is derived here
  from its public pieces (`norm_commCoeff_lattice_term_le`, `commConst`). This costs nothing:
  finiteness needs only that the majorant is a product of two finite quantities
  (`ENNReal.mul_ne_top`), where the bound additionally needs the `ENNReal.ofReal` bookkeeping that
  identifies that product with a named real constant.
- **Every statement here holds for every real `t`.** `commCoeff_sobolevNormQ_le` and
  `commCoeff_bound_at_background` carry `ht : 0 <= t` only to read `1 + |t|` as `1 + t`; a finiteness
  claim never performs that conversion.
- **The `at_background` form inherits item 27's two disclosed restrictions**: `hN : (N : R) = q_0+1`
  restricts it to integer `q_0`, and the side condition `d/2 < P_w + gamma_W - N` is carried
  explicitly with `P_w` free, because the blueprint's claim that it is free at `P_w := sigma+1` is
  false (see `commCoeff_bound_at_background`'s docstring).
- **Nothing here weakens or restates a landed bound.** Each theorem's conclusion is a single
  `!= top`.

## Deferred tasks

- `PROM-P15a-shear`: `weightedCoeffSq_shearDot_ne_top` and
  `weightedCoeffSq_shearDot_vector_ne_top` carry no Landau-damping object and belong in the same
  cross-repo batch as items 28-32. The two commutator statements and
  `summable_bracket_rpow_mul_sum_norm_bareFieldCoeff` mention `bareFieldCoeff` and stay here.
- The `xlowNorm`-level estimates (`xlowNorm_shearDot_le`, `xlowNorm_shearDot_vector_le`,
  `xlowNorm_commCoeff_le`) gain **no** companion here and need none: `xlowNorm` is a finite sum of
  `sobolevNormQ`s, so the per-multi-index `!= top` statements above are exactly what a consumer of
  the summed form needs, and that is how item 43 uses them.
