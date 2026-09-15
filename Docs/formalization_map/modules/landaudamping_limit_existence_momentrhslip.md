---
module_path: LandauDamping/Limit/Existence/MomentRhsLip.lean
import_path: LandauDamping.Limit.Existence.MomentRhsLip
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15-epsilon-limit-scattering
alignment:
  - label: eq:reg-profile
    declaration: envBound_regProfileRhs_sub
    status: proved
    divergence: "The DIFFERENCE form of the label's right-hand side at every velocity moment, in the
      pointwise envelope on the coefficient carrier rather than in `X_*`, pointwise in one time
      under the ABSOLUTE hypothesis `|t| <= T`. The constant is stated as the honest three-leg sum
      `Limit.rhsMomentLipConst` rather than as a product `L(alpha) . S_delta(|alpha|)`: the product
      shape is unavailable at general `alpha` without assuming the difference budget monotone in the
      order, because the Leibniz sums read `S_delta` at every order at most `|alpha|`, not only at
      `|alpha|`. Each leg is LINEAR in the difference budget, which is all the contraction of Layer
      I5 needs, and Layer I3's collapse produces the product form from it in one step."
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - envelope
  - lipschitz
  - moment-hierarchy
---

# `LandauDamping/Limit/Existence/MomentRhsLip.lean`

P20b **Layer I2**, difference form. Blueprint item 11.
`Limit/Existence/EnvelopeLipschitz.lean` supplies the difference form at `alpha = 0`; this module
supplies it at **every** `alpha`, which is what the graded Picard telescope of Layer I5 contracts
with.

## Main definitions

- `rhsMomentLipConst` — the per-order Lipschitz constant: the background leg plus the two quadratic
  legs of the bilinear telescope. Linear in the difference budget in each leg.

## Main theorems

- `rhsMomentLipConst_nonneg` — nonnegativity of the constant.
- `envBound_regProfileRhs_sub` — **item 11.** The vector field at index `alpha`, evaluated at two
  data, differs in the envelope by at most `rhsMomentLipConst … alpha`.

## Mathematical role

Blueprint risk **R-A2** feared a five-leg telescope, because `sepsMoment` and `dtMoment` each move
between the two data. Measured: they add no legs, because both are **linear** in the family
(`Limit.sepsMoment_sub_fun`, `Limit.dtMoment_sub`), so the two inner operators pass a difference
straight through and what remains is the bilinear telescope of the shear product — two legs — plus
one for the background term.

The landed five-term display `Limit.regQuadMoment_sub_regQuadMoment` is deliberately **not** used: it
needs `FieldTrace.MixedCoeffL2` and five `Summable` hypotheses, none of which an envelope-only class
carries, and it varies `eps` as well as the datum. On the finite mode support of `Pi_eps` the two-leg
telescope is an identity between finite sums and needs no summability at all — the same saving
`EnvelopeLipschitz.lean` records at `alpha = 0`.

## Downstream users

`Limit/Existence/Budget.lean` and the graded Picard telescope of Layer I5 (blueprint item 30).

## Compatibility notes

- The two fibrewise-measurability packages are on the **zeroth** moments only, because that is the
  only slot the field factor reads.
- The constant's shape is a disclosed divergence from the blueprint's item text; see the
  `alignment:` row. No source label is attached to item 11's *constant*, only to the estimate.

## Deferred tasks

None of its own.
