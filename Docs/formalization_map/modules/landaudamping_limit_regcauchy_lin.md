---
module_path: LandauDamping/Limit/RegCauchy/Lin.lean
import_path: LandauDamping.Limit.RegCauchy.Lin
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - cauchy
  - regularized-solution
  - velocity-moments
alignment:
  - label: prop:P15-cauchy
    declaration: reg_lin_pairing_le
    status: proved
    divergence: "Blueprint item 21's former `xlowNorm diffLinMoment` conclusion is false
      uniformly in epsilon: its gamma-zero top-order multiplier has size O(1/epsilon), while exact
      cancellation acts only after taking the real energy pairing. The corrected source-faithful
      theorem is the landed pairing bound parallel to `unreg_lin_pairing_le`; `RegClass.hboundMid`
      supplies the quantitative intermediate-order input for the gamma-zero commutator."
---

# Regularized linear Cauchy estimates

## Main definitions
None.

## Main helper declarations

- `sobolevMulCoeff_Seps_comm_lin`, `RegClass.hfin_one_lin`, `RegClass.hfin_zero_lin`, `RegClass.hL2_zero_lin`, `regDiff_fieldModeBounds`, `reg_fieldModeBounds`, `regFieldPhi_le`, `regTransportRemainder_meas_fin`, `regTransportFull_meas_fin`, `xlowNorm_regTransportFull_le`, `sum_sobolev_product_le_xlow`, `dim_le_uniqMomentCount`, `one_le_one_add_sq`, `reg_coeff_dom` — finiteness, field-mode, transport, and scalar aggregation helpers for the linear estimate.

## Main theorems
- `reg_lin_pairing_le` — the epsilon-uniform regularized linear energy-pairing bound, with the
  zero Gaussian derivative handled by exact cancellation and all nonzero derivatives by the
  quantitative transport remainder.
- `diffLinMoment_meas_fin` — retained measurability and Sobolev-square finiteness for the complete
  linear difference family.

## Mathematical role
Assembles the commutator and transport companions into the regularized linear pairing estimate.

## Downstream users
The `Lin` estimate and the regularized Cauchy Grönwall argument.

## Compatibility notes
The landed name `sobolevNormQ_sepsMoment_le` already denotes the sharper uncollapsed Leibniz sum,
so blueprint item 19 is exposed under the distinct suffix `_GammaConst`. The proof reuses that
theorem and collapses its nonnegative coefficient sum with
`Nonlinear.sum_multiChoose_mul_SigmaConst_le_GammaConst` at the exact order `|α|`.

Blueprint item 21 was corrected from a norm estimate to the energy-pairing estimate on which its
stated cancellation dependency can act. Its `diffLinMoment` call must use
`gradVCoeff S.f0 α`, not the still-indexed family `gradVCoeff S.f0`.

The commutator inserted into the four-group pairing split is itself regularized once more:
`Seps ε (commCoeff q0 t E (Seps ε h))`. This is forced by item 20: self-adjointness moves the
outer heat symbol from the transport term to the difference factor, and then back onto the
commutator so that the public pairing helper still has the original difference in its first slot.

## Deferred tasks
None.
