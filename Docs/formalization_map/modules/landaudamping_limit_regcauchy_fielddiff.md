---
module_path: LandauDamping/Limit/RegCauchy/FieldDiff.lean
import_path: LandauDamping.Limit.RegCauchy.FieldDiff
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - cauchy
  - regularizer
  - field
---

# Regularized field-difference estimates

## Main theorems

- `integrable_of_sobolevWeight_sq_integrable`, `integrable_norm_sq_of_sobolevWeight_sq_integrable`, `contDiff_momentFamilyOn`, `euclidCoordDerivX_zero_momentOn`, `norm_sub_le_sum_coordDeriv_bound`, `norm_heatConv_sub_self_le_of_coordDeriv_bound`, `iteratedCoordDerivX_shifted_moment`, `shiftedMoment_s3RegX`, `norm_shiftedMoment_le_sum_fibreSq_zero`, `latticeBracket_rpow_mul_sqrt_fibreSq_zero_le`, `latticeBracket_rpow_mul_norm_heatConv_sub_self_le`, `latticeBracket_rpow_le_eps_gap_mul_mixedBracket_rpow_of_Pieps_ne_one`, `latticeBracket_rpow_mul_norm_Pieps_sub_one_le`, `latticeBracket_rpow_mul_norm_Jeps_sub_self_le` — the heat and cutoff components of the pointwise regularized datum difference.

## Mathematical role

Supplies the pointwise trace majorants used to compare fields at two regularization scales.

## Deferred tasks

None.
