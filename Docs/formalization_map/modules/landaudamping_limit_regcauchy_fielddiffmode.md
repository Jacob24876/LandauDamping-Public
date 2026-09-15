---
module_path: LandauDamping/Limit/RegCauchy/FieldDiffMode.lean
import_path: LandauDamping.Limit.RegCauchy.FieldDiffMode
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - cauchy
  - field
  - mode-sum
---

# Field-difference mode bounds

## Main theorems

- `latticeBracket_rpow_add_mul_norm_bareFieldCoeff_le_of_majorant`, `bareFieldCoeff_l2_weighted_le_of_trace_majorant`, `bareFieldCoeff_mode_bounds_of_trace_majorant`, `two_fibreSqrtSum_trace_majorant`, `two_fibreSqrtSum_trace_majorant_le_gevrey`, `latticeBracket_rpow_mul_norm_Jeps_sub_Jeps_le` — convert trace majorants into weighted mode sums and square sums.

## Mathematical role

Turns the pointwise regularizer error into the two field bounds consumed by sheared products.

## Deferred tasks

None.
