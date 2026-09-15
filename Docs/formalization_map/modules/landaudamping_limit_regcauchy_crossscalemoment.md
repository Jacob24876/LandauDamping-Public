---
module_path: LandauDamping/Limit/RegCauchy/CrossScaleMoment.lean
import_path: LandauDamping.Limit.RegCauchy.CrossScaleMoment
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - cauchy
  - regularizer
  - velocity-moments
---

# Cross-scale transported moment differences

## Main definitions and theorems

- `aestronglyMeasurable_dtMoment_coeff`, `sobolevNormQ_dtMul_sepsMomentTail_sub_le_gevrey`, `sobolevNormQ_dtMoment_sepsMoment_sub_le_of_class`, `crossScaleDtConst`, `crossScaleDtConst_nonneg`, `dtMoment_sepsMoment_sub_meas_fin_norm_of_class` — streaming and lower-moment decomposition of the transported symbol difference.

## Mathematical role

Provides measurability, finiteness, and the quantitative inner-symbol bound used by the fourth remainder family.

## Deferred tasks

None.
