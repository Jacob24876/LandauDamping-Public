---
module_path: LandauDamping/Limit/CauchyRepair/EnergyLocal.lean
import_path: LandauDamping.Limit.CauchyRepair.EnergyLocal
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - energy
  - horizon
---

# Local energy differentiation

## Main theorems

- `aestronglyMeasurable_weight_mul_norm_sq`, `memLp_sobolevMulCoeff` — local private measurability and weighted-integrability helpers.

- `sq_sobolevNormQ_hasDerivAt_local` — dominated energy differentiation with measurability only in its open time window.

## Compatibility notes

Source implementation pending Lean validation. The old global measurability theorem remains
available. This sharper helper uses eventual equality of the squared norm and its integral;
no off-horizon measurability is assumed. Final assembly is tracked by
`MATH-P15a-uniqueness-assembly`.
