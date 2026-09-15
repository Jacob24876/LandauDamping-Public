---
module_path: LandauDamping/Limit/DensityThreshold.lean
import_path: LandauDamping.Limit.DensityThreshold
namespace: LandauDamping
dependency_layer: Stability
status: production
source: p11-density-source-easy-terms
tags:
  - regularization
  - positivity
---

# Nonempty density regularization window

## Main theorems

- `Density.CdefFlat_nonneg` — the defect constant is nonnegative at nonnegative input constants.
- `Limit.EquilibriumClass.density_eps1_pos` — every admissible equilibrium has a positive corrected threshold, including zero defect.

## Mathematical role

Specializes the corrected sufficient threshold to the existing equilibrium fields. No nonzero
equilibrium or strictly positive defect is required.

## Deferred tasks

`MATH-R10-fielddamping-eps1-nonvacuity` retains validation of these saved proofs and their internal
application in the public field-damping constructors. The carried positivity argument is removed
in source; Lean checks are deferred by user instruction.
