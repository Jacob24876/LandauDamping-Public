---
module_path: LandauDamping/Physical/SourceFieldConclusion.lean
import_path: LandauDamping.Physical.SourceFieldConclusion
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - public-assembly
  - scattering
---

# SourceFieldConclusion

## Main theorems

- `fieldSquareSum_le` — Nonnegative component budgets control the complete real square sum (private helper).
- `fieldGevNormVec_le_of_componentBudget` — Take the square root of the finite component budget.
- `GlobalEquationFamily.fieldGevNormVec_le_of_budget` — The global coefficient family controls the independent vector field norm.
- `SourceConstruction.fieldGevNormVec_le_sourceBudget` — The field norm is bounded linearly in the source-size budget.

## Mathematical role

Internal assembly helpers for the independent conclusion. They add no public hypotheses. The source-normalized scattering profile uses signed raw coefficients, without the extra spatial factor required for the older unnormalized reconstruction.
