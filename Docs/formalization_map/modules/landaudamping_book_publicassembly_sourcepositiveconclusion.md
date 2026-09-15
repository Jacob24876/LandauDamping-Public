---
module_path: LandauDamping/Book/PublicAssembly/SourcePositiveConclusion.lean
import_path: LandauDamping.Book.PublicAssembly.SourcePositiveConclusion
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - public-assembly
  - scattering
---

# SourcePositiveConclusion

## Main definitions

- `sourceConclusionConst` — A single numerical constant covers the field and scattering estimates.

## Main theorems

- `sourceConclusionConst_pos` — The common constant is positive.
- `SourceConstruction.mvConclusion_positive` — The full independent conclusion for positive source size, using the same constructed physical solution and one scattering witness.

## Mathematical role

Internal assembly helpers for the independent conclusion. They add no public hypotheses. The source-normalized scattering profile uses signed raw coefficients, without the extra spatial factor required for the older unnormalized reconstruction.
