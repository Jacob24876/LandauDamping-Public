---
module_path: LandauDamping/Physical/SourceScatteringPhysical.lean
import_path: LandauDamping.Physical.SourceScatteringPhysical
namespace: LandauDamping.Limit.SourceConstruction
dependency_layer: Kinetic
status: production
tags:
  - public-assembly
  - scattering
---

# SourceScatteringPhysical

## Main theorems

- `weighted_scattering_rate_with_source_profile` — One scattering witness has the uniform analytic-cap rate, smooth source-normalized synthesis, and all retained physical moments.

## Mathematical role

Internal assembly helpers for the independent conclusion. They add no public hypotheses. The source-normalized scattering profile uses signed raw coefficients, without the extra spatial factor required for the older unnormalized reconstruction.
