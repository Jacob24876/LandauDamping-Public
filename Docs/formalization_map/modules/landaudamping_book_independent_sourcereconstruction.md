---
module_path: LandauDamping/Book/Independent/SourceReconstruction.lean
import_path: LandauDamping.Book.Independent.SourceReconstruction
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
---

# Source synthesis and physical reconstruction

## Main declarations

- `fourierMode_eq_normalization_posChar`, `velocityMode_eq_velChar` — explicit character conventions.
- `profileReconstruction_eq_source_sum` — exchange the countable lattice sum and velocity integral using global coefficient integrability, with exactly one spatial normalization factor.
- `SourceDatum.source_eq_reconstruction` — recover the literal independent source from its zeroth retained coefficient.

## Mathematical role

The source coefficient representatives need only be measurable. Their positive Gevrey radius
supplies integrability, which justifies the reconstruction integral without imposing continuity
on the chosen representatives. The factor `(fourierModeNormalization d)⁻¹` converts from the
internal normalized spatial basis to the source's unnormalized basis.

## Main theorems

- `mixedCoeffExtend_sub` — Coefficient extension respects subtraction.
- `profileReconstruction_sub_of_integrable` — Reconstruction respects subtraction under explicit integrability.
