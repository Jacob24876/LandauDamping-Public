---
module_path: LandauDamping/Physical/SourcePhysicalMomentSynthesis.lean
import_path: LandauDamping.Physical.SourcePhysicalMomentSynthesis
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - velocity moments
  - source synthesis
  - free transport
---

# Physical moment coefficients of the constructed solution

## Main declarations

- `IndepMV.isMixedSynthesis_of_zeroMode` — lifts a velocity synthesis supported at spatial mode zero to mixed synthesis.
- `SourceConstruction.fullInternalMomentCoeff`, `SourceConstruction.fullPhysicalMomentCoeff`, `SourceConstruction.fullPhysicalMomentCoeff_apply` — combine the equilibrium and sheared global profile families and expose the exact degree sign used by independent synthesis.

## Mathematical role

The full coefficient family adds the equilibrium zero-mode family to the free-transport shear of
the limiting profile moments.  The independent physical family applies the degree sign once and
contains no additional spatial Fourier normalization.

## Deferred tasks

None.

## Main theorems

- `SourceConstruction.fullPhysicalMomentCoeff_zero` — The zeroth full physical coefficient is the constructed equilibrium-plus-perturbation family.
