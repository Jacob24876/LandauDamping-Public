---
module_path: LandauDamping/Physical/SourcePhysicalMomentIdentity.lean
import_path: LandauDamping.Physical.SourcePhysicalMomentIdentity
namespace: LandauDamping
dependency_layer: Kinetic
status: production
tags:
  - velocity moments
  - equilibrium synthesis
---

# Physical moment synthesis identities

## Main theorem

- `IndepMV.isMixedSynthesis_physicalEquilibriumMoment` — the signed canonical equilibrium coefficient synthesizes the literal Schwartz velocity moment.
- `Limit.profileReconstruction_add_of_decay` — derives reconstruction additivity directly from two Gevrey envelopes.
- `IndepMV.isMomentSynthesisOn_of_profileReconstruction` — packages normalized reconstruction and retained moment identities into finite independent moment synthesis.
- `Limit.profileReconstruction_coeffShear_of_decay` — coefficient shear becomes translation in the synthesized position variable.
- `Limit.GlobalEquationFamily.globalMomentRep_ae_eq_globalMoment` — identifies the retained representative almost everywhere.
- `Limit.SourceConstruction.profileReconstruction_sheared_globalMoment` — reconstructs the sheared retained global moment.
- `Limit.SourceConstruction.profileReconstruction_fullPhysicalMoment` — proves the canonical full reconstruction identity on the retained range.
- `Limit.SourceConstruction.fullMomentSynthesisOn` — supplies finite independent moment synthesis for the canonical full family.
- `Limit.SourceConstruction.synth_fullPhysicalMomentCoeff_zero_eq_globalClassicalSolution` — identifies the zeroth synthesis exactly with the global physical solution on each horizon.

## Mathematical role

This supplies the zero-mode equilibrium leaf used when the full constructed coefficient family is
combined with the sheared limiting profile family.

## Deferred tasks

None.
