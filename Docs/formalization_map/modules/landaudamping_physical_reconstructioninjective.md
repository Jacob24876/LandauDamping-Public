---
module_path: LandauDamping/Physical/ReconstructionInjective.lean
import_path: LandauDamping.Physical.ReconstructionInjective
namespace: LandauDamping
dependency_layer: Kinetic
status: production
tags:
  - Fourier reconstruction
  - injectivity
  - source normalization
  - total mass
---

# Injectivity of mixed Fourier reconstruction

## Main definitions

This module adds no definitions.

## Main theorems

- `HasMixedGevreyDecay.memLp_two_fiber` — places each continuously decaying velocity-frequency fibre in `L²`.
- `velocitySynthesis_ae_eq_of_integrable_memLp` — proves almost-everywhere injectivity of source-normalized velocity synthesis on measurable `L¹ ∩ L²` profiles.
- `velocitySynthesis_injective_of_integrable_memLp` — proves injectivity of source-normalized velocity synthesis on continuous `L¹ ∩ L²` profiles without assuming the synthesized functions are integrable.
- `boxCoeff_profileReconstruction` — extracts a single spatial mode from the mixed reconstruction with exact cancellation of the box normalization.
- `profileReconstruction_injective` — proves mixed reconstruction is injective on coefficient fields with joint Gevrey decay.
- `isMixedSynthesis_iff_profileReconstruction` — identifies the independent source synthesis with the repository reconstruction multiplied by the single factor `(2π)^(d/2)`.
- `hasZeroTotalMass_iff_zero_coeff` — identifies zero total source mass with vanishing only at `(k,η)=(0,0)` of the physical coefficient field.

## Mathematical role

These results close the Fourier uniqueness seam needed to compare independently stated physical
solutions with the coefficient-space construction. The proofs pin both spatial and velocity
normalizations through existing convention theorems and use the `L¹ ∩ L²` Plancherel bridge for
velocity injectivity.

## Downstream users

Packet F's independent comparator and final source theorem use reconstruction injectivity,
synthesis equivalence, and the single-mode characterization of zero mass.

## Compatibility notes

The velocity injectivity theorem deliberately requires no integrability premise on either
synthesized function. The zero-mass theorem requires joint physical integrability so its Fubini
normalization identity is meaningful.

## Deferred tasks

None.
