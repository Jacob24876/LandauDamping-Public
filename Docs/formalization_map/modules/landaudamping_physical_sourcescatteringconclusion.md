---
module_path: LandauDamping/Physical/SourceScatteringConclusion.lean
import_path: LandauDamping.Physical.SourceScatteringConclusion
namespace: LandauDamping
dependency_layer: Kinetic
status: production
source: cleanld
alignment:
  - label: thm:MV
    declaration: IndepMV.normalizedScatteringRate_of_internal
    status: partial
    divergence: This helper converts the coefficient rate for the unnormalized physical reconstruction, including its spatial factor; the final source-normalized theorem instead uses SourceScatteringPhysical and SourceTransportScattering with signed raw coefficients.
tags:
  - scattering
  - norm conversion
  - normalization
---

# Source scattering conclusion normalization

## Main declarations

- `IndepMV.gevMixedNorm_eq_gevL2Norm` — identifies the independent and internal mixed Gevrey norms under the exact measurability and finiteness licences.
- `Limit.gevL2Norm_smul` — records exact scalar homogeneity.
- `IndepMV.normalizedScatteringCoeff` — applies the physical moment sign and the single spatial Fourier normalization.
- `IndepMV.gevMixedNorm_normalizedScatteringCoeff_sub`, `IndepMV.normalizedScatteringRate_of_internal` — convert one coefficient difference and the finite summed rate.

## Mathematical role

These declarations turn the raw internal scattering estimate into the convention read by
`IndepMV.MVConclusion`. The degree sign has unit norm. The sole surviving scale factor is
`fourierModeNormalization d`; the source-size dependence stays linear and unchanged.

## Deferred tasks

None.
