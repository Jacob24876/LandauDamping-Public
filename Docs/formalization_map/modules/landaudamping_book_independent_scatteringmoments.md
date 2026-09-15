---
module_path: LandauDamping/Book/Independent/ScatteringMoments.lean
import_path: LandauDamping.Book.Independent.ScatteringMoments
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
tags:
  - scattering
  - velocity moments
  - synthesis normalization
---

# Source-compatible scattering moments

## Main theorems

- `synth_eq_inv_fourierModeNormalization_mul_profileReconstruction` — identifies the independent source synthesis with the internal reconstruction divided by the spatial normalization.
- `isMixedSynthesis_synth` — verifies the independent synthesis convention directly from `synth`.
- `scatteringProfile_momentSynthesisOn` — the signed limiting coefficients synthesize every retained moment of the source-normalized scattering profile.
- `reconstructedProfile_momentSynthesisOn` — for the internal unnormalized reconstruction, the independent coefficient family has exactly one additional spatial normalization factor.

## Mathematical role

The module converts reconstruction-level scattering moment identities into the literal synthesis
predicate used by the independent theorem. It records both normalizations explicitly. For
`scatteringProfile finf = synth (finf 0)`, the coefficient is only
`(-1)^|α| finf α`. For the internal profile `profileReconstruction (finf 0)`, it is
`fourierModeNormalization d * (-1)^|α| finf α`.

## Deferred tasks

None.
