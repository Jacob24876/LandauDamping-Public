---
module_path: LandauDamping/Gevrey/SharpRadius.lean
import_path: LandauDamping.Gevrey.SharpRadius
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - initial-data
  - radius-loss
  - smallness
  - r12
---

# `LandauDamping/Gevrey/SharpRadius.lean`

## Main definitions

- `gevreyNormSharpAt` — the sharp initial coefficient norm at a free radius.
- `sharpAbsorbConst` — the existing polynomial/Gevrey absorption constant at half the available
  radius gap.
- `sourceThreshold` — the internal threshold divided by that absorption cost at `datumRadius`.

## Main theorems

- `gevreyNormSharpAt_nonneg`, `sharpAbsorbConst_pos`, `sourceThreshold_pos` — positivity facts.
- `sharpWeightAt_le_sourceWeight`, `sharpEnergyAt_le_sourceEnergy`, `sharpNormAt_le_sourceNorm` — pointwise, extended-energy, and real-norm radius-loss comparisons.
- `gevreyNormB_zero_le_sharpAt_of_lam_zero_le`, `gevreyNormB_zero_le_sharpAt` — comparison of the
  initial `B` norm with a sharp norm above the zero-time solution radius, and its datum-radius
  specialization.

## Mathematical role

The advertised source norm remains at `P.lam1`. A strict loss to `mu < P.lam1` absorbs the
polynomial order `P.sigma + P.b + 5` through the sharp stretched-exponential constant. The
`weightedCoeffSq` and `toReal` comparisons retain explicit finiteness where it is logically needed.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
