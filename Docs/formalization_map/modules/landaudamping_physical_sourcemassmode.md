---
module_path: LandauDamping/Physical/SourceMassMode.lean
import_path: LandauDamping.Physical.SourceMassMode
namespace: LandauDamping.IndepMV, LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - landau-damping
  - source-approximation
  - total-mass
  - zero-mode
---

# The source total mass and the zero coefficient mode

## Main definitions

None.

## Main theorems

- `SourceDatum.sourceMassIntegrable` — the source datum's retained `L²` moments above the dimension threshold imply the exact iterated integrability used by `sourceTotalMass`.
- `fourierModeNormalization_mul_physCoeff_zero` — identifies `ν_d physCoeff u 0 0` with `((2π)^d)⁻¹ sourceTotalMass u`, reversing the integration order by Fubini.
- `sourceApproxCarrier_totalMass_mode` — gives the exact positive-scale zeroth-mode formula for the coherent Gaussian approximation carrier.
- `tendsto_sourceApproxCarrier_totalMass_mode` — the carrier's coefficient at `(alpha,k,eta)=(0,0,0)` converges to the normalized physical source mass as `eps → 0⁺`.

## Mathematical role

This module connects the independent source's physical total-mass convention to the coefficient
carrier used by the compactness construction. The equality records every normalization explicitly.
The coherent Gaussian symbol is `exp(-eps²)` at the zero frequency, so it is retained in the exact
positive-scale formula and tends to one in the final limit.

## Downstream users

The varying-datum source approximation, initial identification, and global mean-zero assembly.

## Deferred tasks

None.
