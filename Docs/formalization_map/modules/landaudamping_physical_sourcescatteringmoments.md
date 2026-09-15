---
module_path: LandauDamping/Physical/SourceScatteringMoments.lean
import_path: LandauDamping.Physical.SourceScatteringMoments
namespace: LandauDamping.Limit.SourceConstruction
dependency_layer: Kinetic
status: production
source: cleanld
alignment:
  - label: thm:MV
    declaration: weighted_scattering_rate_with_physical_moments
    status: partial
    divergence: This theorem proves only the scattering-profile compatibility clause, including smoothness and every retained physical moment while preserving the quantitative coefficient bounds and rate. The full physical-class and independent-statement assembly remains separate.
tags:
  - scattering
  - velocity moments
  - source construction
---

# Physical moments of the constructed scattering profile

## Main theorem

- `weighted_scattering_rate_with_physical_moments` — retains the constructed scattering coefficient and its quantitative Gevrey convergence rate, and proves that its actual reconstructed profile is smooth and has the independently normalized retained moment family through order `floor(m)-1`.

## Mathematical role

The quantitative scattering coefficient supplied by the source construction is not assumed to
have compatible moments. Its compatibility is derived from the finite-time scattering
coefficients, their physical moment identities, and their Gevrey weighted convergence. The final
profile is the internal reconstruction itself, so its independent coefficient family contains
exactly one spatial Fourier normalization factor.

## Deferred tasks

None.
