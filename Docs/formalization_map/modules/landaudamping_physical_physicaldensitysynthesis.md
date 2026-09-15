---
module_path: LandauDamping/Physical/PhysicalDensitySynthesis.lean
import_path: LandauDamping.Physical.PhysicalDensitySynthesis
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - physical density
  - Fourier synthesis
  - physical class
---

# Fourier synthesis of the literal physical density

## Main definitions

None.

## Main theorems

- `summable_norm_boxCoeff_density_of_memPhysHkEll` — proves absolute summability of the literal density's box coefficients from periodic physical Sobolev membership.
- `hasSum_physCoeff_zero_fourierMode_density_of_memPhysHkEll` — reconstructs the literal density from the zero-velocity-frequency physical coefficients.
- `isTorusSynthesis_density_of_memPhysHkEll`, `sourceTotalMass_eq_boxVolume_mul_densityCoeff` — translate the reconstruction to the independent spatial-character convention and identify total mass with box volume times the density zero mode.

## Mathematical role

The module identifies the coefficient-space density with the literal velocity integral without
assuming a competitor bundle or interchanging an infinite spatial series with the velocity integral.

## Downstream users

The independent physical competitor constructor uses this synthesis identity for its density clause.

## Deferred tasks

None.
