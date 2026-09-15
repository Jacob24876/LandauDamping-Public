---
module_path: LandauDamping/Physical/PhysicalCoeffIdentification.lean
import_path: LandauDamping.Physical.PhysicalCoeffIdentification
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - physical coefficients
  - Fourier synthesis
  - injectivity
---

# Identifying physical coefficients from independent synthesis

## Main definitions

None.

## Main theorems

- `fourierModeNormalization_mul_physCoeff_eq_of_isMixedSynthesis` — identifies an independently synthesized Gevrey coefficient field with the normalized physical analysis coefficients of a periodic physical-class function.

## Mathematical role

This bridge connects coefficient-defined constructed fields to the literal density, mass, and field
of the resulting physical function without assuming a competitor bundle.

## Downstream users

The independent physical competitor constructor uses the identity at zero velocity frequency and
for the full moment family.

## Deferred tasks

None.
