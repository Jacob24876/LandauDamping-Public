---
module_path: LandauDamping/Book/Independent/ScatteringProfile.lean
import_path: LandauDamping.Book.Independent.ScatteringProfile
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
tags:
  - scattering
  - physical-synthesis
  - gevrey
---

# Smooth physical scattering profile

## Main definitions

- `synth` — the source-normalized inverse synthesis of one mixed coefficient field.
- `scatteringProfile` — the physical profile synthesized from the zeroth limiting moment.

## Main theorems

- `contDiff_synth_of_finiteGevreyCoeff` — positive-radius finite Gevrey coefficients synthesize a smooth physical function.
- `scatteringProfile_smooth` — the corresponding result for the limiting scattering profile.

## Mathematical role

This supplies Packet E item 46. Exponential weighted square integrability yields every polynomial
frequency `L¹` moment, which licenses all-order differentiation of the inverse synthesis.

## Downstream users

The retained scattering-moment synthesis theorem and final independent public statement.

## Deferred tasks

None.
