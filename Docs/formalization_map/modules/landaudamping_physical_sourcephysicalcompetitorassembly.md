---
module_path: LandauDamping/Physical/SourcePhysicalCompetitorAssembly.lean
import_path: LandauDamping.Physical.SourcePhysicalCompetitorAssembly
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - physical competitor
  - density synthesis
  - mass conservation
---

# Source physical competitor assembly

## Main theorem

- `SourceConstruction.sourceDensityCoeff_eq_physCoeff` — identifies the displayed density coefficient with the literal physical zero-frequency coefficient.
- `SourceConstruction.isTorusSynthesis_sourceDensityCoeff` — reconstructs the literal velocity density from those coefficients.
- `SourceConstruction.summable_norm_sourceDensityCoeff` — proves absolute density-mode summability.
- `SourceConstruction.continuousPhysicalHkEllOn_sourcePhysicalSolution` — restricts the constructed physical-class continuity to a horizon.
- `SourceConstruction.summable_norm_sourceFieldCoeff` — proves absolute field-mode summability.
- `SourceConstruction.sourcePhysicalSolution_totalMass` — transfers zero source mass to conservation of the equilibrium mass.
- `SourceConstruction.isPhysicalCompetitor_sourcePhysicalSolution` — packages the constructed all-time extension as the independent physical competitor on every positive finite slab.

## Mathematical role

This module connects the canonical coefficient construction to every literal density, mass, field,
regularity, and PDE clause in the independent physical-competitor predicate.

## Deferred tasks

None.
