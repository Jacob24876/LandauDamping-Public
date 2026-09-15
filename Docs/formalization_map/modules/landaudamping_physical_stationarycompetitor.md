---
module_path: LandauDamping/Physical/StationaryCompetitor.lean
import_path: LandauDamping.Physical.StationaryCompetitor
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
source: cleanld
tags:
  - equilibrium
  - uniqueness
---

# Stationary physical competitor

## Main declarations

- `stationaryDensityCoeff` — the density integral in spatial mode zero, with all other modes zero.
- `isPhysicalCompetitor_stationary` — a real Schwartz equilibrium with physical Sobolev membership gives the full independent competitor bundle on every finite horizon, with zero field.

## Mathematical role

This internal helper assembles the stationary witness for the exact-zero source datum.
The final constructor supplies the displayed physical Sobolev membership; it is not an
additional public equilibrium assumption.

## Deferred tasks

None within this helper; final exact-zero MVConclusion assembly remains item 53.
