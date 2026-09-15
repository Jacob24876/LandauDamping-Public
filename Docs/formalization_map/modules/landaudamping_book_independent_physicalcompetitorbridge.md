---
module_path: LandauDamping/Book/Independent/PhysicalCompetitorBridge.lean
import_path: LandauDamping.Book.Independent.PhysicalCompetitorBridge
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
tags:
  - independent-statement
  - physical-competitor
  - uniqueness
---

# Independent physical competitor bridge

## Main definitions

None.

## Main theorems

- `massOneCoeff_eq_of_torusSynthesis` — absolutely summable source torus coefficients equal the project mass-one Fourier coefficients of their synthesis.
- `IsPhysicalCompetitor.toLimit` — a source physical competitor for `W` yields the project physical competitor for `-W` with the same horizon, class orders, mass, and physical field.

## Mathematical role

The coefficient uniqueness result identifies the independently supplied density coefficients with
the project's canonical coefficients. This makes the source field sign agree term by term after
negating the kernel. Strong independent trajectory continuity supplies the project's scalar norm
continuity, so the conversion adds no hypotheses.

## Downstream users

The public uniqueness comparator and final finite-source theorem.

## Deferred tasks

None.

## Main theorems

- `periodicX2pi_of_update` — Coordinate update periodicity implies lattice periodicity.
