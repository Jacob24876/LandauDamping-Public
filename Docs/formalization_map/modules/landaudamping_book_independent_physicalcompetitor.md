---
module_path: LandauDamping/Book/Independent/PhysicalCompetitor.lean
import_path: LandauDamping.Book.Independent.PhysicalCompetitor
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
tags:
  - uniqueness
  - physical-competitor
  - independent-statement
---

# Independent physical competitor

## Main definitions

- `IsPhysicalCompetitor` — the finite-horizon physical competitor, including actual function-space continuity, density and field licences, constant mass, and the Vlasov equation.

## Main theorems

- `IsPhysicalCompetitor.norm_continuous` — function-space continuity implies continuity of the displayed scalar physical norm.

## Mathematical role

This is Packet F item 50's source-facing uniqueness class. Its field coefficients use the source
sign `+i k_j W(k) ρ̂(k)` and its regularity clauses use the source's forward horizon.

## Downstream users

The physical-class comparator and final independent theorem.

## Deferred tasks

None.
