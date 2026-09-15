---
module_path: LandauDamping/Book/PublicAssembly/IndependentConstruction.lean
import_path: LandauDamping.Book.PublicAssembly.IndependentConstruction
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - comparator
  - construction
  - finite-moments
---

# Construction from the independent assumptions

## Main theorems

- `exists_sourceConstruction_independent` — uniform construction from finite independently synthesized equilibrium moments and a finite source datum.

## Mathematical role

The internal analytic equilibrium licences are derived from the public assumptions and returned
with the construction. Constants are chosen before the potential, equilibrium, and perturbation.
The internal potential is the negative of the public potential, matching the public field sign.
This is the input/construction bridge used by the final comparator, not the full public theorem.

## Deferred tasks

None.
