---
module_path: LandauDamping/Book/PublicAssembly/PhysicalUniquenessSchwartz.lean
import_path: LandauDamping.Book.PublicAssembly.PhysicalUniquenessSchwartz
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
source: cleanld
tags:
  - uniqueness
  - horizons
---

# Physical uniqueness on smaller horizons

## Main theorems

- `EpsilonLimitEquationSetup.classicalSolution_eq_of_physicalCompetitor_subhorizon` — Recover pointwise equality of physical solutions from coefficient uniqueness on any contained comparison interval.

## Mathematical role

Internal prerequisite for the uniqueness clause of `thm:MV`. This helper does not itself
assert the full independent public theorem. The analytic inputs and class parameters are
explicit internally and must be discharged by the final source assembly.

## Deferred tasks

None within this helper's scope; the final comparator remains blueprint item 53.
