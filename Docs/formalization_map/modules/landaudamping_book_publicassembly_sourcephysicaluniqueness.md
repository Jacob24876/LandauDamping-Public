---
module_path: LandauDamping/Book/PublicAssembly/SourcePhysicalUniqueness.lean
import_path: LandauDamping.Book.PublicAssembly.SourcePhysicalUniqueness
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
source: cleanld
tags:
  - uniqueness
  - horizons
---

# Physical uniqueness of the source construction

## Main theorems

- `SourceConstruction.eq_of_physicalCompetitor` — Compare against arbitrary competitor lifetimes using a containing construction horizon and a shorter comparison interval.

## Mathematical role

Internal prerequisite for the uniqueness clause of `thm:MV`. This helper does not itself
assert the full independent public theorem. The analytic inputs and class parameters are
explicit internally and must be discharged by the final source assembly.

## Deferred tasks

None within this helper's scope; the final comparator remains blueprint item 53.
