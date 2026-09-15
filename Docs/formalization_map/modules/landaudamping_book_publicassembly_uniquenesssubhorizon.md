---
module_path: LandauDamping/Book/PublicAssembly/UniquenessSubhorizon.lean
import_path: LandauDamping.Book.PublicAssembly.UniquenessSubhorizon
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
source: cleanld
tags:
  - uniqueness
  - horizons
---

# Coefficient uniqueness on smaller horizons

## Main theorems

- `EpsilonLimitEquationSetup.unique_against_unregClassOn_subhorizon` — Construct the limiting class independently, restrict its horizon, and compare after synchronizing internal class parameters.

## Mathematical role

Internal prerequisite for the uniqueness clause of `thm:MV`. This helper does not itself
assert the full independent public theorem. The analytic inputs and class parameters are
explicit internally and must be discharged by the final source assembly.

## Deferred tasks

None within this helper's scope; the final comparator remains blueprint item 53.
