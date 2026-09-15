---
module_path: LandauDamping/Limit/SourceApproximation/VaryingClassFamily.lean
import_path: LandauDamping.Limit.SourceApproximation.VaryingClassFamily
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - landau-damping
  - epsilon-limit
  - source-approximation
  - uniform-class
---

# `LandauDamping/Limit/SourceApproximation/VaryingClassFamily.lean`

## Main declarations

- `VaryingClassExports` packages every public field, density, energy, and regularity export at one
  diagonal scale together with the internal `RegClass` for that same solution.
- `exists_regClassFamily_uniform_of_approximation` constructs one family for scale-dependent
  admissible data.  Its field constant and threshold precede the datum family, and its class
  constant depends only on the fixed equilibrium parameters and common internal smallness budget.

## Source correspondence

No `alignment:` row is claimed.  Both declarations are quantifier and interface helpers used to
assemble the source-labelled public theorem; they formalize no independently labelled source claim.

## Deferred tasks

None.
