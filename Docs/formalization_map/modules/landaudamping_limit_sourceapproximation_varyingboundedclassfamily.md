---
module_path: LandauDamping/Limit/SourceApproximation/VaryingBoundedClassFamily.lean
import_path: LandauDamping.Limit.SourceApproximation.VaryingBoundedClassFamily
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - source-approximation
  - uniform-constants
---

# Bounded classes for the varying source family

## Main definitions

None.

## Main theorems

- `exists_regClassFamily_uniform_of_approximation_bounded_background_pinned` — the same producer with equalities identifying its numeric threshold and field witnesses.
- `exists_regClassFamily_uniform_of_approximation_bounded_background` — choose threshold and field constant at a prescribed equilibrium background cap before a varying datum, and retain all quantitative exports at the same diagonal family.

## Mathematical role

Exact assembly helper. The additional cap is an internal numerical interface; SourceConstruction supplies it from the displayed analytic moment sum using the retained range `floor P.m ≤ M0`. Each positive-scale approximation supplies its own qualitative class internally. The quantitative constants are uniform in the source datum and approximation scale.

## Downstream users

SourceConstruction.

## Deferred tasks

None within this module.
