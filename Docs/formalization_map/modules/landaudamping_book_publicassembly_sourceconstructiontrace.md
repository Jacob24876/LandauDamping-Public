---
module_path: LandauDamping/Book/PublicAssembly/SourceConstructionTrace.lean
import_path: LandauDamping.Book.PublicAssembly.SourceConstructionTrace
namespace: LandauDamping.Limit.SourceConstruction
dependency_layer: Kinetic
status: production
tags:
  - landau-damping
  - public-assembly
  - source-construction
  - initial-trace
  - total-mass
---

# Physical trace supplied by the concrete source construction

## Main definitions

None.

## Main theorems

- `tendsto_eLpNorm_boundedSourceApproxCarrier_zero` — the concrete bounded carrier converges in coefficient `L²` to the independent source's zeroth coefficient.
- `globalClassicalSolution_zero_source` — the construction's global solution has the literal independent source as its initial perturbation.
- `globalClassicalSolution_zero_velocityDilate_source` — at the public dilated equilibrium, the full initial trace is exactly `f0(v) + u(x,v)`.
- `bareTrace_globalCoeff_zero_of_sourceTotalMass` — physical zero total mass forces the global bare zero-mode trace to vanish for all nonnegative times.

## Mathematical role

This module turns the abstract convergence-based trace bridge into facts directly callable on a
`SourceConstruction`. Its proofs use the construction's retained family and initial export on the
positive scale window. No continuity of the independent coefficient representative is introduced.

## Downstream users

The final public source-produced four-clause theorem.

## Deferred tasks

None.
