---
module_path: LandauDamping/Book/PublicAssembly/SourceInitialTrace.lean
import_path: LandauDamping.Book.PublicAssembly.SourceInitialTrace
namespace: LandauDamping.Limit.GlobalEquationFamily
dependency_layer: Kinetic
status: production
tags:
  - landau-damping
  - public-assembly
  - source-approximation
  - initial-trace
  - total-mass
---

# Literal source trace for varying regularized data

## Main definitions

None.

## Main theorems

- `globalClassicalSolution_zero_of_source_eLpNorm_tendsto` — coefficient `L²` convergence of the varying regularized datum identifies the global solution's initial perturbation with the literal independent source at every physical point.
- `bareTrace_globalCoeff_zero_of_initial_tendsto` — pointwise convergence of the regularized initial mass mode to zero propagates to the global bare trace at every nonnegative time.

## Mathematical role

The global family does not need an exact common regularized initial coefficient. Its canonical
initial representative is identified in the coefficient `L²` equivalence class, and reconstruction
respects that a.e. equality. The independent source reconstruction theorem then turns the second
initial summand into the literal source function. The companion theorem transfers the source's
zero total-mass limit through the already-landed conservation law.

## Downstream users

The concrete source construction and the final public four-clause theorem.

## Deferred tasks

None.
