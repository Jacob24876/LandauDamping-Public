---
module_path: LandauDamping/Physical/SourceEndpointDerivativeContinuity.lean
import_path: LandauDamping.Physical.SourceEndpointDerivativeContinuity
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - endpoint regularity
  - operator continuity
---

# Endpoint derivative continuity engine

## Main theorem

- `endpointSpaceDerivativeFormula`, `continuousOn_endpointSpaceDerivativeFormula`, `continuousOn_endpointFullDerivativeFormula`, `continuousOn_endpointSolutionFormula` — abstract continuity engines for the pulled-back spatial derivative, the bundled transport derivative, and the scalar solution formula.

## Mathematical role

This helper isolates the topological operator algebra from the Fourier reconstruction.  Consumers
supply continuity of two abstract derivative families; composition with the endpoint shear and
the fixed spatial projections is handled here.

## Deferred tasks

None.
