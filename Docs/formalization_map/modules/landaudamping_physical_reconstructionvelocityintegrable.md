---
module_path: LandauDamping/Physical/ReconstructionVelocityIntegrable.lean
import_path: LandauDamping.Physical.ReconstructionVelocityIntegrable
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - velocity integrability
  - physical Sobolev class
---

# Pointwise velocity integrability

## Main theorem

- `integrable_fibre_of_completion_bounds` — the completion Sobolev budget makes every spatial fibre velocity-integrable.

## Mathematical role

This records the exact all-position consequence needed by physical density reconstruction.  It
specializes the existing position-Sobolev dominating envelope at `N = d + 1`; no almost-everywhere
loss or extra velocity moment is introduced.

## Deferred tasks

None.
