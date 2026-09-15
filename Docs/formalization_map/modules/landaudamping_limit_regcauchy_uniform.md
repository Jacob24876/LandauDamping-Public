---
module_path: LandauDamping/Limit/RegCauchy/Uniform.lean
import_path: LandauDamping.Limit.RegCauchy.Uniform
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
tags:
  - cauchy
  - uniform-convergence
  - regularized-solution
---

# Horizon-uniform regularized Cauchy estimate

## Main definitions

- `regCauchyUniformBound` — a single scalar majorant valid on the whole time horizon.

## Main theorems

- `reg_cauchy_uniform`, `regCauchyUniformBound_tendsto` — bound every time slice by the horizon majorant and prove that majorant vanishes with the two positive scales.

## Mathematical role

Reads the landed Gronwall estimate uniformly in time by monotonically replacing its final time
argument by the horizon. This is the uniform input required for the epsilon-limit construction.

## Downstream users

`LandauDamping.Limit.EpsilonLimit.Existence`.

## Compatibility notes

No new analytic hypothesis is introduced; the theorem consumes the same Layer-D licences.

## Deferred tasks

None.
