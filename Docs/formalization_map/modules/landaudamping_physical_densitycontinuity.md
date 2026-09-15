---
module_path: LandauDamping/Physical/DensityContinuity.lean
import_path: LandauDamping.Physical.DensityContinuity
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - density
  - physical-class
---

# Continuity of the literal density

## Main theorems

- `exists_uniform_fibreL1_bound` — one class-dependent constant bounds the velocity L1 norm at every position.
- `exists_density_distance_bound` — literal density differences are bounded by the physical class distance, uniformly in position.
- `continuous_density_of_memPhysHkEll` — each physical class member has continuous spatial density.
- `continuousOn_density_of_continuousPhysicalHkEllOn` — strong class continuity gives joint density continuity on the same time set.

## Mathematical role

These helpers use only periodicity and the physical class. The constants are chosen before the
functions and positions. The argument reuses position Sobolev control and integrability of velocity
moments; it imposes no further source moment condition.

## Deferred tasks

None.
