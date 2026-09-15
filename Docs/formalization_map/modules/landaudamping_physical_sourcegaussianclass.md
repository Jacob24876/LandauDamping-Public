---
module_path: LandauDamping/Physical/SourceGaussianClass.lean
import_path: LandauDamping.Physical.SourceGaussianClass
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
tags:
  - landau-damping
  - source-approximation
  - gaussian-cutoff
  - physical-class
---

# A Gaussian-cutoff source datum is in the all-order physical class

## Main definitions

None.

## Main theorems

- `SourceDatum.memPhysSchwartz_sourceGaussianCutoff` — a positive-width Gaussian cutoff of a source datum has every joint derivative of every velocity moment in `L²`, hence belongs to `Limit.MemPhysSchwartz`.
- `memLp_norm_iteratedFDeriv_comp_snd` — lifts velocity derivative integrability to the physical product space.
- `memLp_iteratedFDeriv_schwartz_mul_bounded` — controls each Leibniz term by Gaussian decay and the source derivative bound.

## Mathematical role

This is the joint regularity step in the coherent physical approximation. Uniform bounds for all
source derivatives combine with Gaussian decay through the finite Leibniz estimate. It strengthens
the previously available fixed-position Schwartz-fibre statement to the full physical product
class required by the datum bridge.

## Downstream users

`LandauDamping/Physical/SourceApproximation.lean`.

## Deferred tasks

None.
