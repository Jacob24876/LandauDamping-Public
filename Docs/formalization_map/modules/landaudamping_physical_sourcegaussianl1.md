---
module_path: LandauDamping/Physical/SourceGaussianL1.lean
import_path: LandauDamping.Physical.SourceGaussianL1
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
tags:
  - landau-damping
  - source-approximation
  - gaussian-cutoff
  - convergence
---

# L1 and total-mass convergence of the source Gaussian cutoff

## Main definitions

None.

## Main theorems

- `tendsto_integral_norm_sourceGaussianCutoff_sub` — the positive-width cutoff converges to an integrable source in physical `L¹`.
- `tendsto_sourceTotalMass_sourceGaussianCutoff` — the cutoff's iterated total-mass integral converges to the source total mass.

## Mathematical role

These convergence statements identify the limiting total-mass mode directly from the source.
They remove the need to force every positive-scale approximation to have exactly the source mass.

## Downstream users

The varying-datum source approximation and global mean-zero assembly.

## Deferred tasks

None.
