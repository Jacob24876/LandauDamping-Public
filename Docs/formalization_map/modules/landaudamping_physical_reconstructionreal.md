---
module_path: LandauDamping/Physical/ReconstructionReal.lean
import_path: LandauDamping.Physical.ReconstructionReal
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - Fourier reconstruction
  - conjugate symmetry
  - reality
---

# Reality of conjugate-symmetric reconstructions

## Main theorem

- `velocitySynthesis_star_eq_of_conj_neg` — conjugate reflection of a velocity-frequency profile becomes conjugation of its inverse synthesis.
- `star_profileReconstruction_eq_self_of_conj_neg` — joint conjugate symmetry makes the mixed Fourier reconstruction real-valued.
- `star_profileReconstruction_eq_self_of_conjRefl` — the same conclusion from the repository's fixed-point packaging.

## Mathematical role

The proof pulls complex conjugation through the velocity integral and lattice sum, then reindexes
both Fourier variables by negation.  It closes the analytic bridge between the already propagated
conjugate symmetry of the limiting coefficient family and reality of its reconstructed profile.

## Deferred tasks

None.
