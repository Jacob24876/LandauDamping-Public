---
module_path: LandauDamping/Limit/SourceApproximation/PhysicalMoments.lean
import_path: LandauDamping.Limit.SourceApproximation.PhysicalMoments
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - source construction
  - Fourier reconstruction
  - velocity moments
---

# Physical moments of the regularized source construction

## Main theorems

- `hasMixedGevreyDecay_of_gevBound` — packages a Gevrey envelope and fibre continuity as the decay predicate used by physical reconstruction.
- `EpsilonLimitSetup.integrable_regMoment`, `EpsilonLimitSetup.integrable_limitMoment` — turn the concrete Sobolev `L²` representatives into joint coefficient `L¹` functions at the construction's order `q₀=d+1>d`.
- `EpsilonLimitSetup.regMoment_profileReconstruction_tendsto` — upgrades coefficient convergence to pointwise convergence of the reconstructed retained moments.
- `s3RegX_regularized` — extracts bare finite-order velocity-fibre regularity from the concrete construction exports at every order through `⌊m⌋`.
- `profileReconstruction_moment_regularized` — proves the physical moment identity for every retained multi-index at every positive regularization scale and nonnegative time.
- `profileReconstruction_moment_limit` — passes the identity to every horizon's canonical raw `L²` representatives.
- `profileReconstruction_moment_global` — transfers it to the global retained moment family.
- `profileReconstruction_moment_scatCoeff` — transfers it across the almost-everywhere representative choice used by the finite-time scattering coefficient family.

## Mathematical role

The source producer already exports smooth zeroth fibres, the full velocity-moment naming family,
and a compact-horizon Gevrey envelope for every retained moment. This module combines those three
facts with the finite Fourier reconstruction identity, without asking the datum for further
moments or all-order decay. Weighted `L²` convergence at `q₀=d+1` then supplies joint `L¹`
convergence, which closes multiplication by each fixed velocity monomial and passes the identity
to the horizon, global, and finite-time scattering representatives.

## Compatibility notes

The scale belongs to the construction's interval `(0, epsMax]`; the moment order may be any
`q ≤ ⌊P.m⌋`. The physical coefficient sign is the convention fixed by
`IndepMV.physicalMomentCoeff`, with no viscosity or Fourier-normalization factor.

## Deferred tasks

None.
