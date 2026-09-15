---
module_path: LandauDamping/Physical/ReconstructionMoments.lean
import_path: LandauDamping.Physical.ReconstructionMoments
namespace: LandauDamping
dependency_layer: Kinetic
status: production
tags:
  - Fourier reconstruction
  - velocity moments
  - finite regularity
---

# Velocity moments of Fourier reconstruction

## Main definitions

- `physicalMomentCoeff` — converts a stored frequency-derivative moment to the physical coefficient convention by the sign `(-1)^|α|`, with no additional normalization.

## Main theorems

- `velocitySynthesis_moment_of_S3RegX` — identifies multiplication of one mode's inverse synthesis by `v^α` with the signed synthesis of the retained `α`-moment.
- `profileReconstruction_moment_of_S3RegX` — lifts the one-mode identity through the absolutely convergent spatial Fourier reconstruction.

## Mathematical role

The module supplies the finite-scale identity used before passing velocity moments to the global
regularization limit. It reuses the finite-coordinate Fourier multiplier and the `X d` to
Euclidean carrier bridge, so its regularity and naming assumptions stop at the explicit retained
degree `q`.

## Downstream users

Packet E's closed multiplication argument uses this identity to identify the inverse image of a
signed limiting coefficient moment with `v^α` times the zeroth physical profile.

## Compatibility notes

The result assumes `S3RegX q` for the bare zeroth fibre and joint Gevrey decay only for the zeroth
and selected moment fields. It introduces no all-order Schwartz hypothesis and no extra moment
index beyond `|α| ≤ q`.

## Deferred tasks

None.
