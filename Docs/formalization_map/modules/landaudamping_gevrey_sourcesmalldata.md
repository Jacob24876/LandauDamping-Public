---
module_path: LandauDamping/Gevrey/SourceSmallData.lean
import_path: LandauDamping.Gevrey.SourceSmallData
namespace: LandauDamping
dependency_layer: Kinetic
status: production
tags:
  - r12
  - source-smallness
---

# `LandauDamping/Gevrey/SourceSmallData.lean`

## Main definitions

- `SourceSmallData` — positive smallness scale, finite Gevrey energies at polynomial order zero and radius `P.lam1`, and their square-root sum bounded by the scale.

## Main theorems

- `SourceSmallData.to_smallDataAt` — the source budget implies the internal polynomial budget at any strict lower nonnegative radius, with the uniform absorption factor.

## Mathematical role

The public smallness predicate contains no additional polynomial weight. Its finiteness field
prevents the extended-real norm from using the junk value of `toReal` at infinity. The existing
source-to-physical Fourier conventions are a separate interface; this module states the
coefficient-side norm comparison.
