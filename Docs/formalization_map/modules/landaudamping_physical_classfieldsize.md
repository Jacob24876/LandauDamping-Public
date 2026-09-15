---
module_path: LandauDamping/Physical/ClassFieldSize.lean
import_path: LandauDamping.Physical.ClassFieldSize
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - plancherel
  - uniqueness
  - physical-side
---

# The `UnregClassOn` size fields at a member of the physical class

## Main theorems

- `physFamilyScale`, `norm_physFamilyScale`, `mixedCoeffUncurry_physCompetitorFamily` — the fixed
  scalar `ν_d·(−1)^{|α|}` relating the class's coefficient family to the moment coefficient.
- `physFamilySizeConst` and `fourierModeNormalization_sq_mul_physCoeffSizeConst` — the size
  constant of the family, and **the cancellation as a checked identity**.
- `weightedCoeffSq_physCompetitorFamily_le` — the weighted coefficient square of the family.
- `integrable_sq_weighted_physCompetitorFamily` — blueprint item 19.21 (`hL2`).
- `weightedCoeffSq_physCompetitorFamily_ne_top` — item 19.22 (`hfin`).
- `sobolevNormQ_physCompetitorFamily_le`, `xmidNorm_physCompetitorFamily_le` — the time-frozen
  half of item 19.23 (`hbound`).
- `s3RegX_physCompetitorFamily` — item 19.20 (`hS3` and `hS3mid`, one statement at a variable
  weight order, to be instantiated twice).

## Mathematical role

**The `ν_d` cancels, and that is a check.** `Limit.physCompetitorFamily` carries
`ν_d = (2π)^{-d/2}`, and the mixed Plancherel identity for `Limit.physCoeff` has constant
`(2π)^d`. Their product is `1`, so the family's size constant is the analysis map's with the
`(2π)^d` gone. The two normalizations were fixed for unrelated reasons — `ν_d` so that
`Limit.profileReconstruction` inverts the analysis map, the `(2π)^d` by this repository's
unnormalized velocity convention — so the cancellation is evidence that the family is the
Plancherel-normalized object, not bookkeeping.

**`hS3` is free.** `FieldTrace.s3RegX_flat_of_fibre_L2` already builds the whole `S3RegX` bundle
from four inputs, all landed at a physical competitor: the velocity-moment naming equations
(item 19.29), smoothness of the bare zeroth fibre (item 19.19), fibrewise measurability
(item 19.17), and fibrewise `L²` control one Cauchy–Schwarz order `d + 1` above — which is this
module's own `hL2` shape. Item 19.20 therefore costs no new analysis; it costs one order of the
weight, and the class floor pays it.

## Interval and regime

Every `d`, `K`, `L`, `n ≤ K`, `β` with `|β| ≤ L` and `d < 2(L − |β|)`; `u` in the class and
fibrewise `2π`-periodic in position; every real weight order `σ ≤ n`, with one further
Cauchy–Schwarz order spent by the `S3` bundle.

## Downstream users

The Layer E assembly of `_formalization/r10_physical_uniqueness.blueprint.md` (item 19.32).

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
