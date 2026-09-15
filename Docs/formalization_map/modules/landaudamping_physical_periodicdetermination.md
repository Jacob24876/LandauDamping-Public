---
module_path: LandauDamping/Physical/PeriodicDetermination.lean
import_path: LandauDamping.Physical.PeriodicDetermination
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - physical-side
---

# A continuous 2pi-periodic function is determined a.e. on the box

## Main theorems

- `exists_twoPiShift_mem_sourceBox` — the box `(0, 2π]^d` tiles `ℝ^d`: every point has a lattice
  shift into it, by `1 − ⌈z_i/(2π)⌉` coordinatewise.
- `eq_of_ae_boxMeasure_of_continuous_of_periodic` — two continuous `2π`-periodic functions that
  agree almost everywhere on the box agree everywhere.
- `periodicX2pi_profileReconstruction` — `Limit.profileReconstruction` is `2π`-periodic in the
  profile position, unconditionally.

## Mathematical role

The step that turns `Limit.ae_profileReconstruction_physCoeff_of_memPhysHkEll`'s
almost-everywhere position statement into a pointwise one at the point of use, in item 20.4. The
argument is three steps: the disagreement set is open and null on the box, hence empty on the
box's interior; the agreement set is closed, hence contains `[0, 2π]^d`; and the box tiles.

## Interval and regime

Every `d`; every pair of continuous `2π`-periodic complex-valued functions. No integrability, no
summability, no decay.

## Downstream users

`LandauDamping/Book/PublicAssembly/PhysicalUniquenessOn.lean` (item 20.4).

## Deferred tasks

- `MATH-R10-periodic-determination-placement`: this module is general-purpose and belongs in
  `AnalysisBase.Geometry.PeriodicBox`, not in the paper layer. It is here to avoid a cross-repo
  rebuild mid-packet; the register entry names the move and its trigger.
- No `sorry`, no `admit`, no custom `axiom`.
