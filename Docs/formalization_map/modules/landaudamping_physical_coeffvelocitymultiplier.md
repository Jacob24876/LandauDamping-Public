---
module_path: LandauDamping/Physical/CoeffVelocityMultiplier.lean
import_path: LandauDamping.Physical.CoeffVelocityMultiplier
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - fourier-multiplier
  - velocity-moments
  - uniqueness
  - physical-side
---

# The iterated velocity multiplier, with hypotheses a physical competitor meets

## Main theorems

- `norm_le_sum_norm_apply_single` — a functional on the velocity factor is bounded by the sum of
  its `d` coordinate values; the crude decomposition that turns a full Fréchet derivative into
  `d` directional ones.
- `norm_iteratedFDeriv_iterate_velocityStepDeriv_le` — `m` velocity derivatives cost `m` orders,
  at every outer order (the landed `Limit.norm_iterate_velocityStepDeriv_le` is the zero case).
- `velocityAnalysis_iterate_velocityStepDeriv` — the fibrewise iterated multiplier.
- `physCoeff_iteratedVelocityDeriv_ae` — **the multiplier from almost-everywhere fibre
  hypotheses.**
- `contDiff_iterate_velocityStepDeriv`, `contDiff_velocityFibre`,
  `integrable_iteratedVelocityDeriv_physMoment` — the three regularity/integrability facts the
  class instance spends.
- `physCoeff_iteratedVelocityDeriv_of_memPhysHkEll` — **the multiplier at a member of the
  physical class**, every hypothesis discharged.

## Mathematical role

`Limit.physCoeff_iteratedVelocityDeriv` (`Physical/Envelope.lean`) already proves this identity,
but its hypothesis package asks for the fibrewise integrability of every iterate **at every
position**, and the physical class is an `L²` statement on the product: it gives positions only
almost everywhere. Closing that gap by a sup-in-position embedding (`Physical/PositionSup.lean`)
would cost roughly `d + 2` further derivatives on top of the `5d + 6` the size fields already
need, pushing the class order past `Limit.physClassFloorK`.

**The gap does not need closing.** `Limit.physCoeff` is by definition a box *integral* in the
position variable, so an identity holding for almost every position is enough, and the landed
`Limit.boxCoeff_congr_ae` (`Physical/MomentDeriv.lean`) is that observation. The whole multiplier then reduces to the fibrewise one,
`Limit.velocityAnalysis_fderiv_single`, iterated on almost every velocity fibre — and "almost
every fibre is integrable" is exactly what Fubini reads off the joint integrability that
`Physical/ClassVelocityBounds.lean` supplies. No differentiation under the box integral, no
position sup bound, and **no derivative beyond order `n`**.

## Interval and regime

Every `d`, `i`, `n`, `k`, `ξ`. At the class instance: every `K, L` with `n ≤ K`, `|β| ≤ L` and
the slack `d < 2(L − |β|)`.

## Downstream users

`LandauDamping/Physical/CoeffWeightedL2.lean` and the Layer C size fields.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
