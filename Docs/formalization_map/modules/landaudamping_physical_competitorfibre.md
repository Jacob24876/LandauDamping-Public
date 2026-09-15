---
module_path: LandauDamping/Physical/CompetitorFibre.lean
import_path: LandauDamping.Physical.CompetitorFibre
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - uniqueness
  - physical-side
---

# The fibrewise hypotheses of the inversion, at a member of the physical class

## Main theorems

- `exists_fibreDominating_of_memPhysHkEll` — a single integrable `G : ℝ^d → ℝ` with
  `‖u x v‖ ≤ G v` at **every** position `x`.
- `integrable_fibre_of_memPhysHkEll` — hypothesis 2 of item 19.9, at every position.
- `continuous_velocityAnalysis_position_of_memPhysHkEll` — hypothesis 4.
- `periodicX2pi_velocityAnalysis` — hypothesis 5.
- `summable_norm_physCoeff_of_memPhysHkEll` — hypothesis 6.

## Mathematical role

`Limit.profileReconstruction_physCoeff_at` (item 19.9) asks for six analytic facts. Five of them
hold at every position; this module supplies four of those five from `Limit.MemPhysHkEll` (the
fifth, continuity of the fibre, is `Limit.contDiff_velocityFibre` and needs nothing new).

The engine is the position-Sobolev embedding `Limit.norm_le_positionSupConst_mul_fibre`, which
had no users before this module. It bounds the value at `x` by the box averages of `u` and of its
**pure position** derivatives of order `2N`, both functions of the velocity alone; Fubini makes
them integrable in `v`. No mixed position–velocity derivative enters, which is what makes the
majorant affordable — and is exactly the line the fifth hypothesis cannot stay on
(`MATH-R10-inversion-everywhere-z`).

## Interval and regime

Every `d`, `K`, `L`, `N` with `1 ≤ N`, `d < 2N`, `2N + 1 ≤ K`, `d < 2L`; `u` `2π`-periodic in
position and in `H^K_L`. No horizon, no time, no smallness, no Gevrey radius.

## Downstream users

`LandauDamping/Physical/CompetitorInversion.lean`.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
