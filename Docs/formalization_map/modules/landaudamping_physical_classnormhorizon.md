---
module_path: LandauDamping/Physical/ClassNormHorizon.lean
import_path: LandauDamping.Physical.ClassNormHorizon
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - uniqueness
  - physical-side
  - free-transport
---

# The competitor's class norm is bounded uniformly on the horizon

## Main theorems

- `PhysicalCompetitor.exists_bound_physHkEllNorm_physProfile` — a single constant `M`, bound
  **before** `t`, dominating `physHkEllNorm K L (physProfile f0 F t)` at every `t` in `[0, T]`.

## Mathematical role

`Limit.PhysicalCompetitor.hcont` says the class norm of `F(t)` is continuous on the **compact**
`[0, T]`, and that is the only reason `cleanLD.tex` states it. This module spends it, once, in the
form Layer D needs.

The constant is what makes the FTC–Fubini route work (`MATH-R10-time-derivative-route`): the `L¹`
bounds of `LandauDamping/Physical/ClassL1Bounds.lean` all read "constant times
`physHkEllNorm K L u`" with the constant independent of `u`, so a uniform bound on the class norm
of the profile is exactly a uniform-in-time `L¹` bound on everything the profile equation's
right-hand side is built from.

Three landed steps and nothing else: `Limit.physHkEllNorm_sub_schwartz_le` (the perturbation),
`Limit.exists_physHkEllNorm_shear_bound` (the free-transport shear, at cost `(1+T)^K`), and
`IsCompact.exists_bound_of_continuousOn` applied to `hcont`.

## Interval and regime

Every `d`, `K`, `L`, every horizon `0 ≤ T`. No smallness, no Gevrey, no `ε`.

## Downstream users

`LandauDamping/Physical/ProfileIntegral.lean`; blueprint items 19.23, 19.25 and 19.30.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
