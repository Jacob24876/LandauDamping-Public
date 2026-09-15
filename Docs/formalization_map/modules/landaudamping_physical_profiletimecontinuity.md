---
module_path: LandauDamping/Physical/ProfileTimeContinuity.lean
import_path: LandauDamping.Physical.ProfileTimeContinuity
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - uniqueness
  - physical-side
---

# The profile's continuity in time, including the left endpoint

## Main theorems

- `PhysicalCompetitor.continuousOn_physProfile_time` — the free-transport profile is continuous in
  time on the half-open horizon `[0, T)`, at every phase-space point.

## Mathematical role

`Limit.PhysicalCompetitor.hC1` asserts `C¹` regularity on the **half-open** `[0, T)`, exactly as
`cleanLD.tex` does, while `hpde` asserts the equation only on the **open** `(0, T)`. Every
derivative statement in Layer D therefore lives on the open horizon — but `Limit.UnregClassOn`'s
`htime` field asks for coefficient continuity on a closed horizon, and at `t = 0` a derivative is
not available.

What *is* available at `t = 0` is continuity, and that is all the fundamental theorem of calculus
needs there: `LandauDamping.integral_sub_integral_eq_intervalIntegral` is stated with continuity
on the closed interval and the derivative only on its interior. This module supplies the missing
continuity, fibrewise in the phase-space point. It is the fix
`MATH-R10-competitor-htime-endpoints` names, and it is why that entry calls the left endpoint
routine while the right endpoint is not available at all.

## Interval and regime

Every `d`, `K`, `L`, `T`, and every phase-space point. No estimate is spent; only `hC1`.

## Downstream users

`LandauDamping/Physical/ProfileIntegral.lean`.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
