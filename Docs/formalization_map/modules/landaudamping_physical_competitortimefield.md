---
module_path: LandauDamping/Physical/CompetitorTimeField.lean
import_path: LandauDamping.Physical.CompetitorTimeField
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - uniqueness
  - physical-side
---

# The `htime` field: coefficient continuity on a closed horizon

## Main theorems

- `PhysicalCompetitor.continuousOn_physCompetitorFamily_time` — the competitor's coefficient is
  Lipschitz, hence continuous, on every closed horizon `[0, T']` with `T' < T`, **including the
  left endpoint**.

## Mathematical role

`Limit.UnregClassOn.htime` asks for coefficient continuity on the closed horizon, both endpoints.
A physical competitor supplies that on `[0, T']` for every `T' < T`, and not at `T` itself.

- On the interior, the Lipschitz bound is far more than continuity, and it is free — it falls out
  of the integral representation.
- At `t = 0` the bound is now available too, because that representation has been generalized to
  the left endpoint: the FTC–Fubini identity asks for continuity on the closed interval and the
  derivative only on its interior, and `PhysicalCompetitor.continuousOn_physProfile_time` supplies
  the former from `hC1`, which `cleanLD.tex` asserts on the half-open `[0, T)`.
- At `t = T` it is not available and no strengthening of the analysis can make it so: `hC1` stops
  short of `T` and nothing in the bundle connects the competitor at `T` to its values before `T`.
  Concluding on `[0, T']` for every `T' < T` — hence on `[0, T)` — is exactly what the source
  states, so the public uniqueness clause loses nothing.

This is the resolution `MATH-R10-competitor-htime-endpoints` names.

## Interval and regime

Every `d`, `K`, `L`, `α` with `2 ≤ K`, `physClassFloorK d ≤ K`, `physClassFloorL d ≤ L`,
`|α| ≤ L` and `d < 2(L − |α|)`; every `T' < T`; every mode and frequency.

## Downstream users

The Layer E assembly of `_formalization/r10_physical_uniqueness.blueprint.md` (item 19.32).

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
