---
module_path: LandauDamping/Physical/CoeffPositionExact.lean
import_path: LandauDamping.Physical.CoeffPositionExact
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - fourier-multiplier
  - uniqueness
  - physical-side
---

# The iterated position multiplier at exactly the differentiation order

## Main theorems

- `boxCoeff_iterate_coordDerivX_exactOrder` — the box multiplier at order `m` from `C^m`
  regularity, where the landed `Limit.boxCoeff_iterate_coordDerivX` asks for `C^{m+1}`.
- `physCoeff_iteratedPositionDeriv_exactOrder` — the mixed multiplier, likewise from fibrewise
  `C^m`.

## Mathematical role

One order of the landed multiplier's regularity budget is slack, and **the slack is not
affordable**: the Layer C size fields need the multiplier at `m = physClassFloorK d = 5d + 6`,
which is exactly what `Limit.MemPhysHkEll K L` gives at the floor `physClassFloorK d ≤ K`. Asking
for `C^{m+1}` there would force `K ≥ 5d + 7` — a further strengthening of the uniqueness class on
top of the one `MATH-R10-physical-class-order` already records, hence a narrowing of the set of
competitors the public theorem covers.

The counting: one integration by parts at the top needs the inner iterate to be `C¹` —
continuous, everywhere differentiable, and with a continuous coordinate derivative, which is
exactly `Limit.boxCoeff_coordDerivX`'s four hypotheses — and that is `w ∈ C^m`. The landed proof
asks the inner iterate for `C²` instead, which is where the extra order comes from.

Nothing else changes: the proofs are the landed ones with a sharper regularity budget.

## Interval and regime

Every `d`, `j`, `m`, `k`, `ξ`; `w` (resp. every position fibre of `u`) of class `C^m` and
`2π`-periodic, and `u` together with its `m`-th pure position derivative integrable on
`Q_d × ℝ^d`.

## Downstream users

`LandauDamping/Physical/CoeffWeightedL2.lean` and the Layer C size fields.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
