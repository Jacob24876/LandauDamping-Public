---
module_path: LandauDamping/Physical/ClassVelocityBounds.lean
import_path: LandauDamping.Physical.ClassVelocityBounds
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - velocity-moments
  - uniqueness
  - physical-side
---

# The `L¹` bound on every derivative of a moment

## Main theorems

- `velocityBracket_pow_le_one_add_coordPow` — the velocity weight dominated by the `d + 1` pure
  coordinate powers; `Limit.velocityBracket_pow_mul_norm_le` read at the constant function `1`.
- `exists_bound_eLpNorm_velocityBracket_pow_mul_norm_iteratedFDeriv` — the weighted `L²` bound
  against `physHkEllNorm K L u`, constant **before** `u`.
- `integrable_of_memLp_velocityBracket_pow_mul` — the `Integrable` half of
  `Limit.integral_le_velWeightNorm_mul`, which that lemma establishes internally and does not
  return.
- `exists_bound_integral_norm_iteratedFDeriv_physMoment` — **the deliverable**: the `L¹` bound on
  a derivative of a moment at every order, constant before `u`.
- `integrable_norm_iteratedFDeriv_physMoment` — the bare integrability the multipliers consume.

## Mathematical role

`Physical/ClassL1Bounds.lean` covers one velocity derivative (through the one-derivative
commutator) and any number of position derivatives (where the weight commutes on the nose).
Neither covers what an *iterated velocity* Fourier multiplier needs: the joint `L¹` norm of a
derivative of a moment at arbitrary order and in arbitrary, possibly mixed, directions.

The statement is made at `iteratedFDeriv` deliberately: every composition of `m` directional
derivatives is pointwise dominated by the `m`-th Fréchet derivative of the moment
(`Physical/PureDeriv.lean`), so one statement discharges the whole family of integrability side
conditions and no shape bookkeeping propagates downstream.

## Interval and regime

Every `d`, `K`, `L`; every `m ≤ K` and `β` with `|β| ≤ L` and the slack `d < 2(L − |β|)` — the
slack `Physical/MomentIntegrability.lean` already prices and the `L`-floor
`Limit.physClassFloorL` buys.

## Downstream users

The Layer C size fields of `_formalization/r10_physical_uniqueness.blueprint.md`
(items 19.21–19.23).

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
