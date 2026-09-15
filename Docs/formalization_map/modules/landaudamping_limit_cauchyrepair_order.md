---
module_path: LandauDamping/Limit/CauchyRepair/Order.lean
import_path: LandauDamping.Limit.CauchyRepair.Order
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15a-cauchy-repair
tags:
  - landau-damping
  - p15a
  - sobolev
  - monotonicity
---

# `LandauDamping/Limit/CauchyRepair/Order.lean`

One Sobolev order dominates a lower one. `thm:P15a-uniqueness`' class `U` asks for **one** order of
Sobolev regularity above `q_0` (`xlowNorm P (q_0+1) <= M`), and the assembly then needs facts at
both orders: the streaming bracket `D_t` spends the extra order
(`Limit.sobolevNormQ_dtMoment_le`), while every product estimate and every Cauchy-Schwarz runs at
`q_0`. So the class must not carry its size and finiteness data twice — the order-`q_0` half has to
be *derived*.

## Main definitions

*(none — this file declares only theorems)*

## Main theorems

- `weightedCoeffSq_sobolevWeight_mono` — the weighted coefficient square is monotone in the Sobolev
  order, with **no sign condition on either order**: `1 <= <k,eta>` is what makes the exponent
  comparison work (`CylinderFourier.mixedBracket_rpow_le_rpow`), not positivity of the exponents,
  and `CylinderFourier.weightedCoeffSq_mono_weight` transports it to the functional.
- `weightedCoeffSq_ne_top_of_exponent_le` — finiteness descends to a lower order.
- `sobolevNormQ_mono_exponent` — the Sobolev norm is monotone in the order, given finiteness at the
  higher order. `hfin` sits on the dominating side and is genuinely needed: without it the
  right-hand side would read its junk value `0` while the left-hand side is positive.
- `xlowNorm_mono_exponent` — the same for `X_low`, with finiteness required only on the
  multi-indices the sum ranges over.

## Mathematical role

This is what makes "one order of Sobolev regularity above `q_0`" a *single* hypothesis of
`Limit.UnregClass` rather than two, and it is why that class has `hfin`/`hbound` only at `q_0 + 1`.
`UnregClass.hfin0`, `UnregClass.hbound0`, `UnregClass.hf0fin0` and `UnregClass.hf0bound0`
(`CauchyRepair/UniqData.lean`) are the four one-line consequences.

## Downstream users

`CauchyRepair/UniqData.lean` (the four order-`q_0` projections of the class, and the two
data-factor sums, where `sobolevNormQ q_0 (c beta) <= M` is obtained from the class's order-`q_0+1`
bound), and through it `CauchyRepair/Uniqueness.lean`.

## Compatibility notes

- **No `t`, no field, no profile**: every statement is about `weightedCoeffSq`, `sobolevWeight`,
  `sobolevNormQ` and `xlowNorm`, valid for every `d`, every pair of real orders `q <= q'` and every
  coefficient field.
- The real-valued statements carry finiteness on the **dominating** side, which is the convention
  every comparison in `Limit/Classes.lean` uses and for the same reason (`sobolevNormQ` is a
  `toReal`).

## Deferred tasks

- `PROM-P15a-shear`: the first three statements mention no Landau-damping object at all — only
  `CylinderFourier.weightedCoeffSq`, `sobolevWeight` and this repo's `sobolevNormQ` — and belong
  with the `Cylinder/Weighted/` layer in `AnalysisBase` (the first one especially, being pure
  `weightedCoeffSq_mono_weight`). `xlowNorm_mono_exponent` mentions `LDParameters` and stays here.
  Not promoted in this packet.
