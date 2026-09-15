---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalScatReg.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalScatReg
namespace: LandauDamping
dependency_layer: Kinetic
status: production
source: p15-epsilon-limit-scattering
tags:
  - landau-damping
  - r11
  - epsilon-limit
  - scattering
  - global-carrier
---

# `LandauDamping/Limit/EpsilonLimit/GlobalScatReg.lean`

R11 **Part B**: `Limit.ScatteringData`'s two pointwise regularity fields at the scattering
carrier.

## Main definitions

There are none.

## Main theorems

The names below are declared in the `Limit.GlobalEquationFamily` namespace.

- `contDiff_globalMomentRep` — finite differentiability of a global pointwise moment fibre, at the budget `|beta| + n + q <= floor m`.
- `velAll_scatCoeff` — the bundle's `hvelAll`.
- `s3RegX_scatCoeff` — the bundle's `hreg`.

## Mathematical role

`hvelAll` and `hreg` are the two fields that are *pointwise* **and** asked at a nonzero base
multi-index, so they are the two that force the retained pointwise range.

`Limit.GlobalEquationFamily.globalMomentNaming` costs `|alpha| + |beta| + 1 + q` moments and
`Limit.EpsilonLimitSetup.contDiff_limitMomentRep` costs `|alpha| + n + q`, so asking
`FieldTrace.S3RegX mrange` at **every** `|alpha| <= mrange` costs `2*mrange + 2 + q`: the base
index and the differentiation index each spend the full range. That is why the retained pointwise
range of a `Limit.ScatteringData` at an `eps`-limit carrier is small, and in particular why it is
**not** the scattering cutoff `N_scat = m - 1`, which is an `L^2` index.
`Limit.pointwise_scattering_budget_impossible` records the same arithmetic on the other side.

`Limit.s3RegX_of_gevreyDecay` is applied at the **shifted** family `beta |-> a_{alpha+beta}`; its
three inputs -- the naming identity on the shifted range, finite differentiability of the
`alpha`-th fibre, and the joint Gevrey decay of every shifted moment -- are all landed at the
global carrier once the budget is met. The weight is read at order `0`, where it is identically
`1`, which turns the weighted conclusion into the bare fibre `hreg` asks for.

## Interval and regime

`t >= 0`; `|alpha| <= mrange`; `d < 2q` and `2*mrange + 2 + q <= floor m`.

## Downstream users

`Limit/EpsilonLimit/GlobalScatBundle.lean`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
