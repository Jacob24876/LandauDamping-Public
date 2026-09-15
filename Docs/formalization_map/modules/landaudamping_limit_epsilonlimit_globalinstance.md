---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalInstance.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalInstance
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - r10
  - global-horizon
  - inhabitation
---

# `LandauDamping/Limit/EpsilonLimit/GlobalInstance.lean`

## Main theorems

- `exists_globalEquationFamily_of_classes` -- a `Limit.GlobalEquationFamily` from the admissible classes on the epsilon-uniform route, with every constant bound before the horizon index.
- `exists_globalEquationFamily_of_residual` -- the same carrier on the residual route, with the class residual as an antecedent inside the existential and **no** `Limit.InitialClass`.
- `exists_globalEquationFamily_of_family` -- the same carrier built from a GIVEN scale family `S` rather than from a `Classical.choose` witness, returning the load-bearing conjunct `((H.horizon n).S eps).a t alpha = (S eps).a t alpha`. This is what makes `thm:MV`'s four clauses clauses about **one** solution instead of four statements about four chosen witnesses (`MATH-R10-comparator-carrier-gap`); it pairs with `Limit.exists_epsilonLimitEquationSetup_of_family`, which carries P14's bundle at the same family.

## Mathematical role

Reads `Limit.exists_localScaleEpsilonLimitSetup_of_classes` at the integer horizons `T = n + 1`
and pads each to the landed bundle. The coherence field `hS` holds because the horizons differ
in nothing but their horizon field. The `n`-th horizon reaches time `n + 1`, so every
nonnegative time is *interior* to some horizon.

## Downstream users

`Limit/EpsilonLimit/GlobalSolution.lean`; `Book/PublicAssembly/Global.lean` consumes the
*residual* constructor, because it must not grow the headline's hypothesis list.

## Compatibility notes

The two constructors trade the same thing in opposite directions. The uniform route discharges
the analytic class outright but asks `Limit.InitialClass` at the datum (via
`Limit.exists_globalData_of_classes`); the residual route asks no datum class but leaves the
class residual as an antecedent at the returned family. Both quantify the horizon *inside* the
scale family, which is what makes the horizon family coherent.

## Deferred tasks

Inherits the disclosed antecedents of `Limit.exists_regClassFamily_uniform_of_classes`.
