---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalFieldDamping.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalFieldDamping
namespace: LandauDamping
dependency_layer: Kinetic
status: production
source: cleanld
alignment:
  - label: thm:MV
    declaration: GlobalEquationFamily.gevreyFieldDamping_global
    status: partial
    divergence: "The field display holds for almost every `t > 0`, where the source states it at
      every `t`; the null set is the union over the integer horizons of the constructed
      solution's Volterra identity."
tags:
  - landau-damping
  - r11
  - epsilon-limit
  - field-damping
  - global-carrier
---

# `LandauDamping/Limit/EpsilonLimit/GlobalFieldDamping.lean`

R11 **Part C**: `thm:MV`'s Landau-damping display for the electric field, at the **global**
coefficient carrier and on all of `(0, infinity)`.

## Main definitions

There are none.

## Main theorems

- `GlobalEquationFamily.gevreyFieldDamping_global` — for almost every `t > 0` and every
  component `j`, `sum_{k != 0} e^{2 lambda_2 <k, tk>^s} ||E-hat(t,k)_j||^2 <= K_F eps0^2` at
  `Limit.bareFieldCoeff W (H.globalCoeff t)`.

## Mathematical role

`Limit.EpsilonLimitSetup.gevreyFieldDamping_bare_of_uniform` lands the display at one horizon's
limiting representative, for almost every `t` in that horizon. The horizon is *inside* the object
— an `Limit.EpsilonLimitSetup` carries its own `T` and its `limitCoeffRep` is only defined there —
so "take `T` large" is not available. A `Limit.GlobalEquationFamily` is the coherent family of all
integer horizons and `Limit.GlobalEquationFamily.globalCoeff` is the single coefficient field that
restricts to each of them
(`Limit.GlobalEquationFamily.globalCoeff_eq_limitCoeffRep`), so the display at every horizon is a
statement about **one** object and the only work is that "almost every `t in (0,n+1]`, for every
`n`" has to become "almost every `t in (0,infinity)`" — a countable union of null sets.

The scale family is an **argument**, not a `Classical.choose` witness: the regularized field bound
is a statement about a family `S`, the display is a statement about the carrier `H`, and they are
the same statement only if `H` is built from that `S`. Supplying both from
`Limit.exists_globalEquationFamily_of_family` is what closes
`MATH-R10-comparator-carrier-gap` for the field clause.

## Interval and regime

Almost every `t > 0`; every component `j`; the source's own radius `lambda_2` and exponent `s`;
the window `(0, eps1]` of regularization scales, approached along `eps1/(n+1)`.

## Downstream users

R11 Part C's four-clause public theorem.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The almost-everywhere qualifier is inherited from the fixed-horizon display and is not
  narrowed further here.
