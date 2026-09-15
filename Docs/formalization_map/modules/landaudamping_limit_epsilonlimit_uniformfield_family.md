---
module_path: LandauDamping/Limit/EpsilonLimit/UniformField/Family.lean
import_path: LandauDamping.Limit.EpsilonLimit.UniformField.Family
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: partial
tags:
  - epsilon-limit
  - global-data
  - scale-family
  - landau-damping
  - r10
---

# One scale family carrying both the eps-limit clauses and P14's bundle

## Main theorems

- `exists_regProfileFamily_globalData_of_classes` — a family `S : forall eps, RegProfileSolution
  P eps W` satisfying the five clauses `Limit.epsilonLimitSetupOf` consumes AND carrying, at every
  `eps` in `(0,1]` below `Density.eps1`, a `LandauDamping.GlobalData` pinned to that family's own
  member.

## Mathematical role

`Limit.exists_regProfileFamily_of_classes` builds the scale family the `eps -> 0` layer consumes;
`Limit.exists_globalData_of_classes` builds the bundle P14's estimates consume. Both are built from
`Limit.exists_regProfileSolution_globalData13_unconditional`, and neither knows about the other:
the family constructor keeps five of that theorem's twelve clauses and DISCARDS the seven the
bundle assembly needs. So the two objects were, formally, unrelated — and that was the whole of
what `_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap` carrier (b) still had open
after the eps-uniform constants were produced in `Limit/GlobalData/PtwiseUniform.lean`. Not an
estimate, not a convergence: the fact that the eps-uniform field bound and
`Limit.EpsilonLimitSetup.limitFieldCoeff` were statements about two different families.

This module removes that, using the supplied-solution form
`Limit.globalData_of_solution_of_classes` (`Limit/GlobalData/Assembly.lean`). One `choose` over the
twelve-clause existence theorem yields a family that is simultaneously admissible as the `S` field
of a `Limit.EpsilonLimitSetup` and, at every window scale, the carrier of a bundle with

    G.data13.A = (S eps).a ,   G.data13.rho t k = densityTrace eps ((S eps).a t 0) t k ,
    G.data13.W = W ,           G.data13.G0 = EC.G0 ,   G.data13.fin = f_in .

Those pinnings are not decoration: without `G.data13.A = (S eps).a` the bundle could be any bundle
at all and the two halves would again be unrelated (`run_acceleration.md` section 7 records that
failure mode twice, and `Limit.scatteringData_zero` is the live precedent).

## What is carried

Everything `Limit.exists_globalData_of_classes` is conditional on, unchanged. The two
scale-dependent licences of `DEC-P23-headline-licences` are asked INSIDE the window implication, at
this family's own member — never at an arbitrary pinned solution. Outside the window, and at
nonpositive scales, the family is whatever
`Limit.exists_regProfileSolution_globalData13_unconditional` and
`Limit.exists_regProfileSolution_f0` give; no field of `Limit.EpsilonLimitSetup` and no clause here
constrains it there.

## Downstream users

`Limit.exists_uniform_fieldCoeff_bound_of_classes` (`UniformField/Bound.lean`).

## Deferred tasks

None opened here.
