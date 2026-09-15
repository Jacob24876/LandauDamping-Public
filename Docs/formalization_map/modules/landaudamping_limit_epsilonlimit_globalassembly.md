---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalAssembly.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalAssembly
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - r10
  - global-horizon
  - carrier
---

# `LandauDamping/Limit/EpsilonLimit/GlobalAssembly.lean`

## Main definitions

- `GlobalEquationFamily` -- a coherent family of finite-horizon epsilon-limit bundles sharing one regularized scale family.
- `GlobalEquationFamily.kernel`, `GlobalEquationFamily.equilibrium`, `GlobalEquationFamily.potentialConst`, `GlobalEquationFamily.classConst` -- the data shared by every horizon, named.
- `GlobalEquationFamily.globalMomentRep` -- the global pointwise velocity-moment representative.
- `GlobalEquationFamily.globalCoeff` -- the global zeroth coefficient field.
- `GlobalEquationFamily.globalMoment` -- the global canonical retained moment family, selected from the `L2` class.

## Main theorems

- `GlobalEquationFamily.lt_horizonCeil`, `GlobalEquationFamily.mem_Icc_horizonCeil`, `GlobalEquationFamily.mem_Ioo_horizonCeil` -- every nonnegative time lies in, and every positive time is interior to, the horizon `ceil t + 1`.
- `GlobalEquationFamily.kernel_eq`, `GlobalEquationFamily.equilibrium_eq`, `GlobalEquationFamily.potentialConst_eq`, `GlobalEquationFamily.classConst_eq` -- the named shared data are each horizon's own.
- `GlobalEquationFamily.limitMomentRep_eq_horizon` -- the limiting pointwise representatives do not depend on the horizon, at every index, time and frequency.
- `GlobalEquationFamily.limitCurve_eq_horizon`, `GlobalEquationFamily.limitMoment_eq_horizon`, `GlobalEquationFamily.limitMomentReal_eq_horizon` -- the carrier curves and the canonical retained moments agree wherever two horizons overlap.
- `GlobalEquationFamily.limitCoeffRep_eq_horizon` -- the canonical continuous zeroth representatives agree on the overlap.
- `GlobalEquationFamily.globalMomentRep_eq_horizon`, `GlobalEquationFamily.globalMomentRep_of_neg`, `GlobalEquationFamily.globalCoeff_eq_globalMomentRep`, `GlobalEquationFamily.globalCoeff_eq_horizon`, `GlobalEquationFamily.globalCoeff_eq_limitCoeffRep`, `GlobalEquationFamily.globalCoeff_of_neg` -- the global pointwise objects are every covering horizon's own, and vanish at negative times.
- `GlobalEquationFamily.globalMoment_eq_horizon`, `GlobalEquationFamily.globalMoment_of_neg`, `GlobalEquationFamily.globalMoment_aestronglyMeasurable`, `GlobalEquationFamily.globalMoment_weightedCoeffSq_ne_top`, `GlobalEquationFamily.globalMoment_zero_ae` -- the same for the `L2`-selected family, with its measurability, finiteness and order-`0` identification.

## Mathematical role

`Limit.GlobalEpsilonLimitSetup` stores cross-horizon compatibility as an *assumption*, and only
in the `L2` carrier -- which gives almost-everywhere and not pointwise agreement of
representatives. That is `MATH-P15E-global-pointwise-representative`.

`GlobalEquationFamily` records instead the one thing the construction supplies and the landed
bundle throws away: every horizon is the `eps -> 0` limit of one and the same regularized scale
family. `Limit.EpsilonLimitSetup.limitMomentRep` is `limUnder` of that net, so two horizons'
representatives are **equal**, with no budget and no horizon hypothesis.

## Compatibility notes

The R10 blueprint's item 4 asked for independently constructed horizons whose overlap is
supplied by `Limit.EpsilonLimitEquationSetup.limitCoeff_eq_on_overlap`. That theorem lives in
`Limit/EpsilonLimit/HkmClass/HorizonOverlap.lean`, which imports the known-broken orphan
`HkmClass/MomentWeakNaming.lean` and is unreachable from `LandauDamping/All.lean`; it is not
available. The route taken here needs no uniqueness theorem, and delivers a strictly stronger
conclusion: equality of the pointwise zeroth representatives *and* of every retained canonical
moment, where the blueprint asked for pointwise equality at order `0` plus almost-everywhere
equality above it.

The two landed helpers `Limit.EpsilonLimitSetup.limitMomentRep_eq_of_same_regFamily` and
`Limit.limitCurve_eq_of_common_regFamily` are reused from the superseded shell; the superseded
*structures* `CommonScaleLimitFamily` and `GlobalEpsilonLimitSetup` are not.

## Deferred tasks

`MATH-P15E-global-pointwise-representative` is answered for this carrier; the landed
`GlobalEpsilonLimitSetup` is untouched and the entry stays open for it.
