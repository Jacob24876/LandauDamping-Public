---
module_path: LandauDamping/Limit/EquilibriumBridge/SchwartzGevrey.lean
import_path: LandauDamping.Limit.EquilibriumBridge.SchwartzGevrey
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanLD
---

# `LandauDamping/Limit/EquilibriumBridge/SchwartzGevrey.lean`

## Main theorems

- `exists_lipschitzWith_schwartz` — supplies a global Lipschitz constant for a Schwartz map from its first derivative seminorm.
- `gevBound_zeroMode_of_exp_decay` — converts positive linear exponential decay of a spatial zero mode into a positive-radius Gevrey envelope at any exponent strictly below one.
- `exists_gevBound_analyticMomentFamilyOfSchwartz_one` — packages one analytically weighted retained Schwartz moment into a `P.lam1`, `P.sstar` Gevrey envelope.
- `exists_gevBound_analyticMomentFamilyOfSchwartz` — chooses one common nonnegative envelope constant for every moment in `multiIndexLeDeg d (Nat.floor P.m)`.
- `exists_jointEnvelope_analyticMomentFamilyOfSchwartz` — returns the monotone polynomial envelope and the common retained Gevrey envelope together.
- `exists_momentData_gevData_of_schwartz_equilibrium` — constructs the equilibrium halves of `MomentData` and `GevData`, leaving only the source datum's own fields as inputs.

## Mathematical role

`AnalyticProfileL2 M0 lam0` supplies exponentially weighted square integrability through order
`M0`. Schwartz regularity supplies the qualitative global Lipschitz bound. The localized
weighted-`L²` estimate then yields linear exponential pointwise decay, which absorbs the
sublinear `P.sstar` Gevrey weight. Taking a finite sum of the individual constants makes the
envelope uniform over the retained moment range.

## Interval and regime

The theorem requires `Nat.floor P.m ≤ M0`, `0 < lam0`, and the strict source-exponent condition
`P.sstar < 1`. Only the spatial zero mode is nonzero.

## Deferred tasks

None.
