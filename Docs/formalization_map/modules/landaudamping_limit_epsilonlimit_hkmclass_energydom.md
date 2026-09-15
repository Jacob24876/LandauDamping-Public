---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/EnergyDom.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.EnergyDom
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - uniqueness
  - energy
---

# Integrable energy majorant for the unregularized difference

## Main definitions

- `unregEnergyDomFun` — the time-independent profile `2 S B ⟨k,η⟩^{-(2d+3)}`.

## Main theorems

- `abs_energyDeriv_le` — product-envelope bound for the frequency-wise energy derivative.
- `exists_flat_bound_unregDiffRhs` — uniform flat bound for the difference equation's right-hand side from two class memberships.
- `unregEnergyDomFun_nonneg` — nonnegativity at nonnegative envelope constants.
- `integrable_unregEnergyDomFun` — integrability against the product counting/Lebesgue measure.
- `exists_integrable_bound_unreg_energyDeriv` — a single integrable majorant, uniform over the closed horizon and reduced moments.

## Mathematical role

The enlarged class supplies a difference envelope at `2q₀+2d+3`. After the energy weight
spends `2q₀`, a flat bound on the right-hand side leaves the integrable exponent `-(2d+3)`.
Thus the previously predicted weighted mode-sum envelope is unnecessary for this energy product.
The proof is symmetric in the class members and uses no Gevrey estimate.

## Interval and regime

The majorant holds for `t ∈ [0,T]` and `|α|+q ≤ ⌊P.m⌋`, with `d<2q`.
Its constant is outside every time, moment and frequency quantifier.

## Downstream users

`EnergyIdentity.lean` consumes the majorant in dominated differentiation.

## Deferred tasks

The open-horizon uniqueness assembly and construction of the horizon-indexed class at the
epsilon limit remain in `MATH-P15a-uniqueness-assembly` and `MATH-R9-limit-class-membership`.
