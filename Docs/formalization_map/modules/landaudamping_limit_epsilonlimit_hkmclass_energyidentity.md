---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/EnergyIdentity.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.EnergyIdentity
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - uniqueness
  - energy
---

# Energy identity from two finite-order class memberships

## Main theorems

- `unregDiffRhs_meas_fin` — product-measure measurability and finite weighted square of the three-term difference right-hand side.
- `unreg_energy_hasDerivAt_of_classes` — the energy identity on `(0,T)` at the reduced moment range, from two class memberships and a common equilibrium.

## Mathematical role

The class-derived licenses supply the pointwise difference equation and the right-hand side's
weighted integrability. `EnergyDom.lean` supplies a single integrable majorant on the horizon.
Applying `sq_sobolevNormQ_hasDerivAt` on a ball contained in `(0,T)` proves the identity.
Neither a pair license nor an energy majorant remains a hypothesis of the final theorem.

## Compatibility notes

This is an unlabelled intermediate step in the proof of the P15a uniqueness theorem, not a new
proof of its final conclusion. It is symmetric and finite-order; no Gevrey estimate is used.
The final theorem requires a common equilibrium explicitly, which the pointwise difference
equation needs. It applies to nonstationary class members as well as stationary ones.

## Interval and regime

`t ∈ (0,T)`, `|α| ≤ n`, `n+q ≤ ⌊P.m⌋`, `d<2q`, and `d/2<n`.
The carrier is the existing global `UnregProfileSolution`.

## Deferred tasks

`MATH-P15a-uniqueness-assembly` retains the endpoint-compatible Gronwall assembly;
the existing consumer asks for two-sided derivatives on `[0,T]`.
`MATH-R9-limit-class-membership` retains the horizon-indexed carrier/class construction and
the combined moment-budget issue. This theorem alone does not close R9 at the epsilon limit.
