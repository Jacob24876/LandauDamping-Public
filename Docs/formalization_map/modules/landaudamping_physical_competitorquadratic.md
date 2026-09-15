---
module_path: LandauDamping/Physical/CompetitorQuadratic.lean
import_path: LandauDamping.Physical.CompetitorQuadratic
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - velocity-moments
  - electric-field
  - uniqueness
  - physical-side
  - free-transport
---

# The quadratic term at a competitor — `Limit.unregQuad`, realized

## Main theorems

- `mul_shearDot` — a scalar passes through `Limit.shearDot` into its second argument,
  unconditionally: the lattice sum is a `tsum` in `ℂ` (`tsum_mul_left` needs no summability) and
  the inner sum is finite.
- `physCompetitorFamily_fieldDot_dtBracket` — **the identification** (blueprint item 19.28):
  `physCompetitorFamily (∑_j E_j·(𝒟ₜ g)_j) α = shearDot t (bareFieldCoeff W b t) (dtMoment t
  (physCompetitorFamily g) α)`.
- `physCompetitorFamily_fieldDot_dtBracket_unregQuad` — the same at the competitor's *own* field
  coefficient `b = physCompetitorFamily g 0`, where the right-hand side is
  `Limit.unregQuad W t (physCompetitorFamily g) α` by definition.

## Mathematical role

Two landed statements meet here and nothing else happens:

- `Limit.physCoeff_physicalField_shearDot` turns the free-transport pullback `(z,v) ↦ E(t, z + t·v)`
  of the field into the lattice sum with the character shift `(k − l, η − t·l)` — which *is*
  `Limit.shearTerm`'s spelling — for **any** family of jointly integrable factors;
- `Limit.physCompetitorFamily_dtBracket` says the factor `(𝒟ₜ g)_j`, weighted by `v^α`, has
  `Limit.dtMoment` for its own coefficient.

The only work is bookkeeping: the velocity weight moves inside the finite `j`-sum, and the
competitor convention's scalar `ν_d(−1)^{|α|}` moves through the lattice sum.

## The license that does *not* enter here

`Limit.isVelocityMomentFamily_unregQuad`'s hypothesis `hcomm` (`GATE-E`,
`MATH-P10-shear-momentderiv`) is about passing `∂_η^α` through a lattice sum. **It does not enter
this module.** What is proved here is a term-by-term identity of integrals at a *fixed* `α`, so the
conditionality attached to `unregQuad`'s velocity-moment interpretation does not propagate into it.
The blueprint asks for this to be said out loud, because a reader who knows `unregQuad` from the
regularized side would otherwise assume it does.

## Interval and regime

Every `d`, `K`, `L`, `t`, `α`, `k`, `η` with `2 ≤ K`, `|α| ≤ L` and the Cauchy–Schwarz slack
`d < 2(L − |α|)`; `g` `2π`-periodic in position and in `H^K_L`; the field's coefficients `ℓ¹` in
each component (`Limit.summable_norm_bareFieldCoeff_of_memPhysHkEll`). No smallness, no Gevrey,
no `ε`.

## Downstream users

Blueprint item 19.30 (`heqn`) — this is the nonlinear half of `eq:unreg-profile` at a competitor;
`LandauDamping/Physical/CompetitorBackground.lean` is the other half.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
