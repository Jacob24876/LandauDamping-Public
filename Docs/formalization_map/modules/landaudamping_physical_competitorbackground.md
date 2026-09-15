---
module_path: LandauDamping/Physical/CompetitorBackground.lean
import_path: LandauDamping.Physical.CompetitorBackground
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - velocity-moments
  - electric-field
  - equilibrium
  - uniqueness
  - physical-side
---

# The background term at a competitor — the equilibrium's velocity gradient

## Main theorems

- `physCompetitorFamily_fieldDot_fderiv_velocity` — the field along the free-transport
  characteristic against **one velocity gradient**, at an arbitrary class member:
  `physCompetitorFamily (∑_j E_j·∂_{v_j}g) α = shearDot t (bareFieldCoeff W b t) (gradVCoeff
  (physCompetitorFamily g) α)`.
- `physCompetitorFamily_fieldDot_gradEquilibrium` — **the identification** (blueprint item 19.26):
  the same at the equilibrium `f⁰`, where the right-hand side is
  `gradVCoeff (analyticMomentFamilyOfSchwartz (velocityDilate f⁰)) α`.

## Mathematical role

The profile equation's first term is the field acting on the *equilibrium*'s velocity gradient. Two
observations make it cost almost nothing beyond the general machinery:

- **the equilibrium is a class member.** `Limit.memPhysHkEll_of_schwartz` puts a Schwartz velocity
  profile, constant in position, in every `H^K_L`. So no Schwartz-specific integrability work is
  needed — the general statement at an arbitrary `g` covers it;
- **the velocity half of the bracket is `Limit.gradVCoeff` on its own.**
  `Limit.physCompetitorFamily_fderiv_velocity` (`Physical/CompetitorBracket.lean`) is where the
  sign convention is tested in isolation: the integration by parts produces `i η_j·a_α − α_j·a_{α−e_j}`,
  `gradVCoeff` carries `+α_j`, and the difference is `physCompetitorFamily`'s `(−1)^{|α|}` changing
  sign between `α` and `α − e_j`.

Only the last step is equilibrium-specific, and it is the landed relabelling
`Limit.physCompetitorFamily_schwartz`: the competitor's family of the literal `f⁰` **is**
`Limit.analyticMomentFamilyOfSchwartz (velocityDilate f⁰)`. Since `Limit.velocityDilate` is onto
`𝓢(ℝ^d,ℂ)` (`Limit.velocityDilate_surjective`), that relabels the equilibrium binder rather than
restricting which equilibria are covered.

## Interval and regime

Every `d`, `K`, `L`, `t`, `α`, `k`, `η` with `2 ≤ K`, `|α| ≤ L` and `d < 2(L − |α|)`; the field's
coefficients `ℓ¹` in each component. **No periodicity hypothesis**: this term never differentiates
in position. No smallness, no Gevrey, no `ε`.

## Downstream users

Blueprint item 19.30 (`heqn`) — this is the background half of `eq:unreg-profile` at a competitor;
`LandauDamping/Physical/CompetitorQuadratic.lean` is the nonlinear half.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
