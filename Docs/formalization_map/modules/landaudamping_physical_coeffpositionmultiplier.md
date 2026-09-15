---
module_path: LandauDamping/Physical/CoeffPositionMultiplier.lean
import_path: LandauDamping.Physical.CoeffPositionMultiplier
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - fourier-analysis
  - multiplier
  - uniqueness
  - physical-side
---

# The position multiplier on `physCoeff`, with fibrewise hypotheses

## Main theorems

- `velocityAnalysis_const_mul` — a scalar factors out of the velocity transform, unconditionally.
- `physCoeff_iteratedPositionDeriv_of_fibre` — **the multiplier**:
  `physCoeff (∂_{x_j}^m u) k ξ = (i k_j)^m·physCoeff u k ξ`, under fibrewise smoothness and
  periodicity in position plus joint integrability of `u` and of the derivative.
- `physMomentCoeff_coordDerivX_of_memPhysHkEll` — the same at a velocity moment, for a member of
  the physical class, with every hypothesis discharged.

## Mathematical role

`Limit.physCoeff_iteratedPositionDeriv` proves the same identity but goes through
`Limit.physCoeff_coordDerivX`, whose `Limit.PositionMultiplierHyp` package asks for a dominating
function **uniform in the position variable** — which a physical competitor does not supply
fibrewise, and which is why blueprint amendment A5 weakened item 19.12 in the first place.

The route here avoids it entirely. `Limit.physCoeff_eq_velocityAnalysis_boxCoeff` turns `physCoeff`
into a single velocity transform of `v ↦ boxCoeff (u(·,v)) k`; the position multiplier then applies
**fibrewise in the velocity**, where it is `Limit.boxCoeff_iterate_coordDerivX` and needs only
continuity, periodicity and differentiability. Pulling the resulting constant back out of the
velocity transform is unconditional. This is the same manoeuvre that gives the lattice envelope its
cheap hypotheses.

**Why it matters for the equation.** With this and the velocity multiplier
(`Limit.physMomentCoeff_fderiv_velocity`), the bracket `𝒟ₜ = ∂_v − t∂_z` that `Limit.dtMoment` names
can be read off the profile directly — both of its halves are now available at a competitor.

## Interval and regime

Every `d`, `j`, `m`, `k`, `ξ`; `u` fibrewise `C^{m+1}` and `2π`-periodic in position, with `u` and
its `m`-fold pure position derivative jointly integrable on `Q_d × ℝ^d`. The moment form asks
`2 ≤ K`, `|α| ≤ L` and `d < 2(L − |α|)`, and takes its integrability from
`LandauDamping/Physical/ClassPositionDeriv.lean`.

## Downstream users

Layer D's `Limit.dtMoment` identification (blueprint item 19.27).

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
