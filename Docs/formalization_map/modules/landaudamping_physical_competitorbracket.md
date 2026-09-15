---
module_path: LandauDamping/Physical/CompetitorBracket.lean
import_path: LandauDamping.Physical.CompetitorBracket
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - velocity-moments
  - free-transport
  - uniqueness
  - physical-side
---

# The `𝒟ₜ` bracket at the competitor's coefficients

## Main definitions

- `dtBracket`, `dtBracket_apply` — the bracket `𝒟ₜ = ∂_v − t∂_z` of a profile, as a function of
  `(z, v)`. It is what the profile equation carries and what `Limit.dtMoment` names on the
  coefficient side.

## Main theorems

- `physCompetitorFamily_dtBracket` — **the identity itself** (blueprint item 19.27):
  `physCompetitorFamily (𝒟ₜ g)_j α k η = dtMoment t (physCompetitorFamily g) α j k η`, for `g` in
  `H^K_L` and `2π`-periodic in position, with `2 ≤ K`, `|α| ≤ L` and `d < 2(L − |α|)`.
- `physCompetitorFamily_fderiv_velocity` — **the velocity half on its own**, which is where the
  sign convention is tested in isolation: `physCompetitorFamily (∂_{v_j} g) α = gradVCoeff
  (physCompetitorFamily g) α j`. No periodicity is needed — this half never touches position.
- `physCoeff_const_mul` — a scalar factors out of the analysis map, unconditionally (both legs are
  linear, and at a non-integrable integrand both sides are the junk value).
- `differentiable_velocityFibre` — each velocity fibre of a class member is differentiable; `2 ≤ K`
  spent at its cheapest.
- `integrable_physMoment_positionDeriv` — the moment of one **position** derivative is jointly
  integrable. Unlike the velocity direction this is not a commutator at all: a position derivative
  passes through the velocity weight untouched.
- `integrable_physMoment_dtBracket` — the moment of the **whole bracket**, assembled once from its
  two directions; this is the hypothesis every shear-product statement about `𝒟ₜ` needs.
- `integrable_physMoment_velocityDeriv` — the velocity moment of **one velocity derivative** is
  jointly integrable. The Leibniz rule writes `v^α ∂_{v_j} g` as `∂_{v_j}(v^α g)` minus the lower
  moment `α_j v^{α−e_j} g`, and the class controls both: the first through
  `Limit.integrable_norm_fderiv_physMoment` (which is where the `m = 1` velocity commutator is
  spent) and the second through `Limit.integrable_physMoment_of_memPhysHkEll`.

## Mathematical role

`Limit.dtMoment t c α j` is the coefficient-space name of the `α`-th velocity moment of
`(𝒟ₜ c₀)_j`. Realizing it at the competitor's own family needs three things, of which two are
landed elsewhere and the third is this module's integrability statement:

- `Limit.physMomentCoeff_fderiv_velocity` turns `∂_v` into `i η_j` with the Leibniz remainder
  `−α_j` at the neighbouring moment (`Physical/MomentDeriv.lean`, with its fibrewise side
  conditions from `Physical/ClassVelocityStep.lean`);
- `Limit.physMomentCoeff_coordDerivX_of_memPhysHkEll` turns `∂_z` into `i k_j` at fibrewise cost
  (`Physical/CoeffPositionMultiplier.lean`);
- together they give `i(η − t·k)_j`, which is `Nonlinear.dtSymbol t k η j` on the nose.

**The remainder's sign flips**, and that is not an accident to be patched: the integration by parts
produces `−α_j`, `Limit.dtMoment` carries `+α_j`, and the difference is
`Limit.physCompetitorFamily`'s own `(−1)^{|α|}`, which changes sign between `α` and `α − e_j`. That
is the convention factor `MATH-R10-competitor-coefficient-convention` pinned, reappearing as an
arithmetic identity rather than as a choice. At `α_j = 0` both sides' remainder dies by its own
coefficient, so the truncated `ℕ` subtraction is never inspected.

## Interval and regime

Every `d`, `K`, `L`, `t`, `α`, `j` with `2 ≤ K`, `|α| ≤ L` and the Cauchy–Schwarz slack
`d < 2(L − |α|)`; `g` in `H^K_L`. No smallness, no Gevrey, no `ε`.

## Downstream users

Blueprint item 19.27 of `_formalization/r10_physical_uniqueness.blueprint.md` is this module's
headline; Layer D's equation (item 19.30) reads it at the competitor's own profile.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
- Nothing. The bracket identity and the integrability its two multipliers need both live here.
