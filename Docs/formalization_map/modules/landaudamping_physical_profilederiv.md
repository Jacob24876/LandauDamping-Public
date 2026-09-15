---
module_path: LandauDamping/Physical/ProfileDeriv.lean
import_path: LandauDamping.Physical.ProfileDeriv
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - uniqueness
  - physical-side
  - free-transport
  - electric-field
  - velocity-moments
---

# The competitor's profile derivative, and what its coefficient family is

## Main theorems

- `dsProfile`, `dsProfile_def` — the time derivative of the competitor's profile, as a function of
  `(z, v)` at a fixed time. Total, like every derivative here: junk off the open horizon.
- `hasDerivAt_physProfile_dsProfile` — on `(0, T)` it is the honest derivative.
- `dsProfile_eq_bracket_add_equilibrium` — the split
  `∂_s g = −∑_j E_j·(𝒟_s g)_j − ∑_j E_j·∂_{v_j}f⁰`, with `E` the competitor's own field rewritten
  as `Limit.physicalField` at the competitor's own family.
- `integrable_physMoment_fieldDot` — each half is jointly integrable against the velocity weight,
  which is what lets `Limit.physCoeff` be separated over the split.
- `physCompetitorFamily_of_fieldDot_split` — the abstract identity, at an arbitrary class member
  `g`, an arbitrary field coefficient `b` and an arbitrary profile `D` satisfying the split
  pointwise.
- `physCompetitorFamily_dsProfile` — **the item** (blueprint items 19.24/19.30, algebraic half):
  `physCompetitorFamily (dsProfile f⁰ F s) α k η
   = −(shearDot s 𝓔(s) (gradVCoeff (analyticMomentFamilyOfSchwartz (velocityDilate f⁰)) α)) k η
     − unregQuad W s (physCompetitorFamily (physProfile f⁰ F s)) α k η`.

## Mathematical role

Three landed identifications and one new chain rule meet here, and nothing else happens:

- `Limit.physFieldOfDensity_competitor` — the competitor's own electric field **is** the
  coefficient machinery's `Limit.physicalField` at its own family;
- `Limit.dtBracket_physProfile` — the velocity gradient of `F` along the characteristic splits as
  `𝒟ₜ` of the profile plus the equilibrium's own gradient;
- `Limit.physCompetitorFamily_fieldDot_dtBracket` — the `𝒟ₜ` half is `Limit.dtMoment` under the
  shear, i.e. `Limit.unregQuad` at the competitor's own field coefficient;
- `Limit.physCompetitorFamily_fieldDot_gradEquilibrium` — the equilibrium half is the background
  `shearDot`, read at `Limit.velocityDilate f⁰` (amendment A10′).

The only bookkeeping is that `Limit.physCoeff` is additive **only** on jointly integrable
profiles, so both halves are exhibited as integrable before they are separated.

The abstract statement `physCompetitorFamily_of_fieldDot_split` takes `g`, `b` and `D` as genuine
variables and the split as a *pointwise* hypothesis. That is not stylistic: proving it at the
competitor's own objects made the elaborator unfold `physProfile`/`physCompetitorFamily` inside
every unification and the declaration did not elaborate within a million heartbeats.

## What this module does *not* do

It says nothing about `s ↦ a s α k η` being differentiable. `Limit.dsProfile` is the derivative of
the **profile**, fibre by fibre in `(z, v)`; transporting that through the two integrals is the
FTC–Fubini step (`MATH-R10-time-derivative-route`), which lives downstream. What is established
here is that *if* the coefficient's derivative is the coefficient of the profile's derivative,
then it is `eq:unreg-profile`'s right-hand side.

## Interval and regime

Every `d`, `K`, `L`, `T`, `s ∈ (0, T)`, `α` with `2 ≤ K`, `|α| ≤ L`, the Cauchy–Schwarz slack
`d < 2(L − |α|)` and `d < 2L`; every `k`, `η`. The field's coefficients are `ℓ¹` in each
component — discharged at the competitor by
`Limit.PhysicalCompetitor.summable_norm_bareFieldCoeff`. No smallness, no Gevrey, no `ε`.

## Downstream users

Blueprint items 19.30 (`heqn`) and 19.32; the FTC–Fubini layer consumes
`hasDerivAt_physProfile_dsProfile` and `physCompetitorFamily_dsProfile` as its two ends.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
- The left-hand side of `eq:unreg-profile` — that `s ↦ physCompetitorFamily (physProfile f⁰ F s) α
  k η` is differentiable with `dsProfile`'s coefficient as its derivative — is
  `MATH-R10-time-derivative-route` and is not established here.
