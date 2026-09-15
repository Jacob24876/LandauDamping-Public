---
module_path: LandauDamping/Physical/ProfileBracket.lean
import_path: LandauDamping.Physical.ProfileBracket
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - free-transport
  - uniqueness
  - physical-side
  - velocity-moments
---

# The profile's `𝒟ₜ` bracket **is** the competitor's velocity gradient

## Main theorems

- `velShearInjL`, `velShearInjL_apply` — the sheared velocity injection `w ↦ (0, t·w, w)` as a
  continuous linear map: the derivative of the velocity slice of the free-transport
  characteristic.
- `posInjL`, `posInjL_apply` — the position injection `y ↦ (0, y, 0)`.
- `hasFDerivAt_velocityShear_of_hasFDerivAt` — the velocity slice
  `w ↦ F t (z + t·w) w` is differentiable, with derivative `Lf ∘ velShearInjL`.
- `hasFDerivAt_positionShear_of_hasFDerivAt` — the position slice `y ↦ F t (y + t·v) v` is
  differentiable, with derivative `Lf ∘ posInjL`.
- `euclideanToX_single` — a Euclidean coordinate vector maps to `Pi.single j 1`, the direction
  `CoordSobolev.coordDerivX` differentiates along.
- `dtBracket_physProfile` — **the item** (blueprint item 19.24's bracket half):
  `dtBracket t j (physProfile f⁰ F t) z v = Lf (0, 0, e_j) − ∂_{v_j}f⁰(v)`, i.e.
  `∂_{v_j}F(t, z + t·v, v) − ∂_{v_j}f⁰(v)`.

## Mathematical role

`Limit.CompetitorBracket` proves that the competitor's moment family realizes `Limit.dtMoment` at
an *arbitrary* class member `g`. This module is the one link that turns that into a statement
about the competitor's own profile.

`physProfile f⁰ F t z w = F t (z + t·w) w − f⁰(w)` carries the free-transport shift **inside** the
velocity slot, so differentiating in `v_j` picks up the position derivative as well: the velocity
slice differentiates along `(0, t·e_j, e_j)` and the position slice along `(0, e_j, 0)`.
Subtracting `t` times the second from the first cancels the `t·e_j` position component by
linearity of the total derivative, and what survives is the pure velocity direction `(0, 0, e_j)`
— which `Limit.PhysicalCompetitor.hpde` already names as `∂_{v_j}f`.

That cancellation is the analytic content of the profile change of variables in the *velocity*
direction, the companion of the `∂_t + v·∇_x` cancellation
`Limit.hasDerivAt_comp_freeTransport` performs in the time direction. The equilibrium contributes
`−∂_{v_j}f⁰(v)`: it does not see the position variable, so the position slice never sees it and it
survives the subtraction untouched.

## Interval and regime

Every `d`, `t`, `j`, `z`, `v`, every `F` totally differentiable at the point `(t, z + t·v, v)` of
the characteristic — which is what `hpde`'s witness supplies at every `t ∈ (0, T)` — and every
Schwartz `f⁰`. No class membership, no periodicity, no integrability: this is pointwise
differential calculus.

## Downstream users

`LandauDamping/Physical/ProfileDeriv.lean` (the split of the profile's time derivative into its
two physical halves), and through it blueprint items 19.24/19.30.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
