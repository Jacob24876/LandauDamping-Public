---
module_path: LandauDamping/Physical/Profile.lean
import_path: LandauDamping.Physical.Profile
namespace: LandauDamping.Limit
dependency_layer: Transport
status: production
source: cleanld
tags:
  - transport
  - vlasov
  - uniqueness
  - physical-side
  - differentiation
---

# The physical competitor's profile, and its pure time-ODE

## Main definitions

- `physProfile` — the profile `g(t, z, v) = f(t, z + t·v, v) − f⁰(v)`, i.e. the free-transport
  change of variables applied to the competitor's perturbation.
- `velInjL` — the velocity injection `w ↦ (0, 0, w)` as a continuous linear map, the derivative of
  the velocity slice `w ↦ (t, x, w)` through a fixed base point.

## Main theorems

- `physProfile_def` — the defining identity.
- `periodicX2pi_physProfile` — the profile is `2π`-periodic in the profile position variable `z`.
  Stated against the competitor's `hper` field as a bare hypothesis, not against the whole bundle,
  so that it is reusable for any periodic `F`; the free-transport shift commutes with the lattice
  shift, and `f⁰` does not see `x` at all.
- `hasDerivAt_comp_freeTransport` — **the one place the chain rule is spent.** The curve
  `s ↦ (s, z + s·v, v)` is affine in `s` with constant velocity `(1, v, 0)`, so a total-derivative
  witness `Lf` for `F` at the point of the characteristic differentiates
  `s ↦ F s (z + s·v) v` with value `Lf (1, v, 0)` — exactly the source's `(∂_t + v·∇_x) f`.
- `fderiv_velocity_eq_of_hasFDerivAt` — the companion projection along the `v_j` line through `v`:
  the same witness differentiates `r ↦ F t x (v + r·e_j)` at `r = 0` with value `Lf (0, 0, e_j)`,
  which is what names `∂_{v_j} f`.
- `velInjL_apply`, `hasFDerivAt_velocitySlice_of_hasFDerivAt`, `fderiv_velocity_apply_eq_of_hasFDerivAt` — the `fderiv`-spelled form of that projection: the
  velocity slice is differentiable with derivative `Lf ∘L velInjL d`, hence
  `fderiv ℝ (fun w => F t x w) v e_j = Lf (0, 0, e_j)` with no differentiability side condition
  left for the caller.
- `hasDerivAt_physProfile_of_competitor` — **the item.** For a `Limit.PhysicalCompetitor` and
  `t ∈ (0,T)`, the profile satisfies the pure time ODE
  `d/ds [g(s,z,v)]|_{s=t} = −∑_j E_f(t, z+t·v)_j · ∂_{v_j} f(t, z+t·v, v)`, with the derivative
  witness `Lf` produced alongside the conclusion.
- `hasDerivAt_physProfile_of_competitor_fderiv` — the same ODE with the velocity gradient spelled
  as `fderiv ℝ (fun w => F t (z + t·v) w) v e_j`, i.e. the blueprint's own display.

## Mathematical role

This is item 19.24 of `_formalization/r10_physical_uniqueness.blueprint.md`, the first item of its
Layer D. `cleanLD.tex`'s classical solution solves `∂_t f + v·∇_x f + E_f·∇_v f = 0` on
`(0,T) × 𝕋^d × ℝ^d`; the profile change of variables `g(t,z,v) = f(t, z+t·v, v) − f⁰(v)`
transports along the free flow, so the first two terms of the equation collapse into the single
`t`-derivative of `s ↦ g(s,z,v)`. **What is left is a pure time ODE** whose right-hand side is the
field evaluated on the characteristic times the velocity gradient. That is the step that turns the
source's Vlasov equation into something the coefficient machinery can integrate: item 19.25
differentiates the moment coefficients under their two integrals against exactly this right-hand
side.

**Why the derivative witness stays existential.** `Limit.PhysicalCompetitor.hpde` supplies a
witness `Lf` for the total derivative rather than asserting differentiability separately, precisely
so that no differentiability side condition has to be discharged before the equation can be stated.
`hasDerivAt_physProfile_of_competitor` therefore *also* produces that witness: a statement spelled
only with `fderiv` would have to prove differentiability first, and the consumer wants the witness
anyway, to name `∂_{v_j} F`. The `fderiv` spelling is landed too
(`hasDerivAt_physProfile_of_competitor_fderiv`), derived from the witness form, so a caller that
needs only the value is not forced to unpack an existential.

## Interval and regime

`t ∈ Set.Ioo 0 T` — the source's own `(t₁, t₂)` with `t₁ = 0`, `t₂ = T`, the open interval on which
`PhysicalCompetitor.hpde` asserts the equation — and every `z : X d`, every `v ∈ ℝ^d`, every `d`,
every pair of orders `K, L` (no admissibility floor is spent here). `periodicX2pi_physProfile`,
`hasDerivAt_comp_freeTransport`, `fderiv_velocity_eq_of_hasFDerivAt` and the two `velInjL` lemmas
are stated for an arbitrary `F` at an arbitrary time, with no competitor bundle in sight.

## Downstream users

Items 19.25-19.30 of `_formalization/r10_physical_uniqueness.blueprint.md` (the moment-coefficient
ODE, the equilibrium-shear and quadratic splittings, and the `heqn` field of the competitor's
`UnregProfileSolutionOn` instance), and through them the public uniqueness clause.

## Compatibility notes

- The landed free-transport `fderiv` bookkeeping in
  `LandauDamping/Limit/EpsilonLimit/PhysicalPDE/Equation.lean` (`freeTransportMap`,
  `freeTransportFDeriv`, `hasFDerivAt_freeTransportMap`) is **not** reusable here, and this file
  does not import it. That development differentiates the *forward* map `(t,x,v) ↦ (t, x − t·v, v)`
  on the whole `(t,x,v)` space; what this item needs is the derivative of the *inverse*
  characteristic curve `s ↦ (s, z + s·v, v)`, a one-dimensional restriction in the opposite
  direction. The affine bookkeeping is three lines of `HasDerivAt.prodMk`, so rebuilding it is
  cheaper than reconciling the two conventions, and keeps this file's only substantive dependency
  `LandauDamping/Physical/Competitor.lean`.
- `velInjL` is the velocity-slot analogue of `Equation.lean`'s `euclideanToXL`/`velProj`/`posProj`
  continuous linear maps, but is declared here rather than there because it is used only by this
  file's `fderiv` corollaries and that module is not imported.
- `periodicX2pi_physProfile` takes the `hper` predicate rather than a `PhysicalCompetitor`, so it
  applies to the constructed solution as well as to a competitor.

## Deferred tasks

None. The two recorded counts on which this layer is weaker than the source — `hreal` and the
continuous-derivative conjunct of `Limit.MemPhysHkEll` — are `Limit.PhysicalCompetitor`'s and are
recorded on `Docs/formalization_map/modules/landaudamping_physical_competitor.md`'s `alignment:`
row for `thm:MV`; this module adds no divergence of its own, and blueprint item 19.24 carries no
source `label:` (the profile ODE is a consequence of `hpde`, not a separately displayed statement),
so it claims no `alignment:` row here.
