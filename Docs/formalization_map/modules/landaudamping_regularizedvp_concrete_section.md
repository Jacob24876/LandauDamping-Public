---
module_path: LandauDamping/RegularizedVP/Concrete/Section.lean
import_path: LandauDamping.RegularizedVP.Concrete.Section
namespace: RegularizedVP
dependency_layer: Measure
status: production
tags:
  - regularized-vp
  - measurable-section
  - torus-cover
  - periodicity
  - fundamental-domain
  - landau-damping
---

# A measurable section of the `2π`-cover, and periodic descent along it

Layer D of `P16a`, first half (blueprint items 14–18), and the resolution of gate **G4** in
branch **(b)**.

## Main definitions

- `circleRep` — the `[0,2π)` representative of a point of `UnitAddCircle`, i.e. Mathlib's
  `AddCircle.equivIco (1:ℝ) 0` scaled to the period this development uses (`D4`).
- `boxSection` — **the measurable section** `Cylinder d d → X d × X d`: position to its
  coordinatewise `[0,2π)` representative, velocity unchanged.

## Main theorems

- `circleRep_def`, `equivIco_mem_Ico`, `circleRep_nonneg`, `circleRep_lt` — the representative
  lies in `[0,2π)`.
- `boxToTorus_circleRep` — the representative represents: dividing by `2π` and quotienting
  returns the point it came from.
- `boxSection_fst`, `boxSection_snd` — the two components (`simp`).
- `measurable_circleRep`, `measurable_boxSection` — **item 15**, the only regularity an `Lp`
  class needs. Routed through `AddCircle.measurableEquivIco`, since Mathlib has no bare
  `measurable_toIcoMod`.
- `boxSection_mem_fundamentalDomain` — **item 16**: the range is exactly the `2π` cell
  `fundamentalDomain d (2π)`. **Requires `0 < d`.**
- `boxToTorus_boxSection` — **item 17**: `boxToTorus ∘ (boxSection ·).1 = id`, i.e. the section
  is a genuine right inverse of the covering map.
- `zPeriodicLift_nat`, `zPeriodicLift_int` — `ZPeriodicLift`'s single `+P` shift extended to
  natural and then integer multiples, one coordinate at a time.
- `zPeriodicLift_finsetSum` — and to a simultaneous integer shift in every coordinate.
- `exists_intShift_of_boxToTorus_eq` — two lifts of the same torus point differ by an integer
  multiple of `2π` in each coordinate. `AddCircle.coe_eq_zero_iff` on the difference, plus
  `Finset.univ_sum_single`.
- `apply_boxSection_eq_of_zPeriodicLift` — **item 18**: for a `2π`-periodic lift, the value along
  the section equals the value at **any** other lift of the same torus point. This is what makes
  `a ∘ boxSection` *the* descent rather than one representative of it, and the only place in
  Layer D where periodicity is used.

## Mathematical role

The regularized field lives on the `2π`-cover `X d × X d`, because that is where
`fourierMode k x = (2π)^{-d/2}e^{ik·x}` and the characteristic shift `z + tv` live; the carrier
lives on `ZV d`, whose position factor is the quotient. The tame product of
`eq:P00-product` multiplies one by the other, so one of them has to move. This module moves the
field, by evaluation along a section.

## Why a section and not a quotient descent (gate G4)

Branch (a) was to build the torus-side field from `2π`-periodicity by `Function.Periodic.lift`,
`d`-fold. Faithful, but Mathlib's `Periodic.lift` is one-dimensional (`Periodic.lift` +
`Periodic.lift_coe` are its entire API — no continuity, no measurability) and the `d`-fold lift
over a `Pi` type is fiddly.

Branch (b), taken: an `Lp` class needs only **measurability** of the section, never continuity —
and continuity is not available, since a continuous global section of a nontrivial cover does not
exist. `apply_boxSection_eq_of_zPeriodicLift` recovers the faithfulness that branch (a) would
have had by construction.

## The period is `2π`, not `1`

Decision `D4`. The character normalization is pinned by P00A
(`PeriodicSynthesis.fourierMode` carries `(2π)^{-d/2}`), so every lift here is `2π`-periodic and
`fundamentalDomain d (2 * Real.pi)` is the cell. `SkewCancellation`'s layer is already
`P`-parameterized, so nothing there changes; what is still hardwired at `P = 1` is
`L2SkewBridgeData`, which is `P16b` item 34.

## Downstream users

`LandauDamping/RegularizedVP/Concrete/Product.lean` — `boxSection` and
`measurable_boxSection` are what make `fieldAlongSection` an `Lp`-admissible integrand.
`apply_boxSection_eq_of_zPeriodicLift` is for `P16b` item 33, which needs the descent to be
honest rather than a.e.

## Compatibility notes

- **The blueprint's item 17 was ill-typed and is corrected here.** It asked for
  `fun j => Internal.TorusBox.boxToTorus ((boxSection d p).1 j) = p.1`, but `boxToTorus` consumes
  a whole vector `X d`, not a coordinate. The statement applies it once, to the whole position
  vector.
- **`0 < d` from item 16 onward.** `fundamentalDomain d P` is `Set.Ico (0 : X d) (fun _ => P) ×ˢ
  univ`, and in the `Pi` order `x < y` unfolds to `x ≤ y ∧ ¬ y ≤ x`; at `d = 0` the type `X 0`
  is a singleton, so `Set.Ico` is **empty** and item 16 is false rather than vacuous. This is the
  `d = 0` hazard `run_acceleration.md` §3.8 records.
- The velocity factor of `Cylinder d d` is `EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)`, so
  its coordinate map factors through `WithLp.ofLp`; `measurable_boxSection` goes through
  `WithLp.measurable_ofLp` rather than `measurable_pi_apply` directly.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- No source label is claimed: every declaration here is cover/measure bookkeeping introduced by
  the `g`-parametrization, and the source works on the cover throughout and never forms a
  section. The decision it implements (`G4`, `D4`) is recorded in the blueprint.
