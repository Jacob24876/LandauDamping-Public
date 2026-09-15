---
module_path: LandauDamping/Gevrey/Nonlinear/Witness/Descent.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness.Descent
namespace: LandauDamping.Nonlinear.Witness
dependency_layer: Kinetic
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - nonvacuity
  - measure-theory
  - change-of-variables
  - inner-product
  - periodicity
---

# P08 Stage C slice S9 -- the descent from the `2 pi` cover to the cylinder

`Nonlinear.MainData` states its two transport gates (`htransport`, `htransportI`) and its naming
equations `hBw`, `hLBw` through an abstract **descent map**
`descendToHphys : (X d -> X d -> C) -> CylinderL2 d d`, taking a function on the `2 pi` cover to a
class in the ambient Hilbert space. Nothing in either repository ever *constructed* such a map:
every occurrence of `descendToHphys`, `descend`, `physRep` or `SepsPhys` in the tree is a
hypothesis or a structure field. This module builds one and discharges
`RegularizedVP.LiftL2Transport` at it.

**No `alignment:` rows.** No labelled statement is formalized here; every blueprint item of this
slice carries `faithfulness: helper`. The labels the layer serves (`thm:P08-main`,
`prop:P08-decomp`) keep their rows on `Main/Data.lean`'s and `Main/Terms.lean`'s pages.

## Main definitions

- `IsBoxLift` -- being a pullback along the `2 pi` cover of a representative of an `L2` class.
- `descendScalar` -- the forced normalization scalar `(2 pi)^{d/2}`.
- `boxClass` -- the unique class a function is a box lift of, or `0`.
- `descend` -- **the first constructed descent map in either repository**.
- `boxProdMeasure` -- the cover's reference measure, one period box times all of velocity space.
- `toEuclidEquiv`, `coverEquiv` -- the velocity change of norm as a measurable equivalence, alone and on the product.

## Main theorems

- `IsBoxLift.unique` -- a function determines the class it is a box lift of.
- `descendScalar_pos`, `descendScalar_sq` -- positivity, and that the scalar squares to the box volume `(2 pi)^d`.
- `boxClass_eq`, `boxClass_eq_zero`, `descend_eq`, `descend_zero` -- the descent's defining equations.
- `isBoxLift_zero`, `IsBoxLift.const_mul` -- the class of box lifts is closed under scaling.
- `descend_const_mul` -- **`MainData`'s `hdescendI`**: the descent is homogeneous, at every complex scalar and not only at `i`.
- `ico_zero_eq_pi_Icc_diff` -- the `Pi`-order interval `[0,c)` is the closed box minus its top corner.
- `volume_singleton_of_pos`, `volume_pi_Icc`, `volume_sourceBox` -- the three private measure computations V49 rests on: a point is null once `0 < d`, and the closed and half-open boxes have the same volume.
- `ico_ae_eq_sourceBox`, `fundamentalDomain_ae_eq` -- **V49**: the fundamental domain is a.e. the source box times velocity space.
- `measurePreserving_toEuclid`, `measurePreserving_toEuclidEquiv`, `integral_comp_toEuclid`, `measurePreserving_coverEquiv` -- the velocity change of norm is volume preserving.
- `integral_fundamentalDomain_eq_boxProd` -- the cover integral as an integral against an honest product measure.
- `integral_fundamentalDomain_eq_boxVolume_smul` -- **V50**: the cover integral is `(2 pi)^d` times the cylinder integral.
- `liftL2Transport_of_isBoxLift` -- **V51, `MainData`'s `htransport`**, discharged at the constructed descent.
- `liftL2Transport_const_mul_of_isBoxLift` -- `MainData`'s `htransportI`, the same gate at the argument `i (F . D_t u)`.

## Mathematical role

**The scalar is forced, not chosen.** Writing `descend u := C . [u]` and `ulift g := C' . (box
lift)`, `MainData`'s naming equations force `C C' = 1` and `RegularizedVP.LiftL2Transport` forces
`C'^2 (2 pi)^d = 1`, because the cover integral over one period box carries `(2 pi)^d` more mass
than the mass-1 torus. The unique solution is `C = (2 pi)^{d/2}`, `C' = (2 pi)^{-d/2}`. In
`liftL2Transport_of_isBoxLift` the `(2 pi)^d` produced by
`Internal.TorusBox.map_boxToCylinder` on the right is cancelled by `descendScalar^2` on the left,
so **the constant does not appear in the conclusion**.

**The cover is `boxToTorus`, at period `2 pi`.** `MainData` fixes `P = 2 * Real.pi` on `hper`,
`hIBP`, `htransport` and `htransportI`, and a continuous lift periodic in two incommensurable
periods is constant in `z`, so the `1`-periodic cover an earlier design used is the wrong object.
Because the descent goes through `Internal.TorusBox.map_boxToCylinder` and `cylinderMeasure`
rather than through `UnitAddTorus.integral_preimage` at Mathlib's `volume`, **the instance diamond
recorded as `MATH-torus-instance` is never met on this route** and no reconciliation is needed.

`IsBoxLift.unique` is what makes `descend` well defined without a choice of representative:
`boxToTorus` and `CoordSobolev.toEuclid` are both surjective (the first is
`CylinderFourier.surjective_boxToTorus`, already landed in `Base/TorusLineDeriv/Multiplier.lean`
and reused rather than restated), so two representatives that pull back to the same function agree
*everywhere*, hence the two classes agree a.e. and `MeasureTheory.Lp.ext` finishes.

## Downstream users

`LandauDamping/Gevrey/Nonlinear/Witness/Drift/Modes.lean` and
`LandauDamping/Gevrey/Nonlinear/Witness/Drift.lean` consume `boxProdMeasure`,
`integral_fundamentalDomain_eq_boxProd` and `integral_comp_toEuclid`; slices S11-S12 of the P08
nonvacuity programme are the remaining consumers.

## Compatibility notes

**`0 < d` is a hypothesis the approved blueprint does not have, and it is necessary.** The
blueprint's V49, V50 and V51 are stated unconditionally. `RegularizedVP.fundamentalDomain d P` is
`Set.Ico (0 : X d) (fun _ => P) x univ`, and `Set.Ico` on `X d = Fin d -> R` is the **Pi-order**
interval: `x < c` means `x <= c` together with `not (c <= x)`. At `d = 0` the order on `X 0` is
trivial, `0 < c` is false, and the interval is **empty** -- so `fundamentalDomain 0 P` is empty,
every integral over it is `0`, and V50/V51 are false as stated. The three declarations therefore
carry `0 < d`. Measured, not anticipated; the blueprint's own warning about `Set.Ico` named the
Pi-order trap but not this consequence of it.

**`liftL2Transport_of_isBoxLift` carries no integrability hypothesis**, where the blueprint's V51
carries `hint : Integrable (fun q => conj (a q) * b q)`. That hypothesis is free: `a` and `b` are
a.e. equal to `L2` representatives, so the product is integrable by Cauchy-Schwarz
(`MeasureTheory.L2.integrable_inner`). The landed statement is strictly stronger and, unlike the
blueprint's, does not mention the existentially bound representatives in its own hypotheses --
which the blueprint's spelling could not have elaborated as written.

`descend` is spelled `descendScalar d . boxClass u` rather than the blueprint's
`if h : ... then scalar . h.choose else 0`. The two are the same function (`C . 0 = 0`); factoring
`boxClass` out is what lets `boxClass_eq` and `boxClass_eq_zero` be stated once and reused by
`descend_const_mul`.

`descend_const_mul` is proved at an **arbitrary** complex scalar, not only at `i`. The `c = 0` and
`c != 0` cases are genuinely different: at `c = 0` the image is the zero function, which does have
a box lift; at `c != 0` a box lift of `c u` transports back to one of `u`.

## Deferred tasks

None. `MATH-torus-instance` is **touched and not fired**: this module is the route the blueprint
predicted would avoid it, and the record of that is in the module docstring. What remains before
`Nonlinear.MainData` is inhabited is the transport constructor (blueprint V33(d)) and the datum
itself (slices S11, S12).
