---
module_path: LandauDamping/Base/TorusLineDeriv/Multiplier.lean
import_path: LandauDamping.Base.TorusLineDeriv.Multiplier
namespace: CylinderFourier
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: def:P08-field
    declaration: mFourierCoeff_coordDerivX_lift
    status: partial
    divergence: the **position leg** of the clause, in lift form. It proves
      `mFourierCoeff Du k = i k_j * mFourierCoeff U k` for a `Du` presented as the descent to the
      torus of `CoordSobolev.coordDerivX j` of the `2pi`-periodic lift `u = U . boxToTorus`, which is
      the form a caller holding a physical field on the box actually has; it says nothing about the
      velocity leg or about the sum, both of which enter only in
      `Nonlinear.isDtCoeff_of_shiftedVelocityDeriv`. The regularity is the disclosed form - the lift
      differentiable everywhere, its coordinate derivative bounded by a constant bound outside the
      point, measurability of the translates and integrability of `U` on the mass-one torus - where
      `def:P08-field` states no regularity at all.
tags:
  - periodic-lift
  - box-to-torus
  - coordinate-derivative
  - norm-seam
  - two-carriers
  - promotion-candidate
---

# The periodic lift: a torus translation-line derivative **is** `coordDerivX` of the lift

This is the whole "two carriers" reconciliation for the *position* variable, and it is one
computation.

## Main theorems

- `boxToTorus_add`, `surjective_boxToTorus` -- `Internal.TorusBox.boxToTorus` is additive (in the
  mixed spelling `boxToTorus (x + y) = boxToTorus x + torusShift (toEuclid d y)`) and surjective.
- `lineDeriv_lift_eq_coordDerivX` -- the torus translation-line derivative of a pullback *is*
  `CoordSobolev.coordDerivX j` of the lift, at an arbitrary parameter `s` and under
  `DifferentiableAt` at the single point.
- `mFourierCoeff_coordDerivX_lift` -- **the position leg of `def:P08-field` in lift form**, from
  `Engine.lean`'s `mFourierCoeff_lineDeriv`.

## Mathematical role

`boxToTorus` is additive, so the translation line `s |-> boxToTorus x + torusShift (s * e_j)` of the
torus **is** the coordinate line `s |-> boxToTorus (x + s * Pi.single j 1)` of the `2pi`-box, and
differentiating along it is `coordDerivX j` of the lift. Composed with the engine, this gives the
position half of the transport symbol for a derivative presented on `Geometry.X d`.

Surjectivity of `boxToTorus` does two jobs: it makes the descent hypothesis
`hDu : forall x, Du (boxToTorus x) = du x` determine `Du` completely (so `Du` is not an extra degree
of freedom), and it transfers the caller's bound `forall x : Geometry.X d, ||du x|| <= C` to the
bound on `Du` the engine needs, with `C` still bound outside everything. `hDu` is satisfiable exactly
when `du` is `2pi`-periodic, which it is when `u` is a pullback along `boxToTorus`
(`Geometry.periodic_coordinateDerivative`).

## Downstream users

`Gevrey/Nonlinear/DtBridge.lean`, via `DtBridgeRegular.mFourierCoeff_pos_leg`.

## Compatibility notes

**The `label: def:P08-field` row above must be re-homed when this module promotes.** The
row records that `mFourierCoeff_coordDerivX_lift` formalizes one leg of a P08 clause, which is true
here and would be nonsense in `AnalysisBase` -- that repository formalizes no P08 source. On
promotion the row moves onto the LandauDamping consumer that cites the leg
(`Gevrey/Nonlinear/DtBridge.lean`), and only the declaration travels.

Every regularity hypothesis is on the **lift** -- on `Geometry.X d` and on `R` -- and none is on the
torus. That is what keeps `MATH-P08-fieldC1-open`'s trigger from firing.

## Deferred tasks

The box-to-torus lift bridge; it consumes `AnalysisBase`'s `Internal/TorusBox.lean` and this
repository's `Base/CoordSobolev/`. Promotion candidate travelling with `M-4-pile`/`M-batch` (the
`coordDerivX` calculus outside `Base/CoordSobolev.lean`).
