---
module_path: LandauDamping/Base/TorusLineDeriv/Engine.lean
import_path: LandauDamping.Base.TorusLineDeriv.Engine
namespace: CylinderFourier
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: def:P08-field
    declaration: mFourierCoeff_lineDeriv
    status: partial
    divergence: the **position leg** of the clause only. `def:P08-field` says the transport operator
      `D_t = grad_v - t grad_z` acts on the mixed coefficient as multiplication by `i(eta - tk)`
      componentwise; this declaration proves the `i k_j` half of that symbol, namely
      `mFourierCoeff (d_{z_j} U) k = i k_j * mFourierCoeff U k`, and says nothing about the velocity
      leg or about the sum. The velocity leg is `srcFtCLM_lineDerivOp`
      (`Base/CoordSobolev/SrcFourierDeriv.lean`); the two are added and applied to a profile in
      `Nonlinear.isDtCoeff_of_shiftedVelocityDeriv` (`Gevrey/Nonlinear/DtBridge.lean`), which is
      where the full clause is recorded. The regularity is the repository's disclosed form -
      measurability of the translates, existence of the translation-line derivative on a ball for
      a.e. position, a uniform bound on it with the constant bound outside the position and the
      parameter, and integrability of `U` on the mass-one torus - where `def:P08-field` states no
      regularity at all and defers it to `ass:P08-S`.
tags:
  - torus-fourier-coefficient
  - translation-line-derivative
  - parametric-integral
  - probability-measure
  - no-torus-differentiability
  - sign-surface
  - promotion-candidate
---

# The torus Fourier coefficient of a translation-line derivative

`UnitAddTorus.mFourierCoeff (d_{z_j} U) k = i k_j * UnitAddTorus.mFourierCoeff U k`, proved with
**no differentiability theory on the torus at all**.

## Main theorems

- `torusShift_add`, `torusShift_neg`, `torusShift_smul_single_neg` -- `torusShift` is a group
  homomorphism, and a forward shift by `s` is a backward shift by `-s` (the shape
  `mFourierCoeff_comp_sub` consumes).
- `mFourier_neg_torusShift_single` -- the mode pullback of a backward coordinate shift is
  `exp (i s k_j)`, with **no `2pi`**: the two sign flips cancel.
- `mFourierCoeff_translate_single` -- the translation law along a coordinate line, for **every**
  `U` with no hypothesis whatsoever.
- `hasDerivAt_mFourierCoeff_translate_single` -- the `s`-derivative through the translation law at
  `s = 0`. This is the whole "differentiate the torus coefficient in position" half of the seam,
  and it costs no differentiation theory.
- `integrable_of_bound_torusMeasure`, `integrable_mFourier_smul_torusMeasure`, `mFourierCoeff_sub`
  -- integrability from a uniform bound on the mass-one torus, integrability of the
  `mFourierCoeff` integrand, and additivity of `mFourierCoeff` on integrable functions.
- `norm_mFourierCoeff_le` -- every Fourier coefficient is bounded by the function's `L^1` norm, with **no** integrability hypothesis and constant `1`, the torus measure having mass one. **Moved here 2026-08-07 (gate G4-c-i of the P08 synthesis blueprint)** from `Gevrey/Nonlinear/Interface/Convolution.lean`, where it was misfiled under a P08 namespace: it mentions no field, no profile and no Landau-damping object, and `Base/CylinderEnvelope.lean` needs it. The statement is unchanged; the one citation that changed is `Background.norm_mFourier_apply` to the identical `CylinderFourier.norm_mFourier_apply`, which is what this layer can reach.
- `hasDerivAt_integral_torusMeasure` -- Mathlib's
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le` specialized to `torusMeasure d`, whose
  dominating function collapses to a single constant because the measure is a probability measure.
- `hasDerivAt_mFourierCoeff_family_of_dominated` -- the engine with the (unimodular,
  parameter-independent) mode factor in place, stated for a general family so that both
  differentiation sites of the bridge are one lemma.
- `hasDerivAt_mFourierCoeff_of_dominated` -- the `s`-derivative through the integral.
- `mFourierCoeff_lineDeriv` -- **the position leg of `def:P08-field`**, by `HasDerivAt.unique`
  against the translation law.

## Mathematical role

The identity looks like it needs `fderiv` on `UnitAddTorus (Fin d)`, and neither `AnalysisBase` nor
Mathlib has one -- Mathlib's own circle integration-by-parts lemmas
(`AddCircle.fourierCoeffOn_of_hasDeriv_right` and its two neighbours) are stated for
`f f' : R -> C` on an interval, i.e. **on the periodic lift**, and all three require `n != 0`.

It does not. What the identity needs is a derivative *along the translation one-parameter
subgroup*, which is a derivative of a function `R -> C`:
`s |-> mFourierCoeff (U (. + torusShift (s * e_j))) k` is differentiated at `s = 0` twice, once
through the translation law (giving `i k_j * mFourierCoeff U k`) and once through the integral
(giving `mFourierCoeff DU k`). No chart, no manifold instance, no torus `fderiv`, no integration by
parts and no boundary term: periodicity is already inside the quotient. There is also **no
`k j = 0` case split** -- both sides are `0` there.

This is why closing `MATH-P08-Dt-carrier-seam` does **not** consume
`MATH-P08-fieldC1-open`: every regularity hypothesis here is on the lift, on `Geometry.X d` and on
`R`, never on the torus, so that entry's trigger ("any statement needs differentiability of the
physical field **on the torus**") does not fire.

## Downstream users

`Base/TorusLineDeriv/Multiplier.lean` (the lift form) and, through it,
`Gevrey/Nonlinear/DtBridge.lean`. `hasDerivAt_mFourierCoeff_family_of_dominated` is also the engine
for the *velocity* line in `Nonlinear.hasDerivAt_fiberCoeff_of_dominated`.

## Compatibility notes

**The `label: def:P08-field` row above must be re-homed when this module promotes.** The
row records that `mFourierCoeff_lineDeriv` formalizes one leg of a P08 clause, which is true
here and would be nonsense in `AnalysisBase` -- that repository formalizes no P08 source. On
promotion the row moves onto the LandauDamping consumer that cites the leg
(`Gevrey/Nonlinear/DtBridge.lean`), and only the declaration travels.

The symbol produced here is `+i k_j`, and it is a genuine sign surface: the companion velocity leg
produces `+i eta_j` and `Nonlinear.dtSymbol` subtracts them with the `t`. A flip in either leg gives
`i(eta + tk)`, and `Nonlinear.dtSymbol_shift`'s cancellation would break with it. The `+` is forced
by `mFourierCoeff_translate_single`'s phase `exp (i s k_j)`, derived in a named `have` rather than
left to `simp`, and checked independently against `sympy` in the blueprint's `math-check:` line.

## Deferred tasks

Nothing here mentions a profile, a regularizer, a field or Landau damping: it is
`UnitAddTorus.mFourierCoeff` calculus and belongs in `AnalysisBase`'s `HarmonicAnalysis/Cylinder/`
beside `SourceNormalized/Shear.lean`, whose `mFourierCoeff_comp_sub` it consumes. Promotion
candidate, same batch as `PROM-P08-torusconv`.
