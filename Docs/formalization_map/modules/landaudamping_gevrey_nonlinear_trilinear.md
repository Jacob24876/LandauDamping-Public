---
module_path: LandauDamping/Gevrey/Nonlinear/Trilinear.lean
import_path: LandauDamping.Gevrey.Nonlinear.Trilinear
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-Arho
    declaration: ennStreamNormA
    status: partial
    divergence: the sum runs over all of the integer lattice rather than the punctured lattice as
      `eq:P08-Arho` writes it; this enlarges the right-hand side of every estimate that consumes
      it, so each is a fortiori true. Same convention as the pre-existing `streamNormA`, tracked by
      register entry `LBL-P07-F4`, of which P08 is a second consumer.
  - label: lem:P08-field
    declaration: field_conversion
    status: proved
    divergence: `eq:P08-field`, the pointwise conversion, with the constant `sqrt 2 * C_W` and the
      exponent `1 + p - sigma` verbatim; `ell != 0` is an explicit hypothesis, spelled as
      `Regions.lean` spells it.
  - label: eq:P08-field2
    declaration: ennWeightedL2_field2_le
    status: partial
    divergence: the density norm on the right is the full-lattice `ennStreamNormA` rather than the
      source's punctured sum, so the right-hand side is enlarged (see the `eq:P08-Arho` row). The
      bracket factor is supplied by the weighted norm and an arbitrary extended-nonnegative
      prefactor is carried, which is how the four trilinear estimates apply the display.
  - label: eq:P08-field3
    declaration: ennWeightedL2_field3_le
    status: partial
    divergence: same enlargement of the density norm as the `eq:P08-field2` row, and the same
      prefactor-carrying shape.
  - label: lem:P08-fielddens
    declaration: ennL2_fielddens_le
    status: partial
    divergence: the `l^2` form of `eq:P08-fielddens` that Region I consumes, with the same
      full-lattice density norm; the pointwise display itself is the pre-existing
      `symbolB_onLine_mul_field_le`, which this composes with a lattice sum.
  - label: lem:P08-fieldsum
    declaration: field_l1_le_one_bracket
    status: partial
    divergence: `eq:P08-fieldsum`'s summability clause only. The weight sum in the constant runs
      over all of the lattice rather than the source's punctured sum, hence is larger by the single
      zero-frequency term, and the source's finiteness assumption on the density norm appears as an
      explicit summability hypothesis, which is load-bearing because that norm is a `tsum` and
      hence zero on a non-summable family. The `C^1` and pullback clauses of the lemma are **not**
      formalized; see Deferred tasks.
  - label: lem:P08-fieldsum
    declaration: enorm_fieldSymbol_zero
    status: proved
    divergence: the vanishing of the zero field mode, which `eq:P08-rhoE` states as a definition
      and which is what makes every punctured lattice sum in this packet equal to the
      corresponding full-lattice sum.
tags:
  - landau-damping
  - gevrey
  - field-conversion
  - density-norm
  - ennreal
  - lattice-summability
  - asymptotics
---

# P08 slice 5, items 45-48 -- the field conversion and the automatic field summability

`lem:P08-field` (`eq:P08-field`, `eq:P08-field2`, `eq:P08-field3`) and the summability half of
`lem:P08-fieldsum` (`eq:P08-fieldsum`).

This is the layer that converts a *field* factor into a *density* factor, which is what the main
theorem's right-hand side is stated in. Each of the four trilinear estimates uses exactly one of the
three lattice-norm bounds below to control its lattice-symbol factor.

## Main definitions

- `ennStreamNormA` -- `eq:P08-Arho`, the density norm as an element of the extended nonnegatives. Total, and infinite on a non-square-summable density, which is what makes the bounds below unconditional where the real-valued `streamNormA` would silently read zero.

## Main theorems

- `ennStreamNormA_ne_top_and_eq` -- the bridge to the real `streamNormA`, with finiteness in **conclusion** position.
- `field_conversion` -- **item 45**, `eq:P08-field`, the pointwise conversion. Carries `ell != 0`.
- `enorm_fieldSymbol_zero` -- the zero field mode vanishes.
- `ennL2_fielddens_le` -- `lem:P08-fielddens` in lattice-`l^2` form, the factor bound Region I consumes.
- `ennWeightedL2_field2_le` -- **item 46**, `eq:P08-field2`.
- `ennWeightedL2_field3_le` -- **item 47**, `eq:P08-field3`, one bracket fewer on the left and one power of the time bracket fewer on the right.
- `field_l1_le_one_bracket` -- **item 48**, `eq:P08-fieldsum`'s summability clause, returning both the summability and the explicit bound.

## Mathematical role

`field_conversion` is where the surplus polynomial weight the density carries beyond what
summability needs is converted into time decay, and it is the single place in the packet where
`ell != 0` buys that decay: the step that replaces the on-line bracket by the time bracket is false
at the zero mode. That refund is the whole content of the absorption discussion, and it reaches the
estimates through `ennWeightedL2_field2_le`.

`field_l1_le_one_bracket` is what makes the standing regularity assumption's field summability
automatic rather than assumed.

## Downstream users

`Gevrey/Nonlinear/Estimates.lean` (all four trilinear estimates). The summability clause is what
the annihilation lemma of the cancellation slice will consume.

## Compatibility notes

**The `ell != 0` spelling, and why the sums are full-lattice.** The pointwise conversion carries
`ell != 0` as an explicit hypothesis, identically to `Regions.lean`'s on-line bracket lemmas, whose
step is the one place the hypothesis is spent. The lattice-`l^2` forms sum over **all** of the
lattice where the source writes the punctured lattice; that is neither a weakening nor a hypothesis,
because the zero field mode vanishes identically (`enorm_fieldSymbol_zero`), so the zero-mode term of
every left-hand side here is zero and the two sums are **equal**. It is discharged as a case split
inside each proof, never as a hypothesis on the density on some statements and a subtype sum on
others.

**Where the enlargement really is.** The divergence rows above are about the *right*-hand sides: the
density norm and the weight constant sum over the full lattice, which makes them larger than the
source's punctured versions. Both are the repository's standing convention, inherited from
`streamNormA` and `latticeBracketConst`.

**Extended nonnegatives, deliberately.** Under gate G6-A the density norm on the right of
`eq:P08-field2` and `eq:P08-field3` must be the extended-nonnegative `ennStreamNormA` and not the
real `streamNormA` pushed forward: the latter is zero on a non-square-summable density, which would
make the bound false rather than vacuous. Item 48 is the one item in this slice still stated in the
reals, because what the standing regularity assumption wants there *is* finiteness; it therefore
carries the source's own finiteness assumption explicitly.

## Deferred tasks

Register id: `MATH-P08-fieldC1-open`.

**Blueprint item 49 is not formalized, and the blueprint is wrong about why it would be cheap.**
Item 49 asks for `E_eps(t,.)` in `C^1` of the torus with a sup-Sobolev bound, plus boundedness of
the pullback with bounded first derivatives, and calls it largely a re-export of
`continuous_fieldOfCoeff`, `field_component_contDiff` and `pullbackField_WNinf_bound`. Measured:
those three do not compose. `continuous_fieldOfCoeff` concerns the Fourier synthesis on the unit
torus and gives **continuity only**; neither this repository nor the base library has *any*
differentiability theory on that torus. The two smoothness results are stated for a **different**
construction -- the regularized field on the sup-normed box, built from a mixed coefficient field --
not for the synthesis from the field symbol used here. So item 49 needs either a `C^1` theory of
Fourier series on the unit torus or a bridge across the torus-versus-box seam. This is the same class
of defect as the blueprint's regularizer-symbol items, in a new place. Nothing in this slice consumes
item 49; its consumer is the annihilation specialization in the cancellation slice.

No `sorry`/`admit`/`axiom`.
