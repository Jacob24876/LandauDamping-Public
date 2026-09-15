---
module_path: LandauDamping/Gevrey/Nonlinear/Cancellation.lean
import_path: LandauDamping.Gevrey.Nonlinear.Cancellation
namespace: LandauDamping.Nonlinear
dependency_layer: Kinetic
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: lem:P08-annih
    declaration: shiftedDivergence_pullbackField_eq_zero'
    status: partial
    divergence: the differentiability of the transported field is assumed rather than proved, so
      the statement holds for those fields that satisfy it rather than for the regularized electric
      field unconditionally. Blueprint item 50 was restated at a human gate to carry this
      hypothesis, item 49 (its intended discharge) being a blueprint defect - see
      `MATH-P08-fieldC1-open`.
      **CORRECTED 2026-08-06 (Audit 3, finding B2): the narrowing is a CHOICE here, not a
      necessity, and this row previously implied otherwise.** `hC1` is stated on `Geometry.X d`,
      and `FieldTrace.field_component_contDiff` (`FieldBound/Termwise.lean:278`) proves
      `ContDiff R N` for that very function on that very carrier, so at `N = 1` the hypothesis is
      dischargeable under hypotheses P08 already assumes; the repo composes exactly this in
      `shiftedDiv_pullbackField_eq_zero`. `MATH-P08-fieldC1-open`'s "no differentiability theory on
      `UnitAddTorus`" is true but is about a **different carrier** than this declaration's. The
      hypothesis is kept deliberately, because `rem:P08-kinematics`' point is that differentiability
      **alone** suffices - no Poisson structure, no decay - and a discharged version would bury that
      behind `ass:P08-W`. So: `partial` for what it assumes, by choice, with the discharge available
      one lemma away.
  - label: eq:P08-annih
    declaration: shiftedVelocityDeriv_realTransport_eq_zero
    status: partial
    divergence: same narrowing as the `lem:P08-annih` row - componentwise differentiability of the
      field is a named hypothesis. The source states the display for a `C^1` field on the torus;
      the Lean states it on the unwrapped coordinate space that the repository's shifted-derivative
      calculus lives on.
  - label: eq:P08-divfree
    declaration: shiftedDivergence_realTransport_eq_zero
    status: partial
    divergence: same narrowing again, in the real-coefficient shape that the skew-cancellation layer
      consumes. The source derives the display inside the proof of `lem:P08-drift` from
      `eq:P08-annih`; here it is a separate declaration because it is the literal hypothesis of
      `l2_skew_cancellation`.
  - label: lem:P08-drift
    declaration: drift_pairing_purely_imaginary
    status: partial
    divergence: the source's part (i) is the identity that the pairing equals minus its own
      conjugate for `u` in `H^1`; the Lean states the equivalent vanishing of the real part and
      carries four of the source's proof steps (the periodic lift, the velocity-boundary flux, the
      shifted-divergence integration by parts, and the lift-to-`L^2` transport) as explicit
      hypotheses, exactly as the repository's `l2_skew_cancellation` does. Smoothness replaces
      `H^1`, and the source's `t >= 0` is not needed. Since 2026-08-08 the period `P` of the
      `z`-cover is an explicit parameter shared by the periodicity, integration-by-parts and
      transport gates, so a caller works in one normalization; `prop:P08-decomp` uses
      `P = 2 * Real.pi` (`MATH-P08-drift-period-cover`). The period is inert -- it cost zero proof
      lines and no factor enters `shiftedVelocityDeriv`.
  - label: eq:P08-drift
    declaration: drift_pairing_eq_zero_of_real
    status: partial
    divergence: part (ii) with the same four gated hypotheses as part (i), plus two more that the
      imaginary half needs, `LiftL2Transport` transporting only real parts - a second instance of
      that same gate at the argument scaled by the imaginary unit, and linearity of the abstract
      descent map at that one point. Realness of `u` is carried in physical space (a.e. realness of
      the function) rather than being derived from realness of the profile, the equivalence with
      conjugate symmetry not being formalized. All four period-carrying gates
      (`hper`, `hIBP`, `htransport`, `htransportI`) are stated at one shared period `P`, which
      `prop:P08-decomp` takes to be `2 * Real.pi` to match `dtLift`'s cover
      (`MATH-P08-drift-period-cover`).
  - label: rem:P08-kinematics
    declaration: shiftedDivergence_pullbackField_eq_zero'
    status: proved
    divergence: the remark's content is structural, and it is discharged structurally: the
      repository lemma this re-exports assumes nothing about the field beyond differentiability, so
      the false target that the remark warns against has no hypothesis slot to occupy.
tags:
  - landau-damping
  - gevrey
  - transport
  - exact-cancellation
  - integration-by-parts
  - skew-adjointness
  - kinetic
---

# P08 slice 6, items 50, 56 and 57 -- the annihilation identity and the exact cancellation of the
top-order transport term

`lem:P08-annih` (with `eq:P08-annih`, `eq:P08-divfree`) and `lem:P08-drift` (with `eq:P08-drift`).
The `lem:P08-real` propagation layer is `Cancellation/Realness.lean`.

This is the one place in the packet where a term is made to **vanish exactly** rather than be
estimated.

## Main theorems

- `shiftedVelocityDeriv_realTransport_eq_zero` -- `eq:P08-annih` componentwise: the shifted derivative annihilates each component of the free-transport pullback of a differentiable real field.
- `shiftedDivergence_realTransport_eq_zero` -- `eq:P08-divfree`: the shifted divergence of that pullback vanishes. This is the literal `hdivfree` hypothesis of the skew-cancellation theorem.
- `shiftedDivergence_pullbackField_eq_zero'` -- `lem:P08-annih` at the packet's own field, carrying the differentiability hypothesis explicitly.
- `im_fderiv_eq_zero` -- the Frechet derivative of a real-valued complex-valued function is real-valued.
- `im_shiftedVelocityDeriv_eq_zero` -- the shifted derivative of a real-valued function is real-valued; this is the source's `conj (L u) = L (conj u)` for a first-order operator with real coefficients.
- `im_skewIntegrand_eq_zero` -- the skew integrand of a real-valued function against a real coefficient field is real-valued.
- `drift_pairing_purely_imaginary` -- `lem:P08-drift`(i): the top-order transport pairing has vanishing real part.
- `drift_pairing_eq_zero_of_real` -- `lem:P08-drift`(ii), `eq:P08-drift`: for real `u` the pairing vanishes.

## Mathematical role

`rem:P08-kinematics` is the reason this module exists in the shape it does. The first-pass sketch
says the skew term vanishes "because the shifted divergence of the transported field is zero"
without saying why, and the natural guess -- divergence-freeness of the electric field -- is
**false**, since the divergence of the field is the density, by the Poisson equation. What is true
is stronger and cheaper: the shifted derivative annihilates *each component* of the pullback of
*any* differentiable field along free transport, because it is the derivation that is constant
along the characteristics. No property of the field is used at all.

The repository lemma re-exported here, `FieldTrace.shiftedDivergence_pullback_eq_zero`, assumes
nothing about its field beyond componentwise differentiability. So the false target the remark warns
against is **structurally unreachable** from it: there is no hypothesis slot into which a Poisson
equation could be smuggled, and the conclusion holds for fields that manifestly do not satisfy one.
That is why item 50 is a specialization rather than a proof, and why carrying the differentiability
hypothesis costs the packet nothing mathematically.

Part (i) of `lem:P08-drift` is the repository's `l2_skew_cancellation` at the identity regularizer.
Part (ii) needs the *imaginary* half of the same pairing, which the existing transport gate does not
supply; rather than posit a second gate that would assert the conclusion, the imaginary half is
obtained from one more instance of the *same* gate, at the argument scaled by the imaginary unit,
plus linearity of the abstract descent map at that one point. Realness of the skew integrand is then
genuine work (`im_fderiv_eq_zero` and its two consequences), not an assumption.

`rem:P08-tool-caution`(ii) demands that a formalization **discharge** realness and no-boundary
rather than assume the estimate-lint rule's conclusion. Realness of the coefficient field is
discharged by its type, realness of `u` by the hypothesis plus the three lemmas above, and
no-boundary by the flux and integration-by-parts gates.

## Downstream users

`Gevrey/Nonlinear/Algebraic/Steps.lean`'s `inner_Bw_BLw_eq_commutator` (blueprint item 70,
`eq:P08-topgone`) is the first consumer of `drift_pairing_eq_zero_of_real`, at
`H = CylinderFourier.CylinderL2 d d`; through it, `prop:P08-decomp` Step 5. `thm:P08-main` is not
in the tree; see `MATH-P08-slices4to11`.

## Compatibility notes

- The four gated structures come from `LandauDamping/RegularizedVP/SkewCancellation.lean`, which
  deliberately does not construct the descent map from the coordinate space to the ambient `L^2`,
  so that no identification is fabricated. Every statement here inherits that.
- **The carrier is abstract, since 2026-08-07.** Both items are stated over
  `{H : Type*} [NormedAddCommGroup H] [InnerProductSpace C H]`, matching
  `RegularizedVP/SkewCancellation.lean` as generalized for blueprint item 69 (gate G69-A(a),
  human-approved). Nothing in either proof uses the carrier beyond its complex inner product, so
  the generalization cost **zero** proof lines and every existing consumer still unifies at
  `H = H_phys d`. What it buys: `prop:P08-decomp` lives on `CylinderFourier.CylinderL2 d d`, and
  its Step 5 is exactly item 57; without the abstract carrier that step would need a
  `cylinderMeasure` versus `volume` isometry, which is `MATH-torus-instance`'s instance diamond.
  With it, item 57 applies by unification and the measure seam is never crossed. The register
  entry `MATH-P08-drift-imaginary-gate` records that its trigger fired here and why the
  complex-valued-gate fix was deliberately not bundled.
- A.e. realness is upgraded to everywhere realness through continuity and open-positivity of the
  ambient measure, so the hypothesis stays in the shape the source uses.
- The source states `lem:P08-drift` for `t >= 0` and `u` in `H^1`; the Lean uses arbitrary `t` and
  smooth `u`, matching `l2_skew_cancellation`. Neither change strengthens the conclusion.

## Deferred tasks

- The two extra hypotheses of `drift_pairing_eq_zero_of_real` (`hdescendI`, `htransportI`) exist
  only because the transport gate is real-part-only. A complex-valued `LiftL2Transport` in
  `SkewCancellation.lean` would remove both; tracked as `MATH-P08-drift-imaginary-gate`.
- The realness hypothesis of part (ii) is carried in physical space rather than derived from
  conjugate symmetry of the profile, because blueprint item 52 is absent
  (`MATH-P08-conjsym-open`). **Item 52 would not remove it even if proved**, a finding recorded in
  that entry on 2026-08-07: `hureal` is realness of the **lift on `X d x X d`** w.r.t. `volume`,
  while item 52 speaks about a `CylinderL2` class w.r.t. `cylinderMeasure`, and the descent between
  the two is formalized nowhere. The hypothesis therefore propagates to `prop:P08-decomp`, where it
  is disclosed as the `weaker:` row of `eq:P08-topgone` and `eq:P08-decomp`.
