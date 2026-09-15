---
module_path: LandauDamping/Physical/Analysis.lean
import_path: LandauDamping.Physical.Analysis
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - harmonic-analysis
  - fourier
  - physical-side
  - uniqueness
  - normalization
---

# The analysis map: from a physical function to its mixed coefficient field

## Main definitions

- `boxCoeff` — the position analysis map on the source box `Q_d = (0, 2π]^d`, normalized by
  `(fourierModeNormalization d)⁻¹ · ((2π)^d)⁻¹` so that `Limit.latticeProfile` inverts it exactly.
- `physCoeff` — the mixed analysis map: the unnormalized velocity analysis map
  `Limit.velocityAnalysis` in `v`, followed by `boxCoeff` in `x`.
- `physMomentCoeff` — `physCoeff` applied to the velocity moment `v^α u`; this is the family a
  physical competitor contributes to `Limit.UnregProfileSolutionOn.a`.
- `massOneCoeff` — the textbook Fourier coefficient `(2π)^{-d}∫_{Q_d} u e^{-i⟪k,·⟫}`, i.e. the one
  adapted to the *unnormalized* character `Limit.latticeChar` rather than to `Limit.fourierMode`.
  This is the `ρ̂(k)` of a source display, and the coefficient every lattice synthesis in
  `PhysicalPDE/Density.lean` reads off.

## Main theorems

- `boxCoeff_def`, `physCoeff_apply`, `physMomentCoeff_apply` — the defining identities.
- `fourierModeNormalization_ne_zero_complex` — `(2π)^{-d/2} ≠ 0` as a complex scalar, the
  positivity fact every cancellation in this module spends.
- `boxCoeff_eq_mFourierCoeff` — **GATE U5-a's compatibility statement**: the pointwise box
  coefficient of a `2π`-periodic function is `(2π)^{d/2}` times Mathlib's mass-one
  `UnitAddTorus.mFourierCoeff` of any torus representative. No integrability hypothesis is needed:
  the two integrands agree at every point of the box, so the identity holds at the Bochner
  integral's junk value too.
- `hasSum_boxCoeff_fourierMode` — box Fourier inversion in the `boxCoeff`/`Limit.fourierMode`
  pairing, with **no** leftover constant. This is the statement that fixes `boxCoeff`'s
  normalization.
- `massOneCoeff_def`, `massOneCoeff_eq_nu_mul_boxCoeff`, `boxCoeff_eq_nu_inv_mul_massOneCoeff`, `massOneCoeff_const_mul`
  — the defining identity, the two conversions to `boxCoeff` (they differ by exactly
  `fourierModeNormalization d`), and the scalar law.
- `massOneCoeff_eq_mFourierCoeff` — `massOneCoeff` **is** Mathlib's `UnitAddTorus.mFourierCoeff`,
  with no constant at all. This is what identifies it as *the* coefficient a source display means,
  and it is the different-artefact check on the normalization: `boxCoeff` needs a `(2π)^{d/2}`
  there and this one needs nothing.
- `hasSum_massOneCoeff_latticeChar` — box Fourier inversion in the mass-one/`latticeChar` pairing,
  termwise identical to `hasSum_boxCoeff_fourierMode`.
- `physMomentCoeff_zero` — the zeroth moment's coefficient field is the analysis map itself.
- `profileReconstruction_congr_of_ae` — two coefficient fields with continuous velocity fibres
  that agree `coeffMeasure`-a.e. have the same `Limit.profileReconstruction` at every `(z, v)`.

## Mathematical role

`Limit.profileReconstruction` is the **synthesis** direction: coefficients to function. A physical
competitor arrives as a function, so the uniqueness argument needs the **analysis** direction, and
this module fixes it once.

**The normalization is derived, not chosen.** Four normalizations coexist in this development and
each is correct in its own layer: `Limit.fourierMode` carries `(2π)^{-d/2}`, `Limit.latticeChar`
carries none, `Limit.velocitySynthesis` carries `(2π)^{-d}`, and
`CylinderFourier.Internal.TorusBox.boxMeasure` has total mass `(2π)^d`. Writing
`w(z) = ∑_k c_k e^{i⟪k,z⟫}` with `c_k` Mathlib's mass-one coefficient, the quantity
`Limit.latticeProfile` must be fed is `(2π)^{d/2}·c_k` — which is exactly `boxCoeff`.
`hasSum_boxCoeff_fourierMode` is that statement, and it closes with nothing left over; had the
constant in `boxCoeff` been chosen differently the identity would be off by a power of `2π`.
Blueprint risk R3 named this family as the packet's single largest silent-cost risk, and this is
where it is discharged.

**Two coefficients, one per character, and neither is redundant.** `boxCoeff` is the coefficient
that pairs with `Limit.fourierMode = ν_d e^{i⟪k,·⟫}` and therefore the one whose synthesis is
`Limit.profileReconstruction`; `massOneCoeff` is the coefficient that pairs with
`Limit.latticeChar = e^{i⟪k,·⟫}` and therefore the one whose synthesis is
`Limit.physicalDensity`/`Limit.physicalField`. Both syntheses occur in this development, so both
coefficients are needed, and using either where the other belongs inserts a spurious `(2π)^{±d/2}`.
That is exactly the defect `MATH-R10-competitor-field-mode-normalization` recorded on the field
leg, and `massOneCoeff` is what closes it.

`profileReconstruction_congr_of_ae` is stated through the landed
`Limit.eq_of_ae_eq_coeffMeasure_of_continuous_fibre` (counting measure has no nonempty null set in
the lattice direction; the velocity direction is Lebesgue against continuous fibres) rather than
through a fibre-by-fibre `integral_congr_ae`. That is deliberate: the continuity form carries no
integrability or summability hypothesis, and continuity of the fibres is something a physical
competitor can actually supply, whereas the summability form would have to be re-derived at every
call site.

## Interval and regime

Every dimension `d`, every `u`, every `k`, `η`, `z`, `v`. All three maps are Bochner integrals and
therefore carry the junk value `0` where their integrand is not integrable; **nothing in this
module asserts convergence**. Integrability is supplied by
`LandauDamping/Physical/MomentIntegrability.lean` and the two inversion identities by
`LandauDamping/Physical/Inversion.lean`. `hasSum_boxCoeff_fourierMode` is the one statement with
analytic hypotheses: `u` continuous and `2π`-periodic with absolutely summable box coefficients.

## Downstream users

`LandauDamping/Physical/Inversion.lean` (both composites of the analysis and synthesis maps),
`LandauDamping/Physical/Field.lean` (the torus convolution's coefficients),
`LandauDamping/Physical/VelocityIntegral.lean` (the characteristic-line identity), and the
competitor class and equation layers of `_formalization/r10_physical_uniqueness.blueprint.md`.

## Compatibility notes

- `boxCoeff` integrates over `CylinderFourier.Internal.TorusBox.sourceBox d`, and
  `∫ x in sourceBox d, ·` is *definitionally* `∫ x, · ∂(boxMeasure d)`; the proof of
  `boxCoeff_eq_mFourierCoeff` exhibits that `rfl` bridge, which every later file reuses rather than
  re-deriving.
- The velocity half is `Limit.velocityAnalysis` from
  `LandauDamping/Physical/VelocityInversion.lean` — the *unnormalized* transform, which is exactly
  the integrand shape of the landed `Limit.integral_velocitySynthesis_mul_conjMode`. Do not
  substitute Mathlib's `𝓕`: the two differ by a dilation and a `(2π)^d`, and the bridge is already
  landed in `PhysicalPDE/Inversion.lean`.
- The torus representative in `boxCoeff_eq_mFourierCoeff` is universally quantified rather than
  constructed, so the lemma is usable both with the descent produced by
  `Limit.exists_continuous_torusDescent` and with an explicitly given representative (which is how
  `Limit.boxCoeff_fourierMode` uses it, at `U = (2π)^{-d/2}·mFourier l`).

## Deferred tasks

- `DEC-2` — narrowed, not closed, by `boxCoeff_eq_mFourierCoeff`. That entry recorded the
  pointwise-box/`mFourierCoeff` pairing as deliberately unbridged; this module supplies the bridge
  for that pairing. The pairings the entry still names remain open.
- `PROM-R10-phys-hkell` and `PROM-R10-torus-descent` — this module sits between the two promotion
  candidates and is itself generic harmonic analysis except for its use of
  `PeriodicSynthesis.fourierMode` and `Limit.profileReconstruction`, both LandauDamping-side
  objects carrying this repository's own normalization. It is **not** filed as a third promotion
  candidate for that reason; if `fourierMode` is ever promoted, this module follows it.
