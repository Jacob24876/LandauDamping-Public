---
module_path: LandauDamping/Physical/TorusDescent.lean
import_path: LandauDamping.Physical.TorusDescent
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - harmonic-analysis
  - fourier-series
  - periodic-box
  - topology
  - physical-side
---

# Descent along `boxToTorus`, and the pointwise Fourier series of a periodic function

## Main definitions

- `coordDilation` — `private`. The coordinate dilation `x ↦ (x i · (2π)⁻¹)ᵢ` of the cover, as a
  `Homeomorph`. It exists only to factor `boxToTorus`; no public statement mentions it.

## Main theorems

- `unitAddCircle_coe_eq_iff` — `private`. Two reals have the same image in `UnitAddCircle` exactly
  when they differ by an integer; the coordinate input to `boxToTorus_eq_iff`.
- `boxToTorus_eq_comp` — `private`. The factorization `boxToTorus = Pi.map (↑·) ∘ coordDilation`,
  the input to `isOpenQuotientMap_boxToTorus`.
- `boxToTorus_surjective` — every point of the mass-one torus `UnitAddTorus (Fin d)` is the image
  of a point of the `2π`-periodic Euclidean cover `Geometry.X d`.
- `boxToTorus_eq_iff` — the fibres of `boxToTorus` **are** the `2π`-lattice orbits:
  `boxToTorus x = boxToTorus y ↔ ∃ m : LatticeVec d, y = x + PeriodicBox.twoPiShift m`. The `←`
  direction is `AnalysisBase`'s `boxToTorus_add_twoPiShift`; the `→` direction is the new content
  and the one the descent spends.
- `continuous_boxToTorus` — continuity of the quotient. `AnalysisBase` records only
  `measurable_boxToTorus`, which is what its measure bridge needs.
- `isOpenQuotientMap_boxToTorus` — `boxToTorus` is an **open quotient map**: it factors as the
  coordinate dilation (a homeomorphism, `Homeomorph.piCongrRight` of `Homeomorph.mulRight₀`)
  followed by the coordinatewise group quotient `ℝ → ℝ/ℤ`, which is `QuotientAddGroup`-open in
  each slot.
- `isQuotientMap_boxToTorus` — the consequence actually consumed: `UnitAddTorus (Fin d)` carries
  exactly the quotient topology of the cover, so `Topology.IsQuotientMap.continuous_iff` turns
  continuity of a descended function into continuity of its pullback.
- `exists_continuous_torusDescent` — **the descent.** A continuous `PeriodicBox.PeriodicX2pi`
  function `u : X d → ℂ` is `U ∘ boxToTorus` for a *continuous* `U` on the torus. The witness is
  `u` at a chosen preimage; the two set-level facts above are what make the choice harmless, and
  the quotient-map fact is what makes it continuous.
- `hasSum_fourierMode_series_of_periodic` — **the payload.** For a continuous torus
  representative `U` of `u` with `Summable (UnitAddTorus.mFourierCoeff U)`, at *every* point `z`
  of the cover the series `∑_k mFourierCoeff U k · e^{i⟪k,z⟫}` has sum `u z`. This is Mathlib's
  `UnitAddTorus.hasSum_mFourier_series_apply_of_summable`, transported through
  `CylinderFourier.Internal.TorusBox.mFourier_boxToTorus`.
- `hasSum_fourierMode_series_of_periodic'` — the same expansion written against this repository's
  mode family `PeriodicSynthesis.fourierMode`, i.e. with the compensating factor
  `(fourierModeNormalization d)⁻¹ = (2π)^{d/2}` in front of each coefficient. This is the form the
  R10 Layer B position half consumes.

## Mathematical role

The physical-uniqueness packet meets a competitor as a *function* on the `2π`-periodic Euclidean
cover and must expand it in the repo's own mode family. Mathlib supplies exactly one pointwise
Fourier expansion in several variables — `UnitAddTorus.hasSum_mFourier_series_apply_of_summable` —
and it lives on the mass-one torus, against a continuous-map argument. Nothing in the repository
previously connected the two: `AnalysisBase`'s `Internal/TorusBox` carries the *measure*-theoretic
bridge (`map_boxToTorus_boxMeasure`, `mFourierCoeff_eq_boxFourierCoeff`) but records only
measurability of `boxToTorus`, which cannot produce a continuous torus representative of a
continuous periodic function. This module supplies the missing topological half — surjectivity,
the fibre description, and the open-quotient-map property — and then spends it twice: once to
descend `u`, once to pull Mathlib's series back to the cover.

**The normalization is proved, not assumed.** `PeriodicSynthesis.fourierMode k z` carries the
prefactor `fourierModeNormalization d = (2π)^{-d/2}`, and `hasSum_fourierMode_series_of_periodic'`
writes each term as `(fourierModeNormalization d)⁻¹ · mFourierCoeff U k · fourierMode k z`. The
two constants cancel **exactly** — the proof is `fourierMode_def`, `mixedIntRealDot_def` and
`field_simp` with `fourierModeNormalization d ≠ 0`, with no compensating factor inserted anywhere.
R10 blueprint risk R3 is that a stray `(2π)` here would still typecheck; it is discharged by the
cancellation being a one-step field computation rather than a hand-balanced constant.

## Interval and regime

Every dimension `d` (including `d = 0`), every continuous `2π`-periodic `u : X d → ℂ`, every
continuous torus representative `U` of it, and every point `z : X d`. Summability of
`UnitAddTorus.mFourierCoeff U` is a hypothesis of both series statements — nothing here asserts
convergence, and the caller supplies it. The exponential is written in the source convention
`e^{i⟪k,z⟫}` (period `2π` in each coordinate), with **no** `2π` in the exponent; see
`LandauDamping/Base/FieldTrace/Field.lean`'s "The normalization convention, pinned".

## Downstream users

R10 Layer B, item 19.9's position half (`_formalization/r10_physical_uniqueness.blueprint.md`),
which needs the pointwise expansion of a physical competitor in `PeriodicSynthesis.fourierMode`.
`LandauDamping/Physical/Analysis.lean`'s `boxCoeff_eq_mFourierCoeff` is the *coefficient*-side
companion of `hasSum_fourierMode_series_of_periodic'`: that lemma identifies the box coefficient
with `(2π)^{d/2} · mFourierCoeff`, this one says the resulting series reconstructs the function.

## Compatibility notes

- The periodicity notion is `PeriodicBox.PeriodicX2pi`, the repo's standing one. No second
  periodicity notion is introduced.
- `IsQuotientMap` is `Topology.IsQuotientMap` in this Mathlib and must be written qualified;
  `IsOpenQuotientMap` is not namespaced. This cost one scaffold repair.
- `hasSum_fourierMode_series_of_periodic` and `hasSum_fourierMode_series_of_periodic'` take the
  torus representative `U` together with its continuity `hUc` and the pullback identity `hU` as
  hypotheses, rather than re-deriving them: the caller gets all three from
  `exists_continuous_torusDescent` in one `obtain`. Consequently neither series statement repeats
  `Continuous u` or `PeriodicX2pi u` — both are consequences of `hUc`/`hU`, so carrying them would
  be dead weight and would trip the unused-variable linter.
- `Geometry.X d` is the **sup**-normed Pi type `Fin d → ℝ`, so its topology is the product
  topology and `IsOpenQuotientMap.piMap` applies coordinatewise with no norm bookkeeping.

## Deferred tasks

- **Promotion to `AnalysisBase` (register entry owed, alongside `PROM-R10-phys-hkell`).** This
  whole module is a promotion candidate to `AnalysisBase`. It is
  generic harmonic analysis: no Vlasov equation, no field, no profile class, no Landau-damping
  object appears in any statement, and its only non-Mathlib inputs are
  `AnalysisBase.HarmonicAnalysis.Cylinder.Internal.TorusBox` and the mode family in
  `LandauDamping/Base/FieldTrace/Field.lean`. It is deliberately **not** promoted in this packet:
  the topological half (`boxToTorus_surjective` … `isQuotientMap_boxToTorus`,
  `exists_continuous_torusDescent`) belongs beside `Internal/TorusBox` verbatim, but the two
  series statements are stated against `PeriodicSynthesis.fourierMode`, which is a
  `LandauDamping`-side object, so the promotion is a split rather than a move and is scheduled
  once R10 Layer B has fixed which form it actually spends.
