---
module_path: LandauDamping/Physical/Inversion.lean
import_path: LandauDamping.Physical.Inversion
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

# The analysis map inverts the synthesis, and conversely

## Main theorems

- `profileReconstruction_physCoeff_at` — **blueprint item 19.9, per fibre**: `𝒮(𝒜 u) z v = u z v`
  with the three *fibrewise* hypotheses asked at the single position `z` and the three frequency
  ones at every velocity frequency. The proof is the two landed inversions in sequence: the
  position series `Limit.hasSum_boxCoeff_fourierMode` turns `Limit.latticeProfile (physCoeff u) z`
  into the velocity analysis map of the fibre `u z`, and
  `Limit.velocitySynthesis_velocityAnalysis` turns that back into `u z`.
  **This is the form the competitor layer actually consumes**: five of the six hypotheses hold at
  every position, but `Integrable (velocitySynthesis (u z))` needs velocity decay and position
  localization at the same `z`, which `Limit.MemPhysHkEll` supplies only almost everywhere
  (`MATH-R10-inversion-everywhere-z`).
- `profileReconstruction_physCoeff` — **blueprint item 19.9 as blueprinted**: the same conclusion
  with all six hypotheses quantified over every position. Statement unchanged since it landed; it
  is now a one-line corollary of the per-fibre form.
- `boxCoeff_fourierMode` — **box orthogonality**: `boxCoeff (fourierMode l ·) k = if k = l then 1
  else 0`. Both normalizations cancel — `Limit.fourierMode` carries `(2π)^{-d/2}` and
  `Limit.boxCoeff` carries its inverse — so this is Mathlib's mass-one orthonormality of
  `UnitAddTorus.mFourier` read through `Limit.boxCoeff_eq_mFourierCoeff`.
- `boxCoeff_const_mul` — a scalar factor of the integrand comes out of `Limit.boxCoeff`
  unconditionally, at the junk value too. This is what turns the interchanged lattice series into
  a series of Kronecker deltas.
- `physCoeff_profileReconstruction` — **blueprint item 19.10**: `𝒜(𝒮 b) = b` at every `(k, η)`, for
  `b` with joint Gevrey decay and velocity-integrable inverted fibres. Three steps: the velocity
  inversion `Limit.velocityAnalysis_velocitySynthesis` fibrewise, the definitional unfolding
  `Limit.physCoeff_apply`, and the position orthogonality above after exchanging the box integral
  with the lattice series.

## Mathematical role

`Limit.physCoeff` reads a mixed coefficient field off a physical function;
`Limit.profileReconstruction` puts one back. This module lands the two composites, which together
say that **no information is lost in either direction** — that the analysis map is injective on the
physical class and the synthesis map is injective on the Gevrey decay class. That pair is exactly
what the register entry `MATH-R9-reconstruction-injectivity` recorded as missing, and **this module
is its discharge**.

`profileReconstruction_physCoeff` is the statement that makes the uniqueness argument *physical*:
once two competitors' coefficient fields agree, it recovers equality of the functions themselves.
`physCoeff_profileReconstruction` is the converse the trigger asks for by name: an explicit
analysis map from a classical solution back to its coefficient field, proved inverse to
`Limit.profileReconstruction`.

**The interchange is the only analytic content of item 19.10.** `Limit.boxCoeff` is a constant times
`∫_{Q_d} u(x) e^{-i⟪k,x⟫} dx`, so exchanging it with `∑'_l` is exchanging one finite-mass integral
with one series, via `MeasureTheory.integral_tsum_of_summable_integral_norm`. The domination is
exact rather than estimated: `‖b l η · fourierMode l x · e^{-i⟪k,x⟫}‖ = ‖b l η‖ ·
fourierModeNormalization d` at **every** `x`, because the position character is unimodular and
`Limit.fourierMode` has constant modulus, so the box integral of the `l`-th termwise norm is
`(2π)^d · ‖b l η‖ · (2π)^{-d/2}` and its summability is the landed Gevrey majorant
`Limit.latticeTermBound` scaled by `(2π)^d` — the same majorant
`Limit.HasMixedGevreyDecay.norm_latticeProfile_le` spends, reused rather than re-derived.

## Interval and regime

Every dimension `d`; every `z`, `v`, `k`, `η`. **No horizon, no time, no equation**: both headline
statements are identities of Fourier transforms, and neither mentions the Vlasov system.
`boxCoeff_fourierMode` and `boxCoeff_const_mul` are unconditional. `profileReconstruction_physCoeff`
carries six analytic hypotheses (continuity, integrability and integrable velocity synthesis of
every fibre; continuity, `2π`-periodicity and absolute coefficient summability of every velocity-
frequency slice); `physCoeff_profileReconstruction` carries joint Gevrey decay plus `hsyn`.

## Downstream users

The competitor layers of `_formalization/r10_physical_uniqueness.blueprint.md`: Layer E discharges
`profileReconstruction_physCoeff_at`'s six hypotheses from `Limit.MemPhysHkEll` — where the
Cauchy–Schwarz budget that discharges them is already being spent — in
`LandauDamping/Physical/CompetitorFibre.lean` (five, at every position) and
`LandauDamping/Physical/CompetitorInversion.lean` (the velocity-synthesis one, almost everywhere),
and spends `physCoeff_profileReconstruction` in
`LandauDamping/Physical/CompetitorInitialData.lean` to identify the constructed solution's
coefficient field at time zero with the competitor's own.

## Compatibility notes

- **The Kronecker delta's orientation is `if k = l`, matching the statement as blueprinted.**
  Mathlib's `UnitAddTorus.orthonormal_mFourier`, read through `orthonormal_iff_ite` at the pair
  `(k, l)`, produces `if k = l then 1 else 0` directly; no reorientation was needed.
- `boxCoeff_fourierMode` uses `Limit.boxCoeff_eq_mFourierCoeff` with an **explicitly given** torus
  representative, `U = (2π)^{-d/2} · UnitAddTorus.mFourier l`, rather than with the descent produced
  by `Limit.exists_continuous_torusDescent`. That is why the landed lemma quantifies its
  representative universally. The pullback identity is `AnalysisBase`'s
  `CylinderFourier.Internal.TorusBox.mFourier_boxToTorus`, and the two
  `fourierModeNormalization` factors cancel through `CylinderFourier.mFourierCoeff_const_mul`.
- `boxCoeff_const_mul` is stated here rather than in `LandauDamping/Physical/Analysis.lean` because
  this is the only consumer; if a second one appears it should move next to `Limit.boxCoeff_def`.
- The finiteness of the box measure is obtained by `refine ⟨_⟩` from
  `CylinderFourier.Internal.TorusBox.boxMeasure_univ` through the `rfl` bridge
  `boxMeasure d = volume.restrict (sourceBox d)`; `volume.restrict (sourceBox d)` carries no
  `IsFiniteMeasure` instance of its own, so the `haveI` is needed at each use site.

## Deferred tasks

- `MATH-R8-velocity-integrability` — **inherited, not re-decided.**
  `physCoeff_profileReconstruction` carries `hsyn : ∀ z, Integrable (velocitySynthesis
  (latticeProfile b z))` as a hypothesis because that integrability does **not** follow from joint
  Gevrey decay: exponential decay in the velocity frequency gives smoothness in `v` and nothing
  else, and decay in `v` is *regularity in the frequency*, which `Limit.HasMixedGevreyDecay` does
  not assert. The landed `Limit.HasMixedGevreyDecay.integral_pullbackReconstruction` carries the
  same hypothesis for the same reason under that entry; this module inherits it rather than
  narrowing or restating it.
- `MATH-R9-reconstruction-injectivity` — **closed by this module.** The entry asked for an explicit
  analysis map from a classical solution back to its coefficient field, proved inverse to
  `Limit.profileReconstruction`; `Limit.physCoeff` is that map and the two theorems above are the
  two inverse identities.
