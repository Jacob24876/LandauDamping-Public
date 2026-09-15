---
module_path: LandauDamping/Physical/PlancherelBridge.lean
import_path: LandauDamping.Physical.PlancherelBridge
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - plancherel
  - uniqueness
  - physical-side
---

# The mixed Plancherel bridge: `Limit.physCoeff` **is** `FieldTrace.coeffFieldOf`

## Main theorems

- `exists_continuous_cylinderDescent` — the joint descent: a continuous, fibrewise `2π`-periodic
  function on `Q_d × ℝ^d` is the pullback of a continuous function on the cylinder `𝕋^d × ℝ^d`,
  along the position quotient. The position leg is the landed `isOpenQuotientMap_boxToTorus`,
  the velocity leg the identity.
- `exists_cylinderL2_rep` — the `L²` representative, **produced** from `MemLp` rather than
  assumed: the `L²`-representative gap recorded in `RegularizedVP/ProfileGWP/Surfaces.lean`.
- `fourier_congr_ae` — a one-line adapter restating `VectorFourier.fourierIntegral_congr_ae` at
  `𝓕 = Real.fourierIntegral`. Homogeneity is deliberately *not* restated: `Limit.fourier_const_mul`
  (`Limit/EquilibriumBridge/GaussianSchwartz.lean`) already is that fact in this namespace.
- `physCoeff_dilate_ae_eq_coeffFieldOf` — **the bridge**:
  `ν_d · physCoeff u k (2π·η) = coeffFieldOf F k η`, a.e. in `η` and exactly in `k`.
- `continuous_physCoeff_of_integrable`, `lintegral_comp_smul_euclidean`, `enorm_sq_eq_lintegral`
  — the three small facts the Plancherel computation spends.
- `mixedCoeffSquare_physCoeff` — **the mixed Plancherel identity** for the physical analysis map,
  `∑ₖ ∫_ξ ‖physCoeff u k ξ‖² = (2π)^d ∫ ‖u‖²`, stated with lower Lebesgue integrals of `‖·‖ₑ²` on
  both sides so that no finiteness enters the statement.

## Mathematical role

`AnalysisBase` owns the mixed Fourier isometry `Fcyl` and this repository re-exports its
Parseval identity as `FieldTrace.parseval_mixed`. What was missing was not a theorem about
Fourier analysis but an **identification**: nothing said that the physical layer's own analysis
map is that isometry's coefficient. This module supplies it, which is what converts the size
fields of `Limit.UnregClassOn` from an `L¹` envelope problem into an `L²` one.

**The bridge is a dilation, not a scalar multiple.** `Limit.velocityAnalysis` integrates against
`e^{-i⟪ξ,v⟫}` and Mathlib's Fourier transform against `e^{-2πi⟪v,η⟫}`; they differ by the
frequency dilation `ξ = 2π η` (`Limit.velocityAnalysis_eq_fourier`; `AnalysisBase`'s disclosed
divergence A1). The statement is therefore a precomposition, and it is written at `2π·η` so that
the almost-everywhere quantifier stays on the side where `AnalysisBase` proves it — no null set
has to be transported through the dilation.

**Where the constant comes from.** The position leg `Limit.boxCoeff` is an isometry onto the
lattice `ℓ²` with constant `1`; the whole `(2π)^d` is the unnormalized velocity convention's own
Plancherel constant. Internally the proof passes through the mass-one-torus-against-mass-`(2π)^d`
box factor, which is `AnalysisBase`'s `F0` divergence and cancels.

## Interval and regime

Every `d`; every `u` continuous, fibrewise `2π`-periodic in position, integrable and `L²` on
`Q_d × ℝ^d`. No Vlasov equation, field, or profile class appears.

## Downstream users

The Layer C size fields of `_formalization/r10_physical_uniqueness.blueprint.md`
(items 19.21–19.23).

## Deferred tasks

- `fourier_congr_ae` carries no Landau-damping content and no physical-layer content; if a
  second consumer appears it belongs in `AnalysisBase`.
- No `sorry`, no `admit`, no custom `axiom`.
