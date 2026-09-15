import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Realize
import AnalysisBase.HarmonicAnalysis.Cylinder.Weighted.CoeffSq
import LandauDamping.Gevrey.Nonlinear.VelocityWeight

/-!
# `S_ε` exists: the regularized fibre that slice 4 quantifies over

Every statement of slice 4 (`Nonlinear.srcFourierVelocityMul_sepsSymbol_expand`,
`Nonlinear.sepsSymbol_mul_srcFourierVelocityMul`) takes the profile fibre `φ` and the regularized
fibre `ψ` as **separate** arguments, linked by

    hSeps : ∀ ζ, srcFourier ψ ζ = σ_ε(k, ζ) · srcFourier φ ζ.

Nothing in either repository constructed such a `ψ` from a profile, which is the register entry
`MATH-P08-Seps-witness`. This module constructs it.

## Why this is cheap where the `𝒟ₜ` seam is not

`FieldTrace.sepsSymbol ε k ζ = exp(−ε²⟨k,ζ⟩²)` is **bounded by `1`**
(`FieldTrace.sepsSymbol_le_one`), so `CylinderFourier.exists_unique_realizes_of_bound` and
`boundedMultiplier` apply to it directly — unlike to `Nonlinear.dtSymbol`, which is unbounded and
for which only the `tsum_lintegral` form is available. No differentiation appears anywhere below.

## The two things that are easy to get wrong here

1. **The symbol must be the dilated one.** `CylinderFourier.Realizes` is stated in the *undilated*
   frequency and `σ_ε` is a source-normalized symbol, so the `Realizes` instance is at
   `(k, ζ) ↦ σ_ε(k, 2π·ζ)`, not at `σ_ε`. `CylinderFourier.srcRealizes` is the source-normalized
   predicate and `srcRealizes_iff_realizes_dilate` is the disclosure lemma that exists precisely to
   stop this confusion; everything below goes through it.
2. **`Realizes` is a.e.; `hSeps` is pointwise.** `srcRealizes` gives the identity
   `coeffMeasure`-a.e., and `CylinderFourier.coeFn_srcCoeff_eq_srcCoeffIntegral` moves it to
   `srcCoeffIntegral` only a.e. in the frequency. The upgrade to `∀ ζ` is by **continuity**: the
   Fourier integral of an `L¹` function is continuous
   (`VectorFourier.fourierIntegral_continuous`), `σ_ε(k, ·)` is smooth, and two continuous
   functions agreeing a.e. for an open-positive measure agree everywhere
   (`Continuous.ae_eq_iff_eq`). That is why `srcFourier_fiberCoeff_of_srcRealizes` carries an
   integrability hypothesis on **both** fibres: `Integrable (fiberCoeff h k)` makes the right-hand
   side continuous and `Integrable (fiberCoeff Ψ k)` makes the left-hand side continuous. The
   second is a genuine addition to the plan and it is not provable from the construction — `Ψ` is
   only an `L²` class.
-/

open MeasureTheory CylinderFourier FieldTrace
open scoped FourierTransform ENNReal CylinderFourier

namespace LandauDamping.Nonlinear

noncomputable section

variable {d : ℕ}

/-! ## The regularizer as a mixed symbol -/

/-- **D20.** The Gaussian regularizer `σ_ε` as a *source-normalized* mixed symbol on
`CoeffIndex d d`. Source-normalized: the frequency variable is the source's `ζ`, so the
`CylinderFourier.Realizes` statement about it is at the **dilated** symbol
`(k, ζ) ↦ σ_ε(k, 2π·ζ)` — see `srcRealizes_iff_realizes_dilate`. -/
def sepsSrcSymbol (ε : ℝ) : CylinderFourier.MixedSymbol d d :=
  fun p => ((FieldTrace.sepsSymbol ε p.1 p.2 : ℝ) : ℂ)

theorem sepsSrcSymbol_apply (ε : ℝ) (p : CoeffIndex d d) :
    sepsSrcSymbol ε p = ((FieldTrace.sepsSymbol ε p.1 p.2 : ℝ) : ℂ) := rfl

/-- **D21.** The dilated symbol is bounded by `1` at **every** frequency — the hypothesis
`boundedMultiplier` needs, and the reason this construction is available at all. `1` is bound
outside the frequency, trivially: it is a numeral. -/
theorem norm_sepsSrcSymbol_dilate_le_one (ε : ℝ) (p : CoeffIndex d d) :
    ‖sepsSrcSymbol ε (p.1, (2 * Real.pi) • p.2)‖ ≤ 1 := by
  rw [sepsSrcSymbol_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (FieldTrace.sepsSymbol_nonneg ε p.1 _)]
  exact FieldTrace.sepsSymbol_le_one ε p.1 _

/-- **D22.** The dilated symbol is measurable on `coeffMeasure d d`. The lattice factor is
countable, so `CylinderFourier.measurable_weight_uncurry` reduces this to smoothness of
`σ_ε(k, ·)` (`Nonlinear.contDiff_sepsSymbol`) composed with the dilation. -/
theorem aestronglyMeasurable_sepsSrcSymbol_dilate (ε : ℝ) :
    AEStronglyMeasurable
      (fun p : CoeffIndex d d => sepsSrcSymbol ε (p.1, (2 * Real.pi) • p.2))
      (coeffMeasure d d) := by
  refine Measurable.aestronglyMeasurable ?_
  refine Measurable.complex_ofReal ?_
  refine CylinderFourier.measurable_weight_uncurry
    (W := fun (k : Fin d → ℤ) (ζ : EuclideanSpace ℝ (Fin d)) =>
      FieldTrace.sepsSymbol ε k ((2 * Real.pi) • ζ)) ?_
  intro k
  exact (((contDiff_sepsSymbol (n := d) ε k).continuous).comp
    (continuous_const_smul (2 * Real.pi))).measurable

/-! ## The `L²` witness -/

/-- **D23. `S_ε` exists on `L²`, and is unique.** For every profile `h : CylinderL2 d d` there is a
unique `Ψ` whose source-normalized mixed coefficients are `σ_ε` times those of `h`.

The whole content is `CylinderFourier.exists_unique_realizes_of_bound` at the **dilated** symbol,
routed through `srcRealizes_iff_realizes_dilate`. -/
theorem exists_unique_srcRealizes_seps (ε : ℝ) (h : CylinderL2 d d) :
    ∃! Ψ : CylinderL2 d d, CylinderFourier.srcRealizes d d (sepsSrcSymbol ε) h Ψ := by
  obtain ⟨Ψ, hΨ, huniq⟩ := CylinderFourier.exists_unique_realizes_of_bound d d
    (fun p : CoeffIndex d d => sepsSrcSymbol ε (p.1, (2 * Real.pi) • p.2))
    (aestronglyMeasurable_sepsSrcSymbol_dilate ε)
    (Filter.Eventually.of_forall (norm_sepsSrcSymbol_dilate_le_one ε)) h
  refine ⟨Ψ, ?_, ?_⟩
  · change CylinderFourier.srcRealizes d d (sepsSrcSymbol ε) h Ψ
    rw [CylinderFourier.srcRealizes_iff_realizes_dilate]
    exact hΨ
  · intro Ψ' hΨ'
    rw [CylinderFourier.srcRealizes_iff_realizes_dilate] at hΨ'
    exact huniq Ψ' hΨ'

/-- **D24. `S_ε` is a contraction**, `‖Ψ‖ ≤ ‖h‖`, because `σ_ε ≤ 1`. The constant is `1`, bound
outside `h`, `Ψ` and the frequency. -/
theorem norm_le_of_srcRealizes_seps (ε : ℝ) {h Ψ : CylinderL2 d d}
    (hreal : CylinderFourier.srcRealizes d d (sepsSrcSymbol ε) h Ψ) : ‖Ψ‖ ≤ ‖h‖ := by
  rw [CylinderFourier.srcRealizes_iff_realizes_dilate] at hreal
  have h1 := CylinderFourier.norm_le_of_realizes_of_forall
    (norm_sepsSrcSymbol_dilate_le_one ε) hreal
  rwa [one_mul] at h1

/-! ## From a.e. to pointwise: continuity -/

/-- The source's velocity transform of an `L¹` function is continuous: it is Mathlib's `𝓕` read at
the dilated frequency, and `VectorFourier.fourierIntegral_continuous` supplies the rest. -/
theorem continuous_srcFourier {φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : Integrable φ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Continuous (Background.srcFourier φ) := by
  have hft : Continuous (𝓕 φ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hφ
  rw [Background.srcFourier_def]
  exact hft.comp (continuous_const_smul ((2 * Real.pi)⁻¹ : ℝ))

/-- **D25. `hSeps`, discharged.** If `Ψ` realizes `σ_ε` on `h` and both mode-`k` fibres are `L¹`,
then at **every** frequency

    srcFourier (fiberCoeff Ψ k) ζ = σ_ε(k, ζ) · srcFourier (fiberCoeff h k) ζ,

which is exactly the `hSeps` hypothesis of `srcFourierVelocityMul_sepsSymbol_expand` and
`sepsSymbol_mul_srcFourierVelocityMul` at `φ = fiberCoeff h k`, `ψ = fiberCoeff Ψ k`.

The a.e.-to-pointwise upgrade is continuity of both sides, which is why `Integrable
(fiberCoeff Ψ k)` appears: it is **not** provable from the construction, since `Ψ` is only an `L²`
class, so it stays a hypothesis on the caller. -/
theorem srcFourier_fiberCoeff_of_srcRealizes (ε : ℝ) (k : Fin d → ℤ)
    {h Ψ : CylinderL2 d d} (hreal : CylinderFourier.srcRealizes d d (sepsSrcSymbol ε) h Ψ)
    (hh : Integrable (fiberCoeff h k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hΨ : Integrable (fiberCoeff Ψ k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ζ : EuclideanSpace ℝ (Fin d)) :
    Background.srcFourier (fiberCoeff Ψ k) ζ
      = ((FieldTrace.sepsSymbol ε k ζ : ℝ) : ℂ)
        * Background.srcFourier (fiberCoeff h k) ζ := by
  have hslice := CylinderFourier.ae_slice_of_ae_coeffMeasure hreal k
  have haeΨ := CylinderFourier.coeFn_srcCoeff_eq_srcCoeffIntegral d d Ψ k hΨ
  have haeh := CylinderFourier.coeFn_srcCoeff_eq_srcCoeffIntegral d d h k hh
  have hae : (fun ξ : EuclideanSpace ℝ (Fin d) => Background.srcFourier (fiberCoeff Ψ k) ξ)
      =ᵐ[volume] fun ξ : EuclideanSpace ℝ (Fin d) =>
        ((FieldTrace.sepsSymbol ε k ξ : ℝ) : ℂ)
          * Background.srcFourier (fiberCoeff h k) ξ := by
    filter_upwards [hslice, haeΨ, haeh] with ξ h1 h2 h3
    rw [← srcCoeffIntegral_eq_srcFourier_fiberCoeff, ← srcCoeffIntegral_eq_srcFourier_fiberCoeff,
      ← h2, ← h3, h1, sepsSrcSymbol_apply]
  have hcont1 : Continuous fun ξ : EuclideanSpace ℝ (Fin d) =>
      Background.srcFourier (fiberCoeff Ψ k) ξ := continuous_srcFourier hΨ
  have hcont2 : Continuous fun ξ : EuclideanSpace ℝ (Fin d) =>
      ((FieldTrace.sepsSymbol ε k ξ : ℝ) : ℂ)
        * Background.srcFourier (fiberCoeff h k) ξ :=
    (Complex.continuous_ofReal.comp (contDiff_sepsSymbol (n := d) ε k).continuous).mul
      (continuous_srcFourier hh)
  exact congrFun ((hcont1.ae_eq_iff_eq volume hcont2).mp hae) ζ

/-- **D26. The witness, packaged for slice 4.** For every profile `h`, every `ε` and every mode
`k`, there is a `Ψ : CylinderL2 d d` with `‖Ψ‖ ≤ ‖h‖` whose mode-`k` fibre is a legitimate
`ψ` for `srcFourierVelocityMul_sepsSymbol_expand`: **provided** its fibre is `L¹`, the pair
`(fiberCoeff h k, fiberCoeff Ψ k)` satisfies `hSeps` at every frequency.

This is `MATH-P08-Seps-witness` up to that one hypothesis, which the register entry did not
anticipate and which no argument in this module can remove. -/
theorem exists_seps_fibre_pair (ε : ℝ) (h : CylinderL2 d d) (k : Fin d → ℤ)
    (hh : Integrable (fiberCoeff h k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∃ Ψ : CylinderL2 d d, ‖Ψ‖ ≤ ‖h‖ ∧
      CylinderFourier.srcRealizes d d (sepsSrcSymbol ε) h Ψ ∧
      (Integrable (fiberCoeff Ψ k) (volume : Measure (EuclideanSpace ℝ (Fin d))) →
        ∀ ζ : EuclideanSpace ℝ (Fin d),
          Background.srcFourier (fiberCoeff Ψ k) ζ
            = ((FieldTrace.sepsSymbol ε k ζ : ℝ) : ℂ)
              * Background.srcFourier (fiberCoeff h k) ζ) := by
  obtain ⟨Ψ, hΨ, -⟩ := exists_unique_srcRealizes_seps ε h
  exact ⟨Ψ, norm_le_of_srcRealizes_seps ε hΨ, hΨ,
    fun hint ζ => srcFourier_fiberCoeff_of_srcRealizes ε k hΨ hh hint ζ⟩

end

end LandauDamping.Nonlinear
