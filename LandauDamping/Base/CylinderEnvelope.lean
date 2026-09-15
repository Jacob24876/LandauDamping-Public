import Mathlib
import LandauDamping.Base.TorusLineDeriv.Engine
import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.CoeffIntegral
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Coefficient

/-!
# `L²` membership on the cylinder from a velocity envelope

The cylinder `CylinderFourier.Cylinder d n = UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin n)`
carries `cylinderMeasure d n = torusMeasure d ⊗ volume`, whose **position factor has mass one**
(`CylinderFourier.torusMeasure_univ`). One consequence is the whole of this module: a function on
the cylinder dominated by a function of the *velocity alone* inherits that majorant's `L²` norm
exactly, with no factor and no loss.

## Why this is a module and not three lines at a use site

`MemLp _ 2 (cylinderMeasure d n)` was, before this file, proved nowhere in either repository from a
bound — grepped, and the hits were prose only. The three theorems here are the shortest route from
"my representative is dominated by a Schwartz-like function of `v`" to an honest element of
`CylinderL2 d n`, and they are consumed by the `𝒟ₜ` synthesis of
`Gevrey/Nonlinear/DtWitness.lean`. The last two transport the same envelope to the *torus fibre*,
which is where the `L¹`-in-velocity data that the coefficient identities of P08 slice 7 spend comes
from.

## The finiteness is in conclusion position, deliberately

`memLp_two_of_velocity_envelope` concludes a **conjunction**: the `MemLp` *and* the norm
comparison. The comparison alone is satisfiable with both sides `⊤`, so it certifies nothing on its
own; likewise `integrable_mFourierCoeff_torusSlice_of_envelope` pairs the `Integrable` with its
`L¹` bound rather than stating the bound between two possibly-junk reals. This is the
`toReal ⊤ = 0` family, which this repository has met six times.

## Layer

Nothing here mentions a field, a density, a solution or a Gevrey radius: it is `L²` membership on
a product measure whose first factor is a probability measure, plus the mass-one Fourier
coefficient bound. Promotion candidate for `AnalysisBase/HarmonicAnalysis/Cylinder/`, beside
`Plancherel/CoeffIntegral.lean`; tracked by `PROM-P08-base`.
-/

open MeasureTheory
open scoped ENNReal CylinderFourier

namespace CylinderFourier

noncomputable section

variable {d n : ℕ}

/-! ## The velocity marginal of `cylinderMeasure` is Lebesgue -/

/-- **The position factor has mass one, so a velocity-only integrand does not see it.**
`∫⁻ p, g p.2 ∂(cylinderMeasure d n) = ∫⁻ v, g v ∂volume`, with no constant.

Regime: every `(d, n)` and every a.e.-measurable `g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞`. Stated in
`ℝ≥0∞`, so `⊤ = ⊤` is a legitimate instance and no finiteness is assumed. -/
theorem lintegral_cylinderMeasure_comp_snd {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hg : AEMeasurable g (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∫⁻ p, g p.2 ∂(cylinderMeasure d n)
      = ∫⁻ v, g v ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hmp : MeasurePreserving (Prod.snd : Cylinder d n → EuclideanSpace ℝ (Fin n))
      (cylinderMeasure d n) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [cylinderMeasure_eq_prod]
    exact measurePreserving_snd
  have hmap : Measure.map (Prod.snd : Cylinder d n → EuclideanSpace ℝ (Fin n))
      (cylinderMeasure d n) = (volume : Measure (EuclideanSpace ℝ (Fin n))) := hmp.map_eq
  have hg' : AEMeasurable g
      (Measure.map (Prod.snd : Cylinder d n → EuclideanSpace ℝ (Fin n))
        (cylinderMeasure d n)) := by rw [hmap]; exact hg
  calc ∫⁻ p, g p.2 ∂(cylinderMeasure d n)
      = ∫⁻ v, g v ∂(Measure.map (Prod.snd : Cylinder d n → EuclideanSpace ℝ (Fin n))
          (cylinderMeasure d n)) := (lintegral_map' hg' measurable_snd.aemeasurable).symm
    _ = ∫⁻ v, g v ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by rw [hmap]

/-- **The `L²` norm of a velocity-only function is the same on the cylinder as on the velocity
space.** This is `lintegral_cylinderMeasure_comp_snd` at `g = ‖Φ ·‖ₑ ^ 2`.

Regime: every `(d, n)`, every a.e.-strongly-measurable real `Φ`. An `ℝ≥0∞` identity: both sides may
be `⊤`. -/
theorem eLpNorm_comp_snd {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : AEStronglyMeasurable Φ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    eLpNorm (fun p : Cylinder d n => Φ p.2) 2 (cylinderMeasure d n)
      = eLpNorm Φ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have htop : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne htop,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hne htop]
  congr 1
  exact lintegral_cylinderMeasure_comp_snd
    (g := fun v => ‖Φ v‖ₑ ^ (2 : ℝ≥0∞).toReal) (hΦ.enorm.pow_const _)

/-! ## `L²` membership from a velocity envelope -/

/-- **`L²` on the cylinder from an `L²` envelope in the velocity alone.**

If `‖F p‖ ≤ Φ p.2` pointwise and `Φ ∈ L²(volume)`, then `F ∈ L²(cylinderMeasure d n)` and its norm
is at most `Φ`'s — **no constant**, because the position factor is a probability measure.

**The conjunction is not decoration.** The norm comparison alone is satisfiable with `eLpNorm F`
and `eLpNorm Φ` both `⊤`, i.e. with `F` outside the space; the `MemLp` conjunct is what makes the
comparison mean something. `Φ` is bound before `p`, so the envelope is uniform in the position
variable by construction.

Regime: every `(d, n)`; `F` complex-valued and a.e.-strongly measurable on the cylinder, `Φ` real
and in `L²` of Lebesgue measure on the velocity space, the bound holding at **every** point. -/
theorem memLp_two_of_velocity_envelope {F : Cylinder d n → ℂ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : AEStronglyMeasurable F (cylinderMeasure d n))
    (hΦ : MemLp Φ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hb : ∀ p : Cylinder d n, ‖F p‖ ≤ Φ p.2) :
    MemLp F 2 (cylinderMeasure d n)
      ∧ eLpNorm F 2 (cylinderMeasure d n)
          ≤ eLpNorm Φ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hmaj : eLpNorm F 2 (cylinderMeasure d n)
      ≤ eLpNorm (fun p : Cylinder d n => Φ p.2) 2 (cylinderMeasure d n) :=
    eLpNorm_mono_ae_real (Filter.Eventually.of_forall hb)
  have hsnd : eLpNorm (fun p : Cylinder d n => Φ p.2) 2 (cylinderMeasure d n)
      = eLpNorm Φ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := eLpNorm_comp_snd hΦ.1
  have hle : eLpNorm F 2 (cylinderMeasure d n)
      ≤ eLpNorm Φ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := hsnd ▸ hmaj
  exact ⟨⟨hF, lt_of_le_of_lt hle hΦ.2⟩, hle⟩

/-! ## The envelope descends to the torus fibre -/

/-- **A cylinder-wide envelope bounds every torus Fourier coefficient of almost every slice.**

`‖ĥ_k(v)‖ ≤ Φ v` for a.e. `v` and **every** mode `k` — the mode-uniformity being free, since `Φ`
does not depend on `k`. The mass-one normalization of `torusMeasure` is what makes the constant `1`
(`norm_mFourierCoeff_le`).

`∀ᵐ v` is forced, not chosen: `F` is an `L²` class, `Lp.coeFn F` is an arbitrary member of it, and
the hypothesis is itself only a.e. on the cylinder.

Regime: every `(d, n)`, every `k`; `Φ` real-valued, no integrability assumed here. -/
theorem norm_mFourierCoeff_le_of_ae_bound {F : CylinderL2 d n}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : ∀ᵐ p ∂(cylinderMeasure d n), ‖(F : Cylinder d n → ℂ) p‖ ≤ Φ p.2)
    (k : Fin d → ℤ) :
    ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖UnitAddTorus.mFourierCoeff
        (fun x : UnitAddTorus (Fin d) => (F : Cylinder d n → ℂ) (x, v)) k‖ ≤ Φ v := by
  filter_upwards [ae_slice_of_ae_cylinderMeasure hb] with v hv
  calc ‖UnitAddTorus.mFourierCoeff
        (fun x : UnitAddTorus (Fin d) => (F : Cylinder d n → ℂ) (x, v)) k‖
      ≤ ∫ x, ‖(F : Cylinder d n → ℂ) (x, v)‖ ∂(torusMeasure d) :=
        norm_mFourierCoeff_le (fun x : UnitAddTorus (Fin d) => (F : Cylinder d n → ℂ) (x, v)) k
    _ ≤ ∫ _x : UnitAddTorus (Fin d), Φ v ∂(torusMeasure d) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const _) hv
    _ = Φ v := by
        rw [integral_const, measureReal_def, torusMeasure_univ, ENNReal.toReal_one, one_smul]

/-- **An `L¹` velocity envelope makes every slice coefficient `L¹` in the velocity, with a
mode-uniform bound.**

This is the hypothesis that `Nonlinear.ProfileSliceRegular.coeff_integrable` and
`coeff_l1_bounded` ask for, derived from a representative bound rather than assumed. **The bound
`∫ Φ` is uniform in the mode by construction** — `Φ` does not depend on `k`, so the `∃ M, ∀ m`
shape those fields demand is met without a supremum.

The `Integrable` conjunct is in conclusion position beside the bound for the usual reason: a
non-integrable `∫ ‖ĥ_k‖` is `0`, so the bound alone would be satisfiable with the object absent.

Regime: every `(d, n)`; `Φ` integrable on the velocity space, the cylinder bound a.e. -/
theorem integrable_mFourierCoeff_torusSlice_of_envelope {F : CylinderL2 d n}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : Integrable Φ (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hb : ∀ᵐ p ∂(cylinderMeasure d n), ‖(F : Cylinder d n → ℂ) p‖ ≤ Φ p.2) :
    ∀ k : Fin d → ℤ,
      Integrable (fun v : EuclideanSpace ℝ (Fin n) => UnitAddTorus.mFourierCoeff
        (fun x : UnitAddTorus (Fin d) => (F : Cylinder d n → ℂ) (x, v)) k)
        (volume : Measure (EuclideanSpace ℝ (Fin n)))
      ∧ (∫ v : EuclideanSpace ℝ (Fin n), ‖UnitAddTorus.mFourierCoeff
          (fun x : UnitAddTorus (Fin d) => (F : Cylinder d n → ℂ) (x, v)) k‖)
          ≤ ∫ v : EuclideanSpace ℝ (Fin n), Φ v := by
  intro k
  have hbk : ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖UnitAddTorus.mFourierCoeff
        (fun x : UnitAddTorus (Fin d) => (F : Cylinder d n → ℂ) (x, v)) k‖ ≤ Φ v :=
    norm_mFourierCoeff_le_of_ae_bound hb k
  refine ⟨Integrable.mono' hΦ (aestronglyMeasurable_mFourierCoeff_torusSlice F k) hbk, ?_⟩
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hΦ hbk

end

end CylinderFourier
