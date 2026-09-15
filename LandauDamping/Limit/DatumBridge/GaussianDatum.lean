import LandauDamping.Limit.DatumBridge.SchwartzVelocity
import LandauDamping.Limit.DatumBridge.Datum
import LandauDamping.Limit.EquilibriumBridge.GaussianSchwartz
import LandauDamping.Limit.EquilibriumBridge.PhysicalDatum
import LandauDamping.Physical.EquilibriumDilation

/-!
# The datum bridge — a **nondegenerate** physical initial datum

`Limit.physicalInitialDatum_zero` inhabits `Limit.PhysicalInitialDatum` at `h_in = 0`, which is
exactly the strength of the landed `Limit.initialClass_zero`: it shows the structure is not empty
and nothing more. This module supplies the datum-side twin of `Limit.equilibriumClass_gaussian`:
a **nonzero** perturbation meeting every field, at every weight order `r ≥ 2d+2`, every radius
`λ ≥ 0` and every exponent `s ≤ 1`.

## The witness, and why it is this one

    h_in (x, v) := 𝒟⁻¹(c · G)(v) ,

the inverse velocity dilation (`Limit.velocityDilateInv`) of the repository's own scaled Gaussian
Schwartz witness `Limit.physicalGaussianWitness d c`. Two landed identities do all the work:

* `Limit.physCompetitorFamily_schwartz` sends a velocity-only profile to
  `Limit.analyticMomentFamilyOfSchwartz` of its **dilate**, and
  `Limit.velocityDilate_velocityDilateInv` undoes the dilation — so the datum's coefficient family
  is `Limit.analyticMomentFamilyOfSchwartz (physicalGaussianWitness d c)`, which
  `Limit.analyticMomentFamilyOfSchwartz_physicalGaussianWitness` identifies with
  `Limit.scaledGaussianMomentFamily d c`;
* every bound already proved for that family therefore applies with no re-derivation, in
  particular `Limit.integrable_analyticWeight_sq_gaussianMomentFamily` at the analytic weight
  `e^{λ₀‖ξ‖}`, which dominates the datum's Sobolev–Gevrey weight at the zero mode
  (`Limit.sobolevGevreyWeight_zeroMode_le_exp`, the one estimate this module proves).

The smoothness field is `Limit.memPhysSchwartz_velocityProfile`, and periodicity is free because
the datum does not depend on the position.

## What the witness is and is not

It is **spatially homogeneous**, so it exhibits `Limit.PhysicalInitialDatum` at a nonzero datum and
settles non-vacuity; it is not a witness for anything that needs a nonzero lattice mode, and its
velocity integral is nonzero, so it does not meet `thm:MV`'s separate mean-zero conjunct. Both are
recorded on `MATH-R10-datum-physical-nondegenerate`.

## Regime

Every `d`, every `c`, every `r ≥ 2d+2`, `λ ≥ 0`, `s ≤ 1`. No time, no horizon, no smallness.

## Source

`cleanLD.tex` `thm:MV` (`:124-126`) — the non-vacuity of its datum hypothesis. Helpers
throughout; no source label.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open PeriodicSynthesis

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The weight comparison at the zero mode -/

/-- **The Sobolev–Gevrey weight at the zero mode is dominated by an analytic weight.**

    ⟨ξ⟩^{r}·e^{λ⟨ξ⟩^{s}} ≤ e^{λ}·e^{(r+λ)‖ξ‖}   (0 ≤ r, 0 ≤ λ, s ≤ 1).

The Sobolev factor is `exp(r·log⟨ξ⟩) ≤ exp(r·(⟨ξ⟩−1)) ≤ exp(r‖ξ‖)` and the Gevrey factor is
`exp(λ⟨ξ⟩^{s}) ≤ exp(λ⟨ξ⟩) ≤ e^{λ}exp(λ‖ξ‖)`; both use `⟨ξ⟩ ≤ 1 + ‖ξ‖` and `1 ≤ ⟨ξ⟩`.

Regime: every `d`, every `ξ`. -/
theorem sobolevGevreyWeight_zeroMode_le_exp {r lam s : ℝ} (hr : 0 ≤ r) (hlam : 0 ≤ lam)
    (hs : s ≤ 1) (ξ : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight r lam s (0 : LatticeVec d) ξ
      ≤ Real.exp lam * Real.exp ((r + lam) * ‖ξ‖) := by
  have hjpos : (0 : ℝ) < jbr ξ := jbr_pos ξ
  have hone : (1 : ℝ) ≤ jbr ξ := by
    have h := one_le_mixedBracket_of_nonneg (0 : LatticeVec d) ξ
    rwa [Background.mixedBracket_zero_eq_jbr] at h
  have hupper : jbr ξ ≤ 1 + ‖ξ‖ := jbr_le_one_add_norm ξ
  -- the Sobolev factor
  have hsob : jbr ξ ^ r ≤ Real.exp (r * ‖ξ‖) := by
    rw [Real.rpow_def_of_pos hjpos]
    refine Real.exp_le_exp.mpr ?_
    have hlog : Real.log (jbr ξ) ≤ ‖ξ‖ := by
      have h1 : Real.log (jbr ξ) ≤ jbr ξ - 1 := Real.log_le_sub_one_of_pos hjpos
      linarith
    calc Real.log (jbr ξ) * r ≤ ‖ξ‖ * r := mul_le_mul_of_nonneg_right hlog hr
      _ = r * ‖ξ‖ := mul_comm _ _
  -- the Gevrey factor
  have hgev : Real.exp (lam * jbr ξ ^ s) ≤ Real.exp lam * Real.exp (lam * ‖ξ‖) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hrp : jbr ξ ^ s ≤ jbr ξ := by
      have h := Real.rpow_le_rpow_of_exponent_le hone hs
      rwa [Real.rpow_one] at h
    calc lam * jbr ξ ^ s ≤ lam * (1 + ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (le_trans hrp hupper) hlam
      _ = lam + lam * ‖ξ‖ := by ring
  rw [sobolevGevreyWeight, Background.mixedBracket_zero_eq_jbr]
  calc jbr ξ ^ r * Real.exp (lam * jbr ξ ^ s)
      ≤ Real.exp (r * ‖ξ‖) * (Real.exp lam * Real.exp (lam * ‖ξ‖)) := by
        refine mul_le_mul hsob hgev (Real.exp_pos _).le (Real.exp_nonneg _)
    _ = Real.exp lam * Real.exp ((r + lam) * ‖ξ‖) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        ring_nf

/-! ## The witness -/

/-- The nondegenerate physical datum: the inverse velocity dilation of the repository's scaled
Gaussian Schwartz witness, read as a perturbation constant in the position. -/
def gaussianPhysDatum (d : ℕ) (c : ℝ) : X d → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun _ v => velocityDilateInv (physicalGaussianWitness d c) v

/-- **The witness's coefficient family is the landed scaled Gaussian family.** -/
theorem physCompetitorFamily_gaussianPhysDatum (c : ℝ) :
    physCompetitorFamily (gaussianPhysDatum d c) = scaledGaussianMomentFamily d c := by
  have hrw : physCompetitorFamily (gaussianPhysDatum d c)
      = physCompetitorFamily (fun _ : X d => fun v : EuclideanSpace ℝ (Fin d) =>
          velocityDilateInv (physicalGaussianWitness d c) v) := rfl
  rw [hrw, physCompetitorFamily_schwartz, velocityDilate_velocityDilateInv,
    analyticMomentFamilyOfSchwartz_physicalGaussianWitness]

/-- The datum's budget: its own zero-mode moment sum. -/
def gaussianPhysBudget (d : ℕ) (r lam s c : ℝ) (N : ℕ) : ℝ :=
  physicalDatumModeSum N r lam s (gaussianPhysDatum d c) 0

/-- The budget is monotone: the index set grows and every summand is nonnegative. -/
theorem gaussianPhysBudget_mono (d : ℕ) (r lam s c : ℝ) :
    Monotone (gaussianPhysBudget d r lam s c) := by
  intro N N' hNN
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Real.sqrt_nonneg _)
  intro α hα
  rw [mem_multiIndexLeDeg] at hα ⊢
  omega

/-- Continuity of every Gaussian moment fibre, from the landed analytic datum. -/
theorem continuous_gaussianMomentFamily_fibre (α : Fin d → ℕ) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin d) => gaussianMomentFamily d α 0 ξ :=
  (analyticMomentDatum_gaussian (d := d) 1 (le_refl (0 : ℝ))).continuousMoment α

/-- **The weighted `L²` finiteness of the witness**, at every weight order, radius and exponent:
the Gaussian's analytic decay dominates the Sobolev–Gevrey weight at the zero mode, and every
nonzero mode vanishes. -/
theorem integrable_weightSq_gaussianPhysDatum {r lam s : ℝ} (hr : 0 ≤ r) (hlam : 0 ≤ lam)
    (hs : s ≤ 1) (c : ℝ) (α : Fin d → ℕ) (k : LatticeVec d) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight r lam s k ξ
        * ‖physCompetitorFamily (gaussianPhysDatum d c) α k ξ‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  rw [physCompetitorFamily_gaussianPhysDatum]
  by_cases hk : k = 0
  · subst hk
    have hrl : (0 : ℝ) ≤ r + lam := by linarith
    have hdom := integrable_analyticWeight_sq_gaussianMomentFamily (d := d) hrl α
    have hmajor : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (Real.exp lam * |c|) ^ 2
          * (Real.exp ((r + lam) * ‖ξ‖) * ‖gaussianMomentFamily d α 0 ξ‖) ^ 2)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := hdom.const_mul _
    have hfamcont : Continuous fun ξ : EuclideanSpace ℝ (Fin d) =>
        scaledGaussianMomentFamily d c α 0 ξ := by
      have hrw : (fun ξ : EuclideanSpace ℝ (Fin d) => scaledGaussianMomentFamily d c α 0 ξ)
          = fun ξ : EuclideanSpace ℝ (Fin d) => (c : ℂ) * gaussianMomentFamily d α 0 ξ := by
        funext ξ
        rw [scaledGaussianMomentFamily_apply]
      rw [hrw]
      exact continuous_const.mul (continuous_gaussianMomentFamily_fibre α)
    have hcont : Continuous fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight r lam s (0 : LatticeVec d) ξ
          * ‖scaledGaussianMomentFamily d c α 0 ξ‖) ^ 2 :=
      ((continuous_sobolevGevreyWeight r lam s (0 : LatticeVec d)).mul hfamcont.norm).pow 2
    refine hmajor.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hw := sobolevGevreyWeight_zeroMode_le_exp (d := d) hr hlam hs ξ
    have hnorm : ‖scaledGaussianMomentFamily d c α 0 ξ‖
        = |c| * ‖gaussianMomentFamily d α 0 ξ‖ := by
      rw [scaledGaussianMomentFamily_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have h0 : (0 : ℝ) ≤ sobolevGevreyWeight r lam s (0 : LatticeVec d) ξ :=
      sobolevGevreyWeight_nonneg _ _ _ _ _
    have hg0 : (0 : ℝ) ≤ ‖gaussianMomentFamily d α 0 ξ‖ := norm_nonneg _
    have habs : (0 : ℝ) ≤ |c| * ‖gaussianMomentFamily d α 0 ξ‖ :=
      mul_nonneg (abs_nonneg c) (norm_nonneg _)
    have hstep : sobolevGevreyWeight r lam s (0 : LatticeVec d) ξ
          * (|c| * ‖gaussianMomentFamily d α 0 ξ‖)
        ≤ (Real.exp lam * |c|)
          * (Real.exp ((r + lam) * ‖ξ‖) * ‖gaussianMomentFamily d α 0 ξ‖) :=
      calc sobolevGevreyWeight r lam s (0 : LatticeVec d) ξ
              * (|c| * ‖gaussianMomentFamily d α 0 ξ‖)
          ≤ (Real.exp lam * Real.exp ((r + lam) * ‖ξ‖))
              * (|c| * ‖gaussianMomentFamily d α 0 ξ‖) :=
            mul_le_mul_of_nonneg_right hw habs
        _ = (Real.exp lam * |c|)
              * (Real.exp ((r + lam) * ‖ξ‖) * ‖gaussianMomentFamily d α 0 ξ‖) := by ring
    calc (sobolevGevreyWeight r lam s (0 : LatticeVec d) ξ
            * (|c| * ‖gaussianMomentFamily d α 0 ξ‖)) ^ 2
        ≤ ((Real.exp lam * |c|)
            * (Real.exp ((r + lam) * ‖ξ‖) * ‖gaussianMomentFamily d α 0 ξ‖)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hstep 2
      _ = (Real.exp lam * |c|) ^ 2
            * (Real.exp ((r + lam) * ‖ξ‖) * ‖gaussianMomentFamily d α 0 ξ‖) ^ 2 := by ring
  · have hzero : ∀ ξ : EuclideanSpace ℝ (Fin d),
        (sobolevGevreyWeight r lam s k ξ * ‖scaledGaussianMomentFamily d c α k ξ‖) ^ 2 = 0 := by
      intro ξ
      rw [scaledGaussianMomentFamily_apply, gaussianMomentFamily_of_ne α hk ξ]
      simp
    have hfun : (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight r lam s k ξ * ‖scaledGaussianMomentFamily d c α k ξ‖) ^ 2)
        = fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℝ) := funext hzero
    rw [hfun]
    exact integrable_zero _ _ _

/-- **The mode sum of the witness is attained at the zero mode**, because every other mode
vanishes. -/
theorem physicalDatumModeSum_gaussianPhysDatum_le (r lam s c : ℝ) (N : ℕ) (k : LatticeVec d) :
    physicalDatumModeSum N r lam s (gaussianPhysDatum d c) k
      ≤ gaussianPhysBudget d r lam s c N := by
  classical
  by_cases hk : k = 0
  · subst hk
    exact le_of_eq rfl
  · have hzero : physicalDatumModeSum N r lam s (gaussianPhysDatum d c) k = 0 := by
      rw [physicalDatumModeSum]
      refine Finset.sum_eq_zero fun α _ => ?_
      have hfun : (fun ξ : EuclideanSpace ℝ (Fin d) =>
          (sobolevGevreyWeight r lam s k ξ
            * ‖physCompetitorFamily (gaussianPhysDatum d c) α k ξ‖) ^ 2)
          = fun _ => (0 : ℝ) := by
        funext ξ
        rw [physCompetitorFamily_gaussianPhysDatum, scaledGaussianMomentFamily_apply,
          gaussianMomentFamily_of_ne α hk ξ]
        simp
      rw [hfun]
      simp
    rw [hzero]
    exact physicalDatumModeSum_nonneg N r lam s (gaussianPhysDatum d c) 0

/-- **The datum hypothesis at a nonzero perturbation** — `MATH-R10-datum-physical-nondegenerate`'s
witness.

Faithfulness: exact (an inhabitation statement; no source label). -/
theorem physicalInitialDatum_gaussian {r lam s : ℝ} (hr : 2 * (d : ℝ) + 2 ≤ r) (hlam : 0 ≤ lam)
    (hs : s ≤ 1) (c : ℝ) :
    PhysicalInitialDatum r lam s (gaussianPhysBudget d r lam s c) (gaussianPhysDatum d c) where
  hr := hr
  hlam := hlam
  hs := hs
  hclass := memPhysSchwartz_velocityProfile (velocityDilateInv (physicalGaussianWitness d c))
  hper := fun _ _ _ => rfl
  hL2 := by
    have hr0 : (0 : ℝ) ≤ r := by
      have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      linarith
    exact fun α k => integrable_weightSq_gaussianPhysDatum hr0 hlam hs c α k
  hsum := fun N k => physicalDatumModeSum_gaussianPhysDatum_le r lam s c N k
  hmono := gaussianPhysBudget_mono d r lam s c

/-- **The witness is nonzero**: its coefficient family does not vanish at the zero mode and the
zero frequency, for every nonzero scale.

This is what distinguishes it from `Limit.physicalInitialDatum_zero`, and it is what makes the
datum bridge's classes non-vacuous. -/
theorem physCompetitorFamily_gaussianPhysDatum_ne_zero {c : ℝ} (hc : c ≠ 0) :
    physCompetitorFamily (gaussianPhysDatum d c) 0 (0 : LatticeVec d) ≠ 0 := by
  rw [physCompetitorFamily_gaussianPhysDatum]
  intro hcon
  have hcC : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
  refine gaussianMomentFamily_zero_zero_ne_zero (d := d) ?_
  funext ξ
  have h : ((c : ℝ) : ℂ) * gaussianMomentFamily d 0 (0 : LatticeVec d) ξ = 0 := by
    have hx := congrFun hcon ξ
    simpa [scaledGaussianMomentFamily_apply] using hx
  rcases mul_eq_zero.mp h with h1 | h2
  · exact absurd h1 hcC
  · simpa using h2

/-- **The vacuity risk on the datum bridge, closed.** There is a physical perturbation
satisfying `Limit.PhysicalInitialDatum` whose coefficient family's zeroth moment is **not** the
zero fibre, at every admissible weight order, radius and exponent.

This is the datum-side twin of `Limit.exists_nondegenerate_analyticMomentDatum`, and with it
`Limit.momentData_of_physical`, `Limit.gevData_of_physical` and
`Limit.initialClassAt_datumRadius_of_physical` are known to be reached at a nonzero datum rather
than only at `h_in = 0`.

Faithfulness: exact (an inhabitation statement; no source label). -/
theorem exists_nondegenerate_physicalInitialDatum {r lam s : ℝ} (hr : 2 * (d : ℝ) + 2 ≤ r)
    (hlam : 0 ≤ lam) (hs : s ≤ 1) :
    ∃ (Ein : ℕ → ℝ) (h_in : X d → EuclideanSpace ℝ (Fin d) → ℂ),
      PhysicalInitialDatum r lam s Ein h_in
        ∧ physCompetitorFamily h_in 0 (0 : LatticeVec d) ≠ 0 :=
  ⟨gaussianPhysBudget d r lam s 1, gaussianPhysDatum d 1,
    physicalInitialDatum_gaussian hr hlam hs 1,
    physCompetitorFamily_gaussianPhysDatum_ne_zero one_ne_zero⟩

end

end Limit

end LandauDamping
