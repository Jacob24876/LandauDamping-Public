import LandauDamping.Limit.DatumBridge.Classes
import LandauDamping.Physical.CompetitorInversion
import LandauDamping.Physical.PeriodicDetermination

/-!
# The datum bridge, Layer F — the initial trace is the **literal** `h_in`, at every position

The public assembly theorems spell their initial-trace clause as

    F(0, x, v) = ν_d⁻¹·profileReconstruction (f⁰-family) 0 v
               + ν_d⁻¹·profileReconstruction (f^{in}) x v ,

and `MATH-R10-datum-physical-bridge` records that the second summand is a coefficient
reconstruction rather than the source's `h_in(x,v)`. At the datum family
`Limit.physCompetitorFamily h_in` that summand **is** `h_in x v`, and this module proves it at
**every** position, not merely almost every one.

## Why every position, where item 19.9 only gives almost every one

`Limit.ae_profileReconstruction_physCoeff_of_floors` inverts the analysis map at almost every
position: `Limit.MemPhysHkEll` controls the datum on the product `Q_d × ℝ^d`, so a fixed position
fibre is only controlled off a null set (`MATH-R10-inversion-everywhere-z`). The upgrade here is
not a sharpening of that lemma — it is the observation that **both sides are continuous and
`2π`-periodic**, so `Limit.eq_of_ae_boxMeasure_of_continuous_of_periodic` promotes the a.e.
identity to an everywhere one. The right-hand side is continuous because
`Limit.MemPhysSchwartz` gives joint smoothness; the left-hand side because the datum carries a
**joint Gevrey envelope** (`Limit.PhysicalInitialDatum.gevBound`), which is exactly the input
`Limit.continuous_profileReconstruction_position` consumes and which a bare `MemPhysHkEll`
competitor does not have. So the Gevrey hypothesis — the one thing this bridge adds over the
uniqueness packet's physical class — is what buys the quantifier.

## Regime

Every `d`, every datum in `Limit.PhysicalInitialDatum r λ s Ein` with `0 < λ` and `0 < s`, every
position in `X d` and every velocity in `ℝ^d`. No time, no horizon, no smallness.

## Source

`cleanLD.tex` `thm:MV` (`:130`), the clause "whose initial datum is `F(0,x,v) = f⁰(v) + h_in(x,v)`",
datum summand.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open PeriodicSynthesis

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The datum's coefficient field is in the joint Gevrey decay class -/

/-- **The datum's zeroth coefficient field has joint Gevrey decay.**

`Limit.HasMixedGevreyDecay` is `Limit.continuous_profileReconstruction_position`'s input; its four
fields are the two positivity hypotheses, the fibre continuity
`Limit.continuous_physCompetitorFamily_fibre`, and `Limit.PhysicalInitialDatum.gevBound` at the
zeroth moment, divided by the (positive) Gevrey weight.

Regime: every `d`, every datum, `0 < λ`, `0 < s`. -/
theorem hasMixedGevreyDecay_physCompetitorFamily_zero {r lam s : ℝ} {Ein : ℕ → ℝ}
    {h_in : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (D : PhysicalInitialDatum r lam s Ein h_in) (hlam : 0 < lam) (hs : 0 < s) :
    HasMixedGevreyDecay (physCompetitorFamily h_in 0) (physDatumConst d r lam s Ein 0) lam s where
  lam_pos := hlam
  s_pos := hs
  fiber_cont := fun k => D.continuous_momentFibre 0 k
  norm_le := by
    intro k eta
    have hsum0 : (∑ i, (0 : Fin d → ℕ) i) = 0 := by simp
    have hg := D.gevBound (0 : Fin d → ℕ) k eta
    rw [hsum0] at hg
    have hexp : (0 : ℝ) < Real.exp (lam * mixedBracket k eta ^ s) := Real.exp_pos _
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hexp]
    calc ‖physCompetitorFamily h_in 0 k eta‖ * Real.exp (lam * mixedBracket k eta ^ s)
        = Real.exp (lam * mixedBracket k eta ^ s) * ‖physCompetitorFamily h_in 0 k eta‖ :=
          mul_comm _ _
      _ ≤ physDatumConst d r lam s Ein 0 := hg

/-! ## The initial trace -/

/-- **The datum summand of the public initial-trace clause is the literal `h_in`**, at every
position and every velocity.

    ν_d⁻¹·profileReconstruction (physCompetitorFamily h_in 0) z v = h_in z v .

Almost everywhere this is `Limit.ae_profileReconstruction_physCoeff_of_floors` composed with
`Limit.physCompetitorFamily_zero` and `Limit.profileReconstruction_const_mul`; the everywhere
upgrade is `Limit.eq_of_ae_boxMeasure_of_continuous_of_periodic` against the two continuities and
the two periodicities (module docstring).

Regime: every `d`, every datum with `0 < λ`, `0 < s`, every `z`, `v`.

Faithfulness: exact — this is `thm:MV`'s own `h_in`, with no proxy and no normalization left
over. -/
theorem profileReconstruction_physCompetitorFamily_zero_eq {r lam s : ℝ} {Ein : ℕ → ℝ}
    {h_in : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (D : PhysicalInitialDatum r lam s Ein h_in) (hlam : 0 < lam) (hs : 0 < s)
    (z : X d) (v : EuclideanSpace ℝ (Fin d)) :
    ((fourierModeNormalization d : ℝ) : ℂ)⁻¹
        * profileReconstruction (physCompetitorFamily h_in 0) z v = h_in z v := by
  classical
  have hdec := hasMixedGevreyDecay_physCompetitorFamily_zero D hlam hs
  have hinv := ae_profileReconstruction_physCoeff_of_floors (K := physClassFloorK d)
    (L := physClassFloorL d) le_rfl le_rfl D.hper
    (D.hclass (physClassFloorK d) (physClassFloorL d))
  have hae : ∀ᵐ y ∂(CylinderFourier.Internal.TorusBox.boxMeasure d),
      (fun w : X d => profileReconstruction (physCompetitorFamily h_in 0) w v) y
        = (fun w : X d => ((fourierModeNormalization d : ℝ) : ℂ) * h_in w v) y := by
    filter_upwards [hinv] with y hy
    have hscal : profileReconstruction (physCompetitorFamily h_in 0) y v
        = ((fourierModeNormalization d : ℝ) : ℂ)
            * profileReconstruction (physCoeff h_in) y v := by
      rw [physCompetitorFamily_zero]
      exact profileReconstruction_const_mul _ _ y v
    rw [hscal, hy v]
  have hcontPhi : Continuous
      fun w : X d => profileReconstruction (physCompetitorFamily h_in 0) w v :=
    continuous_profileReconstruction_position hdec v
  have hcontPsi : Continuous
      fun w : X d => ((fourierModeNormalization d : ℝ) : ℂ) * h_in w v :=
    continuous_const.mul
      ((D.hclass.contDiff_infty.comp (contDiff_id.prodMk contDiff_const)).continuous)
  have hall := eq_of_ae_boxMeasure_of_continuous_of_periodic hcontPhi hcontPsi
    (periodicX2pi_profileReconstruction _ v)
    (fun n y => by
      have hp : h_in (y + twoPiShift n) v = h_in y v := D.hper v n y
      change ((fourierModeNormalization d : ℝ) : ℂ) * h_in (y + twoPiShift n) v
          = ((fourierModeNormalization d : ℝ) : ℂ) * h_in y v
      rw [hp]) hae z
  rw [hall, ← mul_assoc, inv_mul_cancel₀ (fourierModeNormalization_ne_zero_complex d), one_mul]

end

end Limit

end LandauDamping
