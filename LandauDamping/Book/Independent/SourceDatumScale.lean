import LandauDamping.Book.Independent.SourceDatum

/-! # Real scalar closure of the independent source datum -/

namespace LandauDamping.IndepMV

open MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

variable {d m : ℕ} {lam s : ℝ}
  {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
  {a : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The independent source carrier is closed under multiplication by a real scalar. -/
def SourceDatum.const_mul_real (D : SourceDatum m lam s u a) (c : ℝ) :
    SourceDatum m lam s
      (fun x v => (c : ℂ) * u x v)
      (fun alpha k eta => (c : ℂ) * a alpha k eta) where
  smooth := by
    simpa only [Function.uncurry_apply_pair] using
      (contDiff_const.mul D.smooth)
  periodic := by
    intro i x v
    change (c : ℂ) * u (Function.update x i (x i + 2 * Real.pi)) v =
      (c : ℂ) * u x v
    rw [D.periodic i x v]
  synthesis := by
    intro alpha halpha x v
    change ((velMonomial alpha v : ℝ) : ℂ) * ((c : ℂ) * u x v) = _
    have hs := D.synthesis alpha halpha x v
    change ((velMonomial alpha v : ℝ) : ℂ) * u x v = _ at hs
    rw [show ((velMonomial alpha v : ℝ) : ℂ) * ((c : ℂ) * u x v) =
      (c : ℂ) * (((velMonomial alpha v : ℝ) : ℂ) * u x v) by ring, hs]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [show (fun eta => (c : ℂ) * a alpha k eta * velChar eta v) =
      fun eta => (c : ℂ) • (a alpha k eta * velChar eta v) by
        funext eta
        simp [smul_eq_mul]
        ring, integral_smul, smul_eq_mul]
    ring
  finite := by
    intro alpha halpha
    refine ⟨?_, ?_⟩
    · exact ((D.finite alpha halpha).1.const_mul (c : ℂ)).congr
        (Filter.Eventually.of_forall fun p => rfl)
    · have hbase := (D.finite alpha halpha).2
      have heq : (∫⁻ p, ENNReal.ofReal
          ((gevWeight lam s p.1 p.2 *
            ‖(c : ℂ) * a alpha p.1 p.2‖) ^ 2)
          ∂(Measure.count.prod volume)) =
          ENNReal.ofReal |c| ^ 2 *
            ∫⁻ p, ENNReal.ofReal
              ((gevWeight lam s p.1 p.2 * ‖a alpha p.1 p.2‖) ^ 2)
              ∂(Measure.count.prod volume) := by
        rw [← lintegral_const_mul' _ _ (by simp)]
        apply lintegral_congr
        intro p
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hreal : (gevWeight lam s p.1 p.2 * (|c| * ‖a alpha p.1 p.2‖)) ^ 2 =
            |c| ^ 2 * (gevWeight lam s p.1 p.2 * ‖a alpha p.1 p.2‖) ^ 2 := by ring
        rw [hreal, ENNReal.ofReal_mul (sq_nonneg |c|), ENNReal.ofReal_pow (abs_nonneg c)]
      rw [heq]
      exact ENNReal.mul_ne_top (by simp) hbase
  real := by
    intro x v
    simp [D.real x v]

/-- Scaling by a real scalar scales the exact finite source size by its absolute value. -/
theorem sourceDatumSize_const_mul_real (D : SourceDatum m lam s u a) (c : ℝ) :
    sourceDatumSize (D.const_mul_real c) = |c| * sourceDatumSize D := by
  rw [sourceDatumSize, sourceDatumSize, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro alpha halpha
  have hbase := (D.finite alpha halpha).2
  have heq : (∫⁻ p, ENNReal.ofReal
      ((gevWeight lam s p.1 p.2 * ‖(c : ℂ) * a alpha p.1 p.2‖) ^ 2)
      ∂(Measure.count.prod volume)) =
      ENNReal.ofReal |c| ^ 2 *
        ∫⁻ p, ENNReal.ofReal
          ((gevWeight lam s p.1 p.2 * ‖a alpha p.1 p.2‖) ^ 2)
          ∂(Measure.count.prod volume) := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    apply lintegral_congr
    intro p
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hreal : (gevWeight lam s p.1 p.2 * (|c| * ‖a alpha p.1 p.2‖)) ^ 2 =
        |c| ^ 2 * (gevWeight lam s p.1 p.2 * ‖a alpha p.1 p.2‖) ^ 2 := by ring
    rw [hreal, ENNReal.ofReal_mul (sq_nonneg |c|), ENNReal.ofReal_pow (abs_nonneg c)]
  rw [heq, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (abs_nonneg c), Real.sqrt_mul (sq_nonneg |c|),
    Real.sqrt_sq_eq_abs, abs_abs]

end

end LandauDamping.IndepMV
