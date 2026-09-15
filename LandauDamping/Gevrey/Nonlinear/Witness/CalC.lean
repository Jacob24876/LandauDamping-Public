import LandauDamping.Gevrey.Nonlinear.Witness.CalCKernel
import AnalysisBase.HarmonicAnalysis.GaussMoments

/-!
# P08 Stage C — `𝒞₀ ≠ 0` at the witness, for every `t ≠ 0`

The deliverable.  `Witness/CalCKernel.lean` collapsed the five-mode sum of `eq:P08-Cdef` to one
Gaussian times a polynomial kernel plus its reflection; `AnalysisBase`'s `GaussMoments` supplies the
moments.  This module integrates, reads off the sign, and concludes

`calC (D.BW 0) (D.BLw 0) (D.LBW 0) ≠ 0`   at `d = 1`, `ℓ₀ = 1`, `α = 0`, `σ = 1`, `lam = 0`,
`2 ≤ τ`, `ε` and `s ∈ [0,2)` and `m` free, **every `t ≠ 0`** of either sign and any size.

## The mechanism, stated once

The reflection **doubles** the first half of the kernel rather than cancelling it
(`integral_calCRm_reflect`), which is the point the closed form turns on.  After completing the
square and shifting by `t/2`, the integral is a degree-4 polynomial against `e^{-2a u²}` with
`a = τ+ε²`, and the three even moments give

`(2π)·𝒞₀ = √(π/2a)·e^{-a t²/2}·(g₁ t / 2a²)·(g₀ Q₀ + g₂ Q₂)`,
`Q₀ = −a²(t²+6) + a(t²+5) + 3`,   `Q₂ = −a²(9t²+126) + a(t²+5) + 3`.

`2 ≤ τ` forces `2 ≤ a` and hence `Q₀, Q₂ < 0` for **every** `t`, so the whole expression has the
sign of `−t`.  No term-by-term sign argument exists: the zero mode's own integral is not
sign-definite in `t`, and the sign appears only after the mode sum.

## What this settles about the register

`MATH-P08-witness-calC-nonzero` priced its obstruction as "the integrand is complex, and choosing
the datum so the phase is constant leaves a real integrand that is odd".  That was **measured on
the wrong object**: at `α = 0` the integrand is real with no phase choice, and the oddness is a fact
about `t = 0` (where `Witness/CommutatorProfile.lean` proves the pairing is exactly `0`) rather than
about the datum.  The entry as stated — no restriction on `t` — was therefore **false**, and it
closes here with `t ≠ 0`.

## Regime

`d = 1`, `ℓ₀ = latticeOne`, `α = 0`, `σ = 1`, `lam = 0`, `2 ≤ τ`, `t ≠ 0`; `ε`, `s ∈ [0,2)`, `m`
free.  Every fixed value lies inside `witnessMainData`'s own admissible range.
-/

open MeasureTheory CylinderFourier GaussMoments
open scoped ComplexConjugate CylinderFourier SchwartzMap

namespace LandauDamping.Nonlinear.Witness

noncomputable section

/-! ## Two symmetries of the Gaussian factor -/

theorem gaussWidth_neg (ε τ x : ℝ) : gaussWidth ε τ (-x) = gaussWidth ε τ x := by
  rw [gaussWidth, gaussWidth, neg_sq]

theorem gaussWidth_neg_sub (ε τ x t : ℝ) :
    gaussWidth ε τ (-x - t) = gaussWidth ε τ (x + t) := by
  rw [gaussWidth, gaussWidth]
  congr 1
  ring

/-! ## Integrability of the kernel, once

Both `integral_calCRm` and `calC_witnessMainData_eq` need the kernel to be integrable on the line,
and the approved blueprint prices neither.  It is proved once here, from
`GaussMoments.integrable_quartic_mul_gauss`: `calCRm` is a degree-4 polynomial in `x`
whose coefficients are read straight off its definition, and the *second* Gaussian is treated as a
**bounded** factor (`Integrable.bdd_mul`) rather than being folded into the first, which avoids
having to shift the polynomial. -/

/-- `e^{-a x²}·Rm(x)` is integrable: `Rm` is a quartic and its two halves are two instantiations of
`integrable_quartic_mul_gauss`. -/
theorem integrable_gauss_mul_calCRm (ε : ℝ) {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    Integrable (fun x : ℝ => gaussWidth ε τ x * calCRm ε t x) := by
  have hb : (0 : ℝ) < τ + ε ^ 2 := add_pos_of_pos_of_nonneg hτ (sq_nonneg ε)
  have h1 := (GaussMoments.integrable_quartic_mul_gauss hb
    (2 * t ^ 3 - 2 * t) (-(7 * t ^ 2 - 1)) (t ^ 3 + 5 * t) (-(4 * t ^ 2))
    (4 * t)).const_mul (gaussMode ε 0 * gaussMode ε 1)
  have h2 := (GaussMoments.integrable_quartic_mul_gauss hb
    (8 * t ^ 3 - 36 * t) (-(23 * t ^ 2 - 9)) (t ^ 3 + 5 * t) (-(4 * t ^ 2))
    (4 * t)).const_mul (gaussMode ε 1 * gaussMode ε 2)
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  rw [gaussWidth, calCRm]
  ring

/-- The shifted Gaussian is bounded by `1`, which is what makes it a legitimate `bdd_mul` factor. -/
theorem norm_gaussWidth_le_one (ε : ℝ) {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    ‖gaussWidth ε τ y‖ ≤ 1 := by
  have hb : (0 : ℝ) < τ + ε ^ 2 := add_pos_of_pos_of_nonneg hτ (sq_nonneg ε)
  rw [gaussWidth, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith [sq_nonneg y]

theorem continuous_gaussWidth_shift (ε τ h : ℝ) :
    Continuous (fun x : ℝ => gaussWidth ε τ (x + h)) := by
  simp only [gaussWidth]
  fun_prop

/-- The first half of the kernel integral is integrable. -/
theorem integrable_calCRm_left (ε : ℝ) {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    Integrable (fun x : ℝ => gaussWidth ε τ x * (gaussWidth ε τ (x - t) * calCRm ε t x)) := by
  have hcont : Continuous (fun x : ℝ => gaussWidth ε τ (x - t)) := by
    simpa only [sub_eq_add_neg] using continuous_gaussWidth_shift ε τ (-t)
  refine ((integrable_gauss_mul_calCRm ε hτ t).bdd_mul hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => norm_gaussWidth_le_one ε hτ (x - t))).congr
    (Filter.Eventually.of_forall fun x => ?_)
  ring

/-- The reflected half of the kernel integral is integrable.  `gaussWidth` is even, so this is the
first half precomposed with `Neg.neg` times a bounded factor. -/
theorem integrable_calCRm_right (ε : ℝ) {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    Integrable (fun x : ℝ => gaussWidth ε τ x * (gaussWidth ε τ (x + t) * calCRm ε t (-x))) := by
  have hneg : Integrable (fun x : ℝ => gaussWidth ε τ x * calCRm ε t (-x)) := by
    refine ((integrable_gauss_mul_calCRm ε hτ t).comp_neg).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [gaussWidth_neg]
  refine (hneg.bdd_mul (continuous_gaussWidth_shift ε τ t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => norm_gaussWidth_le_one ε hτ (x + t))).congr
    (Filter.Eventually.of_forall fun x => ?_)
  ring

/-! ## The reflection doubles rather than cancels -/

/-- **The reflected half of the kernel integrates to the same value as the first half.**

`∫ e^{-a x²} e^{-a(x+t)²} Rm(−x) dx = ∫ e^{-a x²} e^{-a(x−t)²} Rm(x) dx`

by the substitution `x ↦ −x`.  No polynomial identity for `Rm` is needed: the reflection is taken on
the integral, not on the polynomial.  **This is the step the original refusal got backwards** — the
two halves add rather than cancel, and that is why a sign survives the mode sum. -/
theorem integral_calCRm_reflect (ε τ t : ℝ) :
    ∫ x : ℝ, gaussWidth ε τ x * (gaussWidth ε τ (x + t) * calCRm ε t (-x))
      = ∫ x : ℝ, gaussWidth ε τ x * (gaussWidth ε τ (x - t) * calCRm ε t x) := by
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    (integral_neg_eq_self
      (fun x : ℝ => gaussWidth ε τ x * (gaussWidth ε τ (x - t) * calCRm ε t x))
      (volume : Measure ℝ))
  rw [gaussWidth_neg, gaussWidth_neg_sub]

/-! ## The closed form's three constants -/

/-- `Q₀ = −a²(t²+6) + a(t²+5) + 3`, `a = τ + ε²`. -/
def calCQ0 (ε τ t : ℝ) : ℝ :=
  -(τ + ε ^ 2) ^ 2 * (t ^ 2 + 6) + (τ + ε ^ 2) * (t ^ 2 + 5) + 3

/-- `Q₂ = −a²(9t²+126) + a(t²+5) + 3`, `a = τ + ε²`. -/
def calCQ2 (ε τ t : ℝ) : ℝ :=
  -(τ + ε ^ 2) ^ 2 * (9 * t ^ 2 + 126) + (τ + ε ^ 2) * (t ^ 2 + 5) + 3

/-- **The closed form of `(2π)·𝒞₀`** at the specialization.

`√(π/2a)·e^{-a t²/2}·(g₁ t / 2a²)·(g₀ Q₀ + g₂ Q₂)`, with `g₀ = gaussMode ε 0`,
`g₁ = gaussMode ε 1`, `g₂ = gaussMode ε 2`.

The blueprint's item 29 writes the three mode scalars as `Real.exp (-(ε^2))`, `Real.exp (-2ε^2)` and
`Real.exp (-5ε^2)`; `gaussMode_zero`, `gaussMode_one` and `gaussMode_two` are the bridge, and the
named form is used here so that the kernel identity stays a syntactic polynomial identity. -/
def calCValue (ε τ t : ℝ) : ℝ :=
  Real.sqrt (Real.pi / (2 * (τ + ε ^ 2))) * Real.exp (-(τ + ε ^ 2) * t ^ 2 / 2)
    * (gaussMode ε 1 * t / (2 * (τ + ε ^ 2) ^ 2))
    * (gaussMode ε 0 * calCQ0 ε τ t + gaussMode ε 2 * calCQ2 ε τ t)

/-! ## The sign -/

/-- `Q₀ < 0` whenever `2 ≤ τ`, at **every** `t`.

`Q₀ = −a t²(a−1) − (6a² − 5a − 3)`, and for `a ≥ 2` both brackets are nonnegative resp. positive
(using `a² ≥ 2a`), with `Q₀ ≤ −11`. -/
theorem calCQ0_neg {ε τ t : ℝ} (hτ : 2 ≤ τ) : calCQ0 ε τ t < 0 := by
  have ha : (2 : ℝ) ≤ τ + ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hdrift : 0 ≤ (τ + ε ^ 2) * t ^ 2 * (τ + ε ^ 2 - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg t)) (by linarith)
  have hconst : 0 < 6 * (τ + ε ^ 2) ^ 2 - 5 * (τ + ε ^ 2) - 3 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ τ + ε ^ 2)
      (by linarith : (0 : ℝ) ≤ τ + ε ^ 2 - 2)]
  rw [calCQ0]
  nlinarith [hdrift, hconst]

/-- `Q₂ < 0` whenever `2 ≤ τ`, at **every** `t`.  `Q₂ = −a t²(9a−1) − (126a² − 5a − 3)`. -/
theorem calCQ2_neg {ε τ t : ℝ} (hτ : 2 ≤ τ) : calCQ2 ε τ t < 0 := by
  have ha : (2 : ℝ) ≤ τ + ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hdrift : 0 ≤ (τ + ε ^ 2) * t ^ 2 * (9 * (τ + ε ^ 2) - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg t)) (by linarith)
  have hconst : 0 < 126 * (τ + ε ^ 2) ^ 2 - 5 * (τ + ε ^ 2) - 3 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ τ + ε ^ 2)
      (by linarith : (0 : ℝ) ≤ τ + ε ^ 2 - 2)]
  rw [calCQ2]
  nlinarith [hdrift, hconst]

/-- **The closed form is nonzero exactly when `t ≠ 0`.**  Four factors: the square root is positive,
the exponential is positive, `t ≠ 0` by hypothesis, and `g₀Q₀ + g₂Q₂ < 0` because both `Q`s are
negative and both mode scalars positive. -/
theorem calCValue_ne_zero {ε τ t : ℝ} (hτ : 2 ≤ τ) (ht : t ≠ 0) : calCValue ε τ t ≠ 0 := by
  have ha : (0 : ℝ) < τ + ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hsq : 0 < Real.sqrt (Real.pi / (2 * (τ + ε ^ 2))) :=
    Real.sqrt_pos.mpr (by positivity)
  have hQ : gaussMode ε 0 * calCQ0 ε τ t + gaussMode ε 2 * calCQ2 ε τ t < 0 := by
    have h0 := mul_neg_of_pos_of_neg (gaussMode_pos ε 0) (calCQ0_neg (ε := ε) (t := t) hτ)
    have h2 := mul_neg_of_pos_of_neg (gaussMode_pos ε 2) (calCQ2_neg (ε := ε) (t := t) hτ)
    linarith
  rw [calCValue]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hsq.ne' (Real.exp_pos _).ne')
    (div_ne_zero (mul_ne_zero (gaussMode_pos ε 1).ne' ht) (by positivity))) hQ.ne

/-! ## The integral -/

/-- **The closed form.**  `2·∫ e^{-a x²} e^{-a(x−t)²} Rm(x) dx = calCValue`.

Complete the square (`e^{-a x²}e^{-a(x−t)²} = e^{-a t²/2} e^{-2a(x−t/2)²}`), shift by `t/2`
(`integral_sub_right_eq_self`), expand `Rm(u + t/2)` into the six-coefficient shape and apply
`integral_quintic_mul_gauss` at `b = 2a`.  The odd coefficients
`c₁ = g₀g₁(1−2t²) + g₁g₂(9−18t²)` and `c₃ = 4t²g₁(g₀+g₂)` are discarded by the moment lemma and
never appear in the answer. -/
theorem integral_calCRm {ε τ t : ℝ} (hτ : 0 < τ) :
    (2 : ℝ) * ∫ x : ℝ, gaussWidth ε τ x * (gaussWidth ε τ (x - t) * calCRm ε t x)
      = calCValue ε τ t := by
  have ha : (0 : ℝ) < τ + ε ^ 2 := add_pos_of_pos_of_nonneg hτ (sq_nonneg ε)
  have hb : (0 : ℝ) < 2 * (τ + ε ^ 2) := by linarith
  -- Complete the square: `e^{-a x²}e^{-a(x−t)²} = e^{-a t²/2} e^{-2a(x−t/2)²}`.
  have hsq : ∀ x : ℝ, gaussWidth ε τ x * (gaussWidth ε τ (x - t) * calCRm ε t x)
      = Real.exp (-(τ + ε ^ 2) * t ^ 2 / 2)
          * (Real.exp (-(2 * (τ + ε ^ 2)) * (x - t / 2) ^ 2) * calCRm ε t x) := by
    intro x
    have hexp : Real.exp (-(τ + ε ^ 2) * x ^ 2) * Real.exp (-(τ + ε ^ 2) * (x - t) ^ 2)
        = Real.exp (-(τ + ε ^ 2) * t ^ 2 / 2)
            * Real.exp (-(2 * (τ + ε ^ 2)) * (x - t / 2) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [gaussWidth, gaussWidth, ← mul_assoc, hexp, mul_assoc]
  rw [integral_congr_ae (Filter.Eventually.of_forall hsq), integral_const_mul]
  -- Shift by `t/2`; translation invariance carries no side condition.
  have hshift : ∫ x : ℝ, Real.exp (-(2 * (τ + ε ^ 2)) * (x - t / 2) ^ 2) * calCRm ε t x
      = ∫ u : ℝ, Real.exp (-(2 * (τ + ε ^ 2)) * u ^ 2) * calCRm ε t (u + t / 2) := by
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
      (integral_sub_right_eq_self
        (fun y : ℝ => Real.exp (-(2 * (τ + ε ^ 2)) * y ^ 2) * calCRm ε t (y + t / 2)) (t / 2))
    simp only [sub_add_cancel]
  rw [hshift]
  -- Expand `Rm(u + t/2)` into the six-coefficient shape.  `c₅ = 0`; the odd `c₁`, `c₃` are
  -- annihilated by `integral_quintic_mul_gauss` and never reach the answer.
  have hpoly : ∀ u : ℝ, Real.exp (-(2 * (τ + ε ^ 2)) * u ^ 2) * calCRm ε t (u + t / 2)
      = ((gaussMode ε 0 * gaussMode ε 1 * (-(t ^ 3) / 4 - 3 * t / 2)
            + gaussMode ε 1 * gaussMode ε 2 * (-(9 * t ^ 3) / 4 - 63 * t / 2))
          + (gaussMode ε 0 * gaussMode ε 1 * (1 - 2 * t ^ 2)
              + gaussMode ε 1 * gaussMode ε 2 * (9 - 18 * t ^ 2)) * u
          + ((gaussMode ε 0 * gaussMode ε 1 + gaussMode ε 1 * gaussMode ε 2)
              * (t ^ 3 + 5 * t)) * u ^ 2
          + ((gaussMode ε 0 * gaussMode ε 1 + gaussMode ε 1 * gaussMode ε 2)
              * (4 * t ^ 2)) * u ^ 3
          + ((gaussMode ε 0 * gaussMode ε 1 + gaussMode ε 1 * gaussMode ε 2)
              * (4 * t)) * u ^ 4
          + 0 * u ^ 5)
        * Real.exp (-(2 * (τ + ε ^ 2)) * u ^ 2) := by
    intro u
    rw [calCRm]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoly),
    GaussMoments.integral_quintic_mul_gauss hb]
  -- Assemble.  `Real.sqrt (π/2a)` and `e^{-a t²/2}` are kept as atoms so `field_simp` cannot
  -- reach inside them.
  rw [calCValue, calCQ0, calCQ2]
  have hne : (τ + ε ^ 2) ≠ 0 := ha.ne'
  field_simp
  ring

/-! ## `eq:P08-Cdef` in closed form at the witness -/

/-- Every mode's integrand is integrable — the side condition the interchange of the mode sum with
the frequency integral asks for.  Read off the *complex* integrand's integrability
(`Packet.integrable_conj_mul_toSchwartz`) through `calCIntegrand_eq`. -/
theorem integrable_calCIntegrand {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2)
    (ε σ lam t : ℝ) (ℓ₀ k : Fin d → ℤ) :
    Integrable (fun η : EuclideanSpace ℝ (Fin d) => calCIntegrand ε σ lam s τ t ℓ₀ k η) := by
  have h1 := Packet.integrable_conj_mul_toSchwartz (half_pos hτ) (half_pos (half_pos hτ))
    (witBW hτ hs0 hs2 ε σ lam ℓ₀ 0) (witBLw hτ hs0 hs2 ε σ lam t ℓ₀ 0) k
  have h2 := Packet.integrable_conj_mul_toSchwartz (half_pos hτ) (half_pos (half_pos hτ))
    (witBW hτ hs0 hs2 ε σ lam ℓ₀ 0) (witLBW hτ hs0 hs2 ε σ lam t ℓ₀ 0) k
  have hc : Integrable (fun η : EuclideanSpace ℝ (Fin d) =>
      ((calCIntegrand ε σ lam s τ t ℓ₀ k η : ℝ) : ℂ)) := by
    refine (h1.sub h2).congr (Filter.Eventually.of_forall fun η => ?_)
    simp only [Pi.sub_apply]
    rw [← calCIntegrand_eq hτ hs0 hs2 ε σ lam t ℓ₀ k η]
    exact (mul_sub _ _ _).symm
  simpa using hc.re

/-- **`eq:P08-Cdef` in closed form at `witnessMainData`.**

`(2π)·𝒞₀ = calCValue ε τ t` at `d = 1`, `ℓ₀ = 1`, `α = 0`, `σ = 1`, `lam = 0`, every `t`. -/
theorem calC_witnessMainData_eq (m : ℕ) {ε s t τ : ℝ} (hτ : 0 < τ) (hs0 : 0 ≤ s) (hs2 : s < 2) :
    letI D : MainData 1 m ε 1 0 s t := witnessMainData 1 m one_pos hτ hs0 hs2 latticeOne
    (2 * Real.pi : ℂ) * calC (D.BW 0) (D.BLw 0) (D.LBW 0) = ((calCValue ε τ t : ℝ) : ℂ) := by
  classical
  have hbase := calC_witness_eq_sum_integral 1 m (ε := ε) (σ := 1) (lam := 0) (s := s)
    (t := t) (τ := τ) one_pos hτ hs0 hs2 latticeOne
  -- The mode sum and the frequency integral commute; this is where the integrability side
  -- condition of `integrable_calCIntegrand` is spent.
  have hswap : ∑ k ∈ witS latticeOne, ∫ η : EuclideanSpace ℝ (Fin 1),
        calCIntegrand ε 1 0 s τ t latticeOne k η
      = ∫ η : EuclideanSpace ℝ (Fin 1), ∑ k ∈ witS latticeOne,
          calCIntegrand ε 1 0 s τ t latticeOne k η :=
    (integral_finset_sum (witS latticeOne)
      fun k _ => integrable_calCIntegrand hτ hs0 hs2 ε 1 0 t latticeOne k).symm
  have hred : ∫ η : EuclideanSpace ℝ (Fin 1),
        gaussWidth ε τ (η 0) * (gaussWidth ε τ (η 0 - t) * calCRm ε t (η 0)
          + gaussWidth ε τ (η 0 + t) * calCRm ε t (-(η 0)))
      = ∫ x : ℝ, gaussWidth ε τ x * (gaussWidth ε τ (x - t) * calCRm ε t x
          + gaussWidth ε τ (x + t) * calCRm ε t (-x)) :=
    GaussMoments.integral_euclidean_one
      (fun x : ℝ => gaussWidth ε τ x * (gaussWidth ε τ (x - t) * calCRm ε t x
        + gaussWidth ε τ (x + t) * calCRm ε t (-x)))
  have hsplit : ∫ x : ℝ, gaussWidth ε τ x * (gaussWidth ε τ (x - t) * calCRm ε t x
        + gaussWidth ε τ (x + t) * calCRm ε t (-x))
      = (∫ x : ℝ, gaussWidth ε τ x * (gaussWidth ε τ (x - t) * calCRm ε t x))
        + ∫ x : ℝ, gaussWidth ε τ x * (gaussWidth ε τ (x + t) * calCRm ε t (-x)) := by
    rw [← integral_add (integrable_calCRm_left ε hτ t) (integrable_calCRm_right ε hτ t)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have hval : ∑ k ∈ witS latticeOne, ∫ η : EuclideanSpace ℝ (Fin 1),
      calCIntegrand ε 1 0 s τ t latticeOne k η = calCValue ε τ t := by
    rw [hswap, integral_congr_ae (Filter.Eventually.of_forall fun η =>
      calCIntegrand_latticeOne ε s τ t η), hred, hsplit, integral_calCRm_reflect, ← two_mul,
      integral_calCRm hτ]
  rw [hval] at hbase
  rw [← hbase]
  push_cast
  ring

/-- **THE DELIVERABLE.  `𝒞₀ ≠ 0` at the exhibited datum, for every `t ≠ 0`.**

`calC (D.BW 0) (D.BLw 0) (D.LBW 0) ≠ 0` at `witnessMainData`, `d = 1`, `ℓ₀ = 1`, `α = 0`, `σ = 1`,
`lam = 0`, `2 ≤ τ`, with `ε`, `s ∈ [0,2)` and `m` free and `t` any nonzero real of either sign and
any size.

Register: **closes `MATH-P08-witness-calC-nonzero`.**  That entry as stated carried no restriction
on `t` and is therefore **false**, not merely unproved — `calC_witness_eq_zero_of_t_eq_zero` is the
refutation.  It is **not** progress on `MATH-P08-t0`, which needs `|𝒞₀|` *large* at `t = 0`. -/
theorem calC_witnessMainData_ne_zero (m : ℕ) {ε s t τ : ℝ} (hτ2 : 2 ≤ τ) (hs0 : 0 ≤ s)
    (hs2 : s < 2) (ht : t ≠ 0) :
    letI D : MainData 1 m ε 1 0 s t :=
      witnessMainData 1 m one_pos (by linarith : (0 : ℝ) < τ) hs0 hs2 latticeOne
    calC (D.BW 0) (D.BLw 0) (D.LBW 0) ≠ 0 := by
  have hτ : (0 : ℝ) < τ := by linarith
  have hval : ((calCValue ε τ t : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact calCValue_ne_zero hτ2 ht
  have heq := calC_witnessMainData_eq m (ε := ε) (s := s) (t := t) hτ hs0 hs2
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
    exact_mod_cast Real.pi_ne_zero
  intro hzero
  rw [hzero, mul_zero] at heq
  exact hval heq.symm

/-! ## The three empty sums of `eq:P08-t0-exact` -/

/-- `𝒱₀ = 0`: every coefficient `((0 : ℕ) : ℂ)` is `0`. -/
theorem calV_eq_zero_zero {d : ℕ} (Bwα : CylinderL2 d d) (BFw : Fin d → CylinderL2 d d) :
    calV 0 Bwα BFw = 0 := by
  rw [calV]
  simp

/-- `𝒮ⁱⁿ₀ = 0`: the index set `(Finset.Iic 0).erase 0` is empty. -/
theorem calSin_eq_zero_zero {d : ℕ} (TinB : (Fin d → ℕ) → CylinderL2 d d)
    (BvaLg : CylinderL2 d d) : calSin 0 TinB BvaLg = 0 := by
  classical
  rw [calSin]
  refine Finset.sum_eq_zero fun β hβ => ?_
  exact absurd (le_antisymm (Finset.mem_Iic.mp (Finset.mem_of_mem_erase hβ))
    (fun i => Nat.zero_le (β i))) (Finset.ne_of_mem_erase hβ)

/-- `𝒮ᵒᵘᵗ₀ = 0`: the same empty index set. -/
theorem calSout_eq_zero_zero {d : ℕ} (Buα : CylinderL2 d d)
    (ToutB : (Fin d → ℕ) → CylinderL2 d d) : calSout 0 Buα ToutB = 0 := by
  classical
  rw [calSout]
  refine Finset.sum_eq_zero fun β hβ => ?_
  exact absurd (le_antisymm (Finset.mem_Iic.mp (Finset.mem_of_mem_erase hβ))
    (fun i => Nat.zero_le (β i))) (Finset.ne_of_mem_erase hβ)

/-! ## `eq:P08-t0-exact`, and what it makes of the headline estimate -/

/-- **`eq:P08-t0-exact`, second equality: `𝒯₀ = 𝒞₀`.**

At `α = 0` the three remaining terms of `eq:P08-decomp` are empty sums, so the total commutator term
*is* the commutator pairing.  Stated at every real `t` and every `m`, not only at `t = 0` and
`m = 0`. -/
theorem calT_witnessMainData_eq_calC (d m : ℕ) {ε σ lam s t τ : ℝ} (hd : 0 < d) (hτ : 0 < τ)
    (hs0 : 0 ≤ s) (hs2 : s < 2) (ℓ₀ : Fin d → ℤ) :
    letI D : MainData d m ε σ lam s t := witnessMainData d m hd hτ hs0 hs2 ℓ₀
    calT (D.Buu 0) (D.BvaSepsLg 0) = calC (D.BW 0) (D.BLw 0) (D.LBW 0) := by
  have h0mem : (0 : Fin d → ℕ) ∈ MultiIndex.multiIndexLeDeg d m :=
    MultiIndex.mem_multiIndexLeDeg.mpr (by simp)
  rw [witness_decomposition d m hd hτ hs0 hs2 ℓ₀ h0mem, calV_eq_zero_zero,
    calSin_eq_zero_zero, calSout_eq_zero_zero]
  ring

/-- **The headline estimate now bounds a nonzero quantity.**

At `m = 0` the left side of `witness_main_estimate` is `‖∑_{α ∈ multiIndexLeDeg 1 0} 𝒯_α‖ = ‖𝒯₀‖`,
and this says that number is not `0`.  Nothing in the tree said that before. -/
theorem calT_witnessMainData_ne_zero (m : ℕ) {ε s t τ : ℝ} (hτ2 : 2 ≤ τ) (hs0 : 0 ≤ s)
    (hs2 : s < 2) (ht : t ≠ 0) :
    letI D : MainData 1 m ε 1 0 s t :=
      witnessMainData 1 m one_pos (by linarith : (0 : ℝ) < τ) hs0 hs2 latticeOne
    calT (D.Buu 0) (D.BvaSepsLg 0) ≠ 0 := by
  rw [calT_witnessMainData_eq_calC 1 m one_pos (by linarith : (0 : ℝ) < τ) hs0 hs2 latticeOne]
  exact calC_witnessMainData_ne_zero m hτ2 hs0 hs2 ht

end

end LandauDamping.Nonlinear.Witness
