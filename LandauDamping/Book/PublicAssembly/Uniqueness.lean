import LandauDamping.Limit.EpsilonLimit.HkmClass.LimitMembership

/-!
# Public same-data uniqueness bridge

The epsilon-limit solution is compared with an arbitrary member of the advertised global class
for the same potential and equilibrium. Equality at time zero is the antecedent; coefficient
equality at later times is the conclusion. No competitor Gevrey hypothesis is present.
Source implementation; Lean validation deferred.
-/

namespace LandauDamping
namespace Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
noncomputable section
variable {d : ℕ}

/-- Source-shaped uniqueness of the epsilon limit against an original-class competitor. -/
theorem EpsilonLimitEquationSetup.unique_against_unregClass {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {q0 T M C_W gamma : ℝ} {N n q : ℕ}
    {W : LatticeVec d → ℂ} (U' : UnregProfileSolution P W)
    (CU' : UnregClass P W q0 T M C_W gamma N U')
    (hW : D.toEpsilonLimitSetup.W = W) (hT : D.toEpsilonLimitSetup.T = T)
    (hf0 : D.toEpsilonLimitSetup.f0 = U'.f0)
    (hq : d < 2 * q) (hn : (d : ℝ) / 2 < (n : ℝ))
    (hnP : n ≤ Nat.floor P.m) (hbudget : n + 2 + q ≤ Nat.floor P.m)
    (hT0 : 0 ≤ T)
    (hconj : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
      (D.toEpsilonLimitSetup.S eps).a t 0 (-k) (-eta) =
        (starRingEnd ℂ) ((D.toEpsilonLimitSetup.S eps).a t 0 k eta))
    {Cf0 : ℝ}
    (hf0bd : ∀ gam : Fin d → ℕ, (∑ x, gam x) ≤ n + 1 →
      ∀ zeta : EuclideanSpace ℝ (Fin d), ‖D.toEpsilonLimitSetup.f0 gam 0 zeta‖ ≤ Cf0)
    (hf0line : ∀ gam : Fin d → ℕ, (∑ x, gam x) < n + 1 → ∀ (i : Fin d)
      (mm : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) (tau : ℝ),
      HasDerivAt (fun r : ℝ => D.toEpsilonLimitSetup.f0 gam mm
          (xi + r • EuclideanSpace.single i (1 : ℝ)))
        (Complex.I * D.toEpsilonLimitSetup.f0 (gam + Pi.single i 1) mm
          (xi + tau • EuclideanSpace.single i (1 : ℝ))) tau)
    (h0 : ∀ alpha ∈ multiIndexLeDeg d n,
      D.toEpsilonLimitSetup.limitMomentRep alpha 0 = U'.a 0 alpha) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d n,
      mixedCoeffUncurry (D.toEpsilonLimitSetup.limitMomentRep alpha t)
        =ᵐ[coeffMeasure d d] mixedCoeffUncurry (U'.a t alpha) := by
  subst hW
  subst hT
  let V := (U'.restrictOn D.toEpsilonLimitSetup.T).reduceMoments n hn hnP
  let CV := (CU'.restrictOn).reduceMoments n hn hnP
  obtain ⟨U, ha, hUf0, CU, hUenv⟩ := D.exists_unregClassOn_limit hq hn hbudget V CV hf0
    hconj hf0bd hf0line
  let B := limitHorizonClassBound P q0 n q D.toEpsilonLimitSetup
  let C' := CV.monoSize (show M ≤ max M B from le_max_left _ _)
  let Slim := limitPolynomialEnvelopeConst P q D.toEpsilonLimitSetup.M
    D.toEpsilonLimitSetup.T (uniqSigma q0 d)
  let Sclass := Csup d q 0 0 (uniqSigma q0 d) * M
  let S := max Slim Sclass
  have hUenv' : HasPolynomialEnvelopeOn U.a D.toEpsilonLimitSetup.T
      (uniqSigma q0 d) S n := hUenv.mono (le_max_left _ _)
  have hVenv : HasPolynomialEnvelopeOn V.a D.toEpsilonLimitSetup.T
      (uniqSigma q0 d) S n := by
    exact (CU'.hasPolynomialEnvelopeOn hq (by omega)).mono (le_max_right _ _)
  have hS : 0 ≤ S := le_trans (limitPolynomialEnvelopeConst_pos P hq
    D.toEpsilonLimitSetup.M_nonneg (by
      unfold uniqSigma
      have := CU'.hq0.pos
      positivity)).le (le_max_left _ _)
  have hFc : 0 ≤ Csup d q 0 0 (q0 + 1) * M :=
    mul_nonneg (Csup_pos d q hq 0 0 (q0 + 1)).le (CV.M_nonneg hT0)
  have hf0env : ∀ alpha ∈ multiIndexLeDeg d n, ∀ k eta,
      mixedBracket k eta ^ (q0 + 1) * ‖V.f0 alpha k eta‖
        ≤ Csup d q 0 0 (q0 + 1) * M := by
    intro alpha halpha k eta
    exact CU'.envBound_f0_moment hq (by
      rw [mem_multiIndexLeDeg] at halpha
      omega) k eta
  have hz : ∀ alpha ∈ multiIndexLeDeg d n, U.a 0 alpha = V.a 0 alpha := by
    intro alpha halpha
    simpa only [ha] using h0 alpha halpha
  -- the reduced parameter's retained range is `n` only propositionally, so each hypothesis
  -- has to be transported across `Nat.floor_natCast`
  have hfm : Nat.floor (momentOrderParameters P n hn).m = n :=
    floor_momentOrderParameters_m P n hn
  have hUenvF : HasPolynomialEnvelopeOn U.a D.toEpsilonLimitSetup.T
      (uniqSigma q0 d) S (Nat.floor (momentOrderParameters P n hn).m) := by
    rw [hfm]; exact hUenv'
  have hVenvF : HasPolynomialEnvelopeOn V.a D.toEpsilonLimitSetup.T
      (uniqSigma q0 d) S (Nat.floor (momentOrderParameters P n hn).m) := by
    rw [hfm]; exact hVenv
  have hf0envF : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor (momentOrderParameters P n hn).m),
      ∀ k eta, mixedBracket k eta ^ (q0 + 1) * ‖U.f0 alpha k eta‖
        ≤ Csup d q 0 0 (q0 + 1) * M := by
    rw [hfm, hUf0, hf0]; exact hf0env
  have hzF : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor (momentOrderParameters P n hn).m),
      U.a 0 alpha = V.a 0 alpha := by
    rw [hfm]; exact hz
  have H := unregOn_uniqueness_of_envelopes (momentOrderParameters P n hn)
    U V CU C' hT0 (by rw [hUf0]; exact hf0) hS hFc hUenvF hVenvF hf0envF hzF
  simpa only [ha, floor_momentOrderParameters_m] using H

end
end Limit
end LandauDamping
