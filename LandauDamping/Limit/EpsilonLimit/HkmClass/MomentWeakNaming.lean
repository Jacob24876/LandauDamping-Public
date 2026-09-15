import LandauDamping.Limit.EpsilonLimit.Test
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolBound
import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# Retained moment naming in weak form

This module supplies the separation step needed to identify retained `L²` moments from their
pairings against the finite-mode Schwartz tests used by the epsilon-limit construction.  It is
deliberately stated on the existing coefficient carrier: no new distribution structure is
introduced.

The naming step below integrates by parts against each regularized retained fibre and then uses
the already stored tested convergence.  In particular it never chooses pointwise representatives
of the limiting `Lp` classes.
-/

namespace LandauDamping
namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal InnerProductSpace Topology
open scoped LineDeriv

noncomputable section

variable {d : ℕ}

/-- Differentiate every Schwartz fibre in the `j`-th velocity-frequency direction. -/
def CoeffSchwartzTest.coordDeriv (psi : CoeffSchwartzTest d) (j : Fin d) :
    CoeffSchwartzTest d where
  modes := psi.modes
  fiber := fun k => ∂_{EuclideanSpace.single j (1 : ℝ)} (psi.fiber k)
  fiber_eq_zero := fun k hk => by
    rw [psi.fiber_eq_zero k hk]
    exact map_zero _

@[simp]
theorem CoeffSchwartzTest.coordDeriv_modes (psi : CoeffSchwartzTest d) (j : Fin d) :
    (psi.coordDeriv j).modes = psi.modes := rfl

@[simp]
theorem CoeffSchwartzTest.coordDeriv_toCoeff_apply (psi : CoeffSchwartzTest d) (j : Fin d)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    (psi.coordDeriv j).toCoeff k eta
      = fderiv ℝ (psi.fiber k) eta (EuclideanSpace.single j (1 : ℝ)) := by
  exact SchwartzMap.lineDerivOp_apply _ _ _

/-- Finite-mode Schwartz tests separate square-integrable coefficient fields.

The proof selects one lattice mode at a time.  On that fibre, conjugating the arbitrary Schwartz
test puts its ordinary `Lp.toTemperedDistribution` pairing into `coeffTestPairing`'s
conjugate-linear first-slot convention.  Injectivity of the standard `L²` embedding into tempered
distributions then identifies the fibre, and countability of the lattice combines the fibrewise
equalities into equality for `coeffMeasure`.
-/
theorem mixedCoeff_ae_eq_of_forall_coeffTestPairing_eq
    {a b : MixedCoeffField d d}
    (ha : MixedCoeffL2 a) (hb : MixedCoeffL2 b)
    (hameas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume)
    (hbmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (b k) volume)
    (htest : ∀ psi : CoeffSchwartzTest d,
      coeffTestPairing psi a = coeffTestPairing psi b) :
    mixedCoeffUncurry a =ᵐ[coeffMeasure d d] mixedCoeffUncurry b := by
  have hfiber : ∀ k : LatticeVec d, a k =ᵐ[volume] b k := by
    intro k
    have ha2 : MemLp (a k) 2 volume := memLp_fiber a ha k (hameas k)
    have hb2 : MemLp (b k) 2 volume := memLp_fiber b hb k (hbmeas k)
    let A : Lp ℂ 2 volume := ha2.toLp (a k)
    let B : Lp ℂ 2 volume := hb2.toLp (b k)
    have hdist : (A : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) = B := by
      ext phi
      have hpair := htest (CoeffSchwartzTest.single k (star phi))
      rw [coeffTestPairing_apply, coeffTestPairing_apply] at hpair
      simp only [CoeffSchwartzTest.single, Finset.mem_singleton, Finset.sum_singleton,
        CoeffSchwartzTest.single_toCoeff_apply, map_star, star_star] at hpair
      simpa [A, B, Lp.toTemperedDistribution_apply, ha2.coeFn_toLp, hb2.coeFn_toLp,
        smul_eq_mul] using hpair
    have hinj : Function.Injective
        (MeasureTheory.Lp.toTemperedDistributionCLM ℂ
          (volume : Measure (EuclideanSpace ℝ (Fin d))) 2) := by
      rw [← LinearMap.ker_eq_bot']
      exact MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
    have hAB : A = B := hinj hdist
    exact (MemLp.toLp_eq_toLp_iff ha2 hb2).mp hAB
  rw [Filter.EventuallyEq, ae_iff, coeffMeasure_eq_prod]
  apply measure_prod_null_of_ae_null
  rw [Measure.ae_count_iff]
  exact hfiber

/-- The tested pairing respects almost-everywhere equality in its coefficient-field slot. -/
theorem coeffTestPairing_congr_right (psi : CoeffSchwartzTest d)
    {a b : MixedCoeffField d d}
    (h : mixedCoeffUncurry a =ᵐ[coeffMeasure d d] mixedCoeffUncurry b) :
    coeffTestPairing psi a = coeffTestPairing psi b := by
  rw [coeffTestPairing, coeffTestPairing]
  exact integral_congr_ae (h.fun_comp fun z => star (mixedCoeffUncurry psi.toCoeff z) * z)

/-- Integration by parts in one velocity-frequency coordinate, in the conjugate-first-slot
convention used by `coeffTestPairing`.  The three integrability assumptions are exactly the three
products in Mathlib's boundary-free line-derivative theorem. -/
theorem integral_star_mul_fderiv_coord_eq_neg
    {f g : EuclideanSpace ℝ (Fin d) → ℂ} (j : Fin d)
    (hdfg : Integrable (fun eta => star (fderiv ℝ f eta
      (EuclideanSpace.single j (1 : ℝ))) * g eta))
    (hfdg : Integrable (fun eta => star (f eta) * fderiv ℝ g eta
      (EuclideanSpace.single j (1 : ℝ))))
    (hfg : Integrable (fun eta => star (f eta) * g eta))
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    (∫ eta, star (f eta) * fderiv ℝ g eta
        (EuclideanSpace.single j (1 : ℝ)))
      = -∫ eta, star (fderiv ℝ f eta (EuclideanSpace.single j (1 : ℝ))) * g eta := by
  have hdfg' : Integrable (fun eta => fderiv ℝ (fun xi => star (f xi)) eta
      (EuclideanSpace.single j (1 : ℝ)) * g eta) := by
    simpa only [fderiv_star, ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, starL'_apply] using hdfg
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun eta => star (f eta)) (g := g)
    (v := EuclideanSpace.single j (1 : ℝ)) hdfg' hfdg hfg
    (fun _ _ => hf.star.differentiableAt) (fun _ _ => hg.differentiableAt)
  simpa only [fderiv_star, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, starL'_apply] using hibp

/-- A regularized retained hierarchy satisfies the one-step naming identity after testing.

The sign is `+i`: solving `∂_j a_beta = i a_(beta+e_j)` for the upper moment contributes `-i`,
and integration by parts contributes the second minus sign. -/
theorem EpsilonLimitSetup.regMoment_test_naming_step {P : LDParameters d}
    (D : EpsilonLimitSetup P) (psi : CoeffSchwartzTest d)
    (t : Set.Icc (0 : ℝ) D.T) {eps : ℝ} (heps : 0 < eps)
    {beta : Fin d → ℕ} (j : Fin d)
    (hstep : beta + Pi.single j (1 : ℕ) ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    coeffTestPairing psi ((D.S eps).a t (beta + Pi.single j (1 : ℕ)))
      = Complex.I * coeffTestPairing (psi.coordDeriv j) ((D.S eps).a t beta) := by
  classical
  rw [coeffTestPairing_apply, coeffTestPairing_apply]
  apply Finset.sum_congr rfl
  intro k hk
  have htI : (t : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr t.property.1
  have hbeta : beta ∈ multiIndexLeDeg d (Nat.floor P.m) := by
    rw [mem_multiIndexLeDeg] at hstep ⊢
    rw [sum_multiIndex_add_single] at hstep
    omega
  have hsm0 := (D.C eps heps).hareg t htI k
  have hsmb := contDiff_moment_fibre ((D.S eps).hvel t) hsm0 hbeta k
  have hsmstep := contDiff_moment_fibre ((D.S eps).hvel t) hsm0 hstep k
  have hsmbE : ContDiff ℝ ∞ (fun eta : EuclideanSpace ℝ (Fin d) =>
      (D.S eps).a t beta k eta) := by
    simpa only [xToEuclidean_euclideanToX] using hsmb.comp (piLpCLE d).contDiff
  have hsmstepE : ContDiff ℝ ∞ (fun eta : EuclideanSpace ℝ (Fin d) =>
      (D.S eps).a t (beta + Pi.single j (1 : ℕ)) k eta) := by
    simpa only [xToEuclidean_euclideanToX] using hsmstep.comp (piLpCLE d).contDiff
  have hderE : ∀ eta : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun xi => (D.S eps).a t beta k xi) eta
          (EuclideanSpace.single j (1 : ℝ))
        = Complex.I * (D.S eps).a t (beta + Pi.single j (1 : ℕ)) k eta := by
    intro eta
    have hpull := congrFun (coordDerivX_pullback j hsmbE.differentiable)
      (euclideanToX eta)
    have hname := congrFun
      (coordDerivX_moment ((D.S eps).hvel t) hsm0 j hstep k) (euclideanToX eta)
    rw [hpull] at hname
    simpa only [coordDerivE, xToEuclidean_euclideanToX] using hname
  have hraw :
      (∫ eta, star (psi.fiber k eta) * (D.S eps).a t
          (beta + Pi.single j (1 : ℕ)) k eta)
        = Complex.I * ∫ eta, star (fderiv ℝ (psi.fiber k) eta
            (EuclideanSpace.single j (1 : ℝ))) * (D.S eps).a t beta k eta := by
    -- Both named fibres are in `L²`; a Schwartz fibre and its derivative are in every `Lᵖ`.
    -- Hölder supplies precisely the three `L¹` products consumed by integration by parts.
    have hb2 : MemLp ((D.S eps).a t beta k) 2 volume :=
      memLp_fiber _ (memLp_two_of_weightedCoeffSq_zero_ne_top ((D.S eps).hmeas t beta)
        ((D.C eps heps).hfin_zero_lin htI hbeta)) k
        ((D.C eps heps).hmeasfib t htI beta k)
    have hs2 : MemLp ((D.S eps).a t (beta + Pi.single j (1 : ℕ)) k) 2 volume :=
      memLp_fiber _ (memLp_two_of_weightedCoeffSq_zero_ne_top
        ((D.S eps).hmeas t (beta + Pi.single j (1 : ℕ)))
        ((D.C eps heps).hfin_zero_lin htI hstep)) k
        ((D.C eps heps).hmeasfib t htI _ k)
    have hp2 : MemLp (psi.fiber k) 2 volume := (psi.fiber k).memLp 2
    have hdp2 : MemLp (fun eta => fderiv ℝ (psi.fiber k) eta
        (EuclideanSpace.single j (1 : ℝ))) 2 volume :=
      (∂_{EuclideanSpace.single j (1 : ℝ)} (psi.fiber k)).memLp 2
    have hp2star : MemLp (fun eta => star (psi.fiber k eta)) 2 volume :=
      hp2.continuousLinearMap_comp (starL' ℝ ℂ)
    have hdp2star : MemLp (fun eta => star (fderiv ℝ (psi.fiber k) eta
        (EuclideanSpace.single j (1 : ℝ)))) 2 volume :=
      hdp2.continuousLinearMap_comp (starL' ℝ ℂ)
    have hfg := hp2star.integrable_mul hb2
    have hdfg := hdp2star.integrable_mul hb2
    have hfdg := hp2star.integrable_mul hs2
    have hibp := integral_star_mul_fderiv_coord_eq_neg j hdfg hfdg hfg
      (psi.fiber k).smooth.differentiable
      hsmbE.differentiable
    simp_rw [hderE] at hibp
    have hI : Complex.I * (∫ eta, star (psi.fiber k eta) *
        (D.S eps).a t (beta + Pi.single j (1 : ℕ)) k eta)
        = -(∫ eta, star (fderiv ℝ (psi.fiber k) eta
            (EuclideanSpace.single j (1 : ℝ))) * (D.S eps).a t beta k eta) := by
      simpa [mul_assoc, mul_left_comm, integral_const_mul] using hibp
    calc
      (∫ eta, star (psi.fiber k eta) *
          (D.S eps).a t (beta + Pi.single j (1 : ℕ)) k eta)
          = (-Complex.I) * (Complex.I * (∫ eta, star (psi.fiber k eta) *
              (D.S eps).a t (beta + Pi.single j (1 : ℕ)) k eta)) := by ring
      _ = (-Complex.I) * (-(∫ eta, star (fderiv ℝ (psi.fiber k) eta
              (EuclideanSpace.single j (1 : ℝ))) * (D.S eps).a t beta k eta)) := by rw [hI]
      _ = Complex.I * ∫ eta, star (fderiv ℝ (psi.fiber k) eta
              (EuclideanSpace.single j (1 : ℝ))) * (D.S eps).a t beta k eta := by ring
  simpa [CoeffSchwartzTest.coordDeriv_toCoeff_apply, hraw]

/-- The full retained one-step velocity-moment naming identity for the canonical epsilon limit,
expressed against finite-mode Schwartz tests. -/
theorem EpsilonLimitSetup.limitMoment_test_naming {P : LDParameters d}
    (D : EpsilonLimitSetup P) (psi : CoeffSchwartzTest d)
    (t : Set.Icc (0 : ℝ) D.T) {beta : Fin d → ℕ} (j : Fin d)
    (hstep : beta + Pi.single j (1 : ℕ) ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    coeffTestPairing psi (D.limitMoment t (beta + Pi.single j (1 : ℕ)))
      = Complex.I * coeffTestPairing (psi.coordDeriv j) (D.limitMoment t beta) := by
  have hbeta : beta ∈ multiIndexLeDeg d (Nat.floor P.m) := by
    rw [mem_multiIndexLeDeg] at hstep ⊢
    rw [sum_multiIndex_add_single] at hstep
    omega
  have hupper := D.regMoment_test_tendsto psi t hstep
  have hlower := (D.regMoment_test_tendsto (psi.coordDeriv j) t hbeta).const_mul Complex.I
  exact tendsto_nhds_unique hupper
    (hlower.congr' (Filter.Eventually.of_forall fun n =>
      (D.regMoment_test_naming_step psi t (positiveScaleSeq_pos n) j hstep).symm))

/-- Two canonical retained limit hierarchies with the same zeroth member have the same member at
every retained multi-index.  The induction uses only the weak one-step naming identity and
finite-mode Schwartz separation; no top-order pointwise limit or uniqueness theorem enters. -/
theorem EpsilonLimitSetup.limitMoment_eq_ae_of_zero_eq_ae {P : LDParameters d}
    (D E : EpsilonLimitSetup P) (tD : Set.Icc (0 : ℝ) D.T)
    (tE : Set.Icc (0 : ℝ) E.T)
    (hzero : mixedCoeffUncurry (D.limitMoment tD 0)
      =ᵐ[coeffMeasure d d] mixedCoeffUncurry (E.limitMoment tE 0))
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    mixedCoeffUncurry (D.limitMoment tD alpha)
      =ᵐ[coeffMeasure d d] mixedCoeffUncurry (E.limitMoment tE alpha) := by
  classical
  induction n : (∑ i, alpha i) using Nat.strong_induction_on generalizing alpha with
  | h n ih =>
    by_cases hn : n = 0
    · have ha0 : alpha = 0 := by
        funext i
        have hi := Finset.sum_eq_zero_iff.mp (hn ▸ n) i (Finset.mem_univ i)
        simpa using hi
      simpa [ha0] using hzero
    · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      let beta : Fin d → ℕ := alpha - Pi.single j (1 : ℕ)
      have hsplit : beta + Pi.single j (1 : ℕ) = alpha := by
        funext i
        by_cases hij : i = j
        · subst i
          simp [beta]
          omega
        · simp [beta, Pi.single_eq_of_ne hij]
      have hbetaSum : (∑ i, beta i) < n := by
        have hs := sum_multiIndex_add_single beta j
        rw [hsplit, n] at hs
        omega
      have hbeta : beta ∈ multiIndexLeDeg d (Nat.floor P.m) := by
        rw [mem_multiIndexLeDeg] at halpha ⊢
        have hs := sum_multiIndex_add_single beta j
        rw [hsplit] at hs
        omega
      have ihbeta := ih (∑ i, beta i) hbetaSum beta hbeta rfl
      have htest : ∀ psi : CoeffSchwartzTest d,
          coeffTestPairing psi (D.limitMoment tD alpha)
            = coeffTestPairing psi (E.limitMoment tE alpha) := by
        intro psi
        have hD := D.limitMoment_test_naming psi tD j (hsplit ▸ halpha)
        have hE := E.limitMoment_test_naming psi tE j (hsplit ▸ halpha)
        rw [hsplit] at hD hE
        rw [hD, hE]
        congr 1
        exact coeffTestPairing_congr_right ihbeta
      have hDmeas := D.limitMoment_aestronglyMeasurable tD alpha
      have hEmeas := E.limitMoment_aestronglyMeasurable tE alpha
      have hDfin := weightedCoeffSq_ne_top_of_exponent_le
        (D.C (positiveScaleSeq 0) (positiveScaleSeq_pos 0)).hq0.pos.le _
        (D.limitMoment_weightedCoeffSq_ne_top tD halpha)
      have hEfin := weightedCoeffSq_ne_top_of_exponent_le
        (E.C (positiveScaleSeq 0) (positiveScaleSeq_pos 0)).hq0.pos.le _
        (E.limitMoment_weightedCoeffSq_ne_top tE halpha)
      exact mixedCoeff_ae_eq_of_forall_coeffTestPairing_eq
        (by simpa only [MixedCoeffL2, weightedCoeffSq_zero] using hDfin)
        (by simpa only [MixedCoeffL2, weightedCoeffSq_zero] using hEfin)
        (fun k => aestronglyMeasurable_slice_of_coeffMeasure hDmeas k)
        (fun k => aestronglyMeasurable_slice_of_coeffMeasure hEmeas k) htest

end
end Limit
end LandauDamping
