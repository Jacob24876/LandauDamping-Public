import LandauDamping.Limit.EpsilonLimit.HkmClass.LimitMembership
import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonUniqueness
import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentWeakNaming

/-!
# Uniqueness of independently constructed finite-horizon limits

Two epsilon-limit setups with the same potential, equilibrium, class parameters and canonical
initial coefficients are compared on the minimum of their horizons.  Each limit is put directly
in the low-order horizon class using its public Schwartz equilibrium; no reference competitor,
common regularized family, or pairwise energy licence is assumed.
Source implementation; Lean validation deferred.
-/

namespace LandauDamping
namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

noncomputable section
variable {d : ℕ}

/-- Continuous fibres turn coefficient-product almost-everywhere equality into equality of the
chosen mixed-coefficient representatives. -/
theorem mixedCoeff_eq_of_ae_eq_of_continuous {a b : MixedCoeffField d d}
    (ha : ∀ k : LatticeVec d, Continuous (a k))
    (hb : ∀ k : LatticeVec d, Continuous (b k))
    (h : mixedCoeffUncurry a =ᵐ[coeffMeasure d d] mixedCoeffUncurry b) : a = b := by
  funext k
  have hp : ∀ᵐ p ∂(Measure.count : Measure (LatticeVec d)).prod volume,
      a p.1 p.2 = b p.1 p.2 := by
    simpa only [coeffMeasure_eq_prod, mixedCoeffUncurry_apply] using h
  have hma : Measurable (fun p : LatticeVec d × EuclideanSpace ℝ (Fin d) => a p.1 p.2) :=
    measurable_from_prod_countable_right fun j => (ha j).measurable
  have hmb : Measurable (fun p : LatticeVec d × EuclideanSpace ℝ (Fin d) => b p.1 p.2) :=
    measurable_from_prod_countable_right fun j => (hb j).measurable
  have hmeas : MeasurableSet {p : LatticeVec d × EuclideanSpace ℝ (Fin d) |
      a p.1 p.2 = b p.1 p.2} := hma.measurableSet_eq hmb
  have haeae : ∀ᵐ k ∂(Measure.count : Measure (LatticeVec d)),
      ∀ᵐ eta ∂volume, a k eta = b k eta :=
    (ae_prod_iff_ae_ae hmeas).mp hp
  have hk : ∀ᵐ eta ∂volume, a k eta = b k eta := by
    rw [Measure.ae_count_iff] at haeae
    exact haeae k
  exact MeasureTheory.eq_of_ae_eq hk (ha k) (hb k)

/-- Independently constructed finite-horizon limits agree in their zeroth coefficient almost
everywhere on the common horizon.  The only initial-data input is equality of the canonical
low-order initial coefficient family; all analytic comparison licences are derived internally. -/
theorem EpsilonLimitEquationSetup.limitCoeff_eq_on_overlap
    {P : LDParameters d} (D E : EpsilonLimitEquationSetup P)
    (hm : d + 4 ≤ Nat.floor P.m)
    {lam lam0 : ℝ} (hlam : 0 < lam) (hlt : lam < lam0)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hanalytic : AnalyticProfileL2 (momentTraceOrder d + 1) lam0 (schwartzProfile g))
    (hf0D : D.toEpsilonLimitSetup.f0 = analyticMomentFamilyOfSchwartz g)
    (hf0E : E.toEpsilonLimitSetup.f0 = analyticMomentFamilyOfSchwartz g)
    (hW : E.toEpsilonLimitSetup.W = D.toEpsilonLimitSetup.W)
    (hq0 : E.toEpsilonLimitSetup.q0 = D.toEpsilonLimitSetup.q0)
    (hCW : E.toEpsilonLimitSetup.C_W = D.toEpsilonLimitSetup.C_W)
    (hgamma : E.toEpsilonLimitSetup.gamma = D.toEpsilonLimitSetup.gamma)
    (hN : E.toEpsilonLimitSetup.N = D.toEpsilonLimitSetup.N)
    (hconjD : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
      (D.toEpsilonLimitSetup.S eps).a t 0 (-k) (-eta) =
        (starRingEnd ℂ) ((D.toEpsilonLimitSetup.S eps).a t 0 k eta))
    (hconjE : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
      (E.toEpsilonLimitSetup.S eps).a t 0 (-k) (-eta) =
        (starRingEnd ℂ) ((E.toEpsilonLimitSetup.S eps).a t 0 k eta))
    {f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (hinitD : ∀ eps : ℝ, 0 < eps → ∀ alpha ∈ multiIndexLeDeg d (momentTraceOrder d),
      (D.toEpsilonLimitSetup.S eps).a 0 alpha = f_in alpha)
    (hinitE : ∀ eps : ℝ, 0 < eps → ∀ alpha ∈ multiIndexLeDeg d (momentTraceOrder d),
      (E.toEpsilonLimitSetup.S eps).a 0 alpha = f_in alpha) :
    (∀ t ∈ Set.Icc (0 : ℝ)
        (min D.toEpsilonLimitSetup.T E.toEpsilonLimitSetup.T),
      D.toEpsilonLimitSetup.limitMomentRep 0 t =
        E.toEpsilonLimitSetup.limitMomentRep 0 t) ∧
    (∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ)
        (min D.toEpsilonLimitSetup.T E.toEpsilonLimitSetup.T)),
      ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        mixedCoeffUncurry (D.toEpsilonLimitSetup.limitMoment
          ⟨t, ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩ alpha)
          =ᵐ[coeffMeasure d d]
        mixedCoeffUncurry (E.toEpsilonLimitSetup.limitMoment
          ⟨t, ⟨ht.1, ht.2.trans (min_le_right _ _)⟩⟩ alpha)) := by
  classical
  let n := momentTraceOrder d
  have hn : (d : ℝ) / 2 < (n : ℝ) := by
    have hnat := lt_two_mul_momentTraceOrder d
    have hcast : (d : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hnat
    linarith
  have htrace : d < 2 * n := lt_two_mul_momentTraceOrder d
  have hbudget : n + 2 + n ≤ Nat.floor P.m := by
    simpa only [n] using momentTraceOrder_double_add_two_le hm
  obtain ⟨UD, hUDa, hUDf0, CUD, henvD⟩ :=
    D.exists_unregClassOn_limit_of_schwartz htrace hn hbudget hlam hlt g
      hanalytic hf0D hconjD
  obtain ⟨UE, hUEa, hUEf0, CUE, henvE⟩ :=
    E.exists_unregClassOn_limit_of_schwartz htrace hn hbudget hlam hlt g
      hanalytic hf0E hconjE
  rw [hW, hq0, hCW, hgamma, hN] at UE CUE
  let T := min D.toEpsilonLimitSetup.T E.toEpsilonLimitSetup.T
  have hT : 0 ≤ T := le_min D.toEpsilonLimitSetup.hT0 E.toEpsilonLimitSetup.hT0
  have hTD : T ≤ D.toEpsilonLimitSetup.T := min_le_left _ _
  have hTE : T ≤ E.toEpsilonLimitSetup.T := min_le_right _ _
  let VD := UD.restrictHorizon hT hTD
  let VE := UE.restrictHorizon hT hTE
  let CD0 := CUD.restrictHorizon hT hTD
  let CE0 := CUE.restrictHorizon hT hTE
  let MD := max
    (max D.toEpsilonLimitSetup.M
      (limitHorizonClassBound P D.toEpsilonLimitSetup.q0 n n D.toEpsilonLimitSetup))
    (xmidNorm (momentOrderParameters P n hn) D.toEpsilonLimitSetup.q0
      (fun a => mixedCoeffUncurry (D.toEpsilonLimitSetup.f0 a)))
  let ME := max
    (max E.toEpsilonLimitSetup.M
      (limitHorizonClassBound P E.toEpsilonLimitSetup.q0 n n E.toEpsilonLimitSetup))
    (xmidNorm (momentOrderParameters P n hn) E.toEpsilonLimitSetup.q0
      (fun a => mixedCoeffUncurry (E.toEpsilonLimitSetup.f0 a)))
  let M := max MD ME
  let CD := CD0.monoSize (show MD ≤ M from le_max_left _ _)
  let CE := CE0.monoSize (show ME ≤ M from le_max_right _ _)
  let SD := limitPolynomialEnvelopeConst P n D.toEpsilonLimitSetup.M
    D.toEpsilonLimitSetup.T (uniqSigma D.toEpsilonLimitSetup.q0 d)
  let SE := limitPolynomialEnvelopeConst P n E.toEpsilonLimitSetup.M
    E.toEpsilonLimitSetup.T (uniqSigma D.toEpsilonLimitSetup.q0 d)
  let S := max SD SE
  have henvDT : HasPolynomialEnvelopeOn VD.a T
      (uniqSigma D.toEpsilonLimitSetup.q0 d) S n := by
    intro t ht alpha halpha k eta
    exact (henvD t ⟨ht.1, ht.2.trans hTD⟩ alpha halpha k eta).trans
      (le_max_left SD SE)
  have henvET : HasPolynomialEnvelopeOn VE.a T
      (uniqSigma D.toEpsilonLimitSetup.q0 d) S n := by
    intro t ht alpha halpha k eta
    rw [← hq0]
    exact (henvE t ⟨ht.1, ht.2.trans hTE⟩ alpha halpha k eta).trans
      (le_max_right SD SE)
  let RD := D.toEpsilonLimitSetup.C 1 one_pos
  let Fc := Csup d n 0 0 (D.toEpsilonLimitSetup.q0 + 1) * D.toEpsilonLimitSetup.M
  have hf0env : ∀ alpha ∈ multiIndexLeDeg d n, ∀ k eta,
      mixedBracket k eta ^ (D.toEpsilonLimitSetup.q0 + 1) * ‖VD.f0 alpha k eta‖ ≤ Fc := by
    intro alpha halpha k eta
    simpa only [VD, UnregProfileSolutionOn.restrictHorizon, hUDf0, Fc] using
      RD.envBound_f0_moment htrace (by rw [mem_multiIndexLeDeg] at halpha; omega) k eta
  have hsig : 0 ≤ uniqSigma D.toEpsilonLimitSetup.q0 d := by
    unfold uniqSigma
    have := RD.hq0.pos
    positivity
  have hS : 0 ≤ S :=
    (limitPolynomialEnvelopeConst_pos P htrace D.toEpsilonLimitSetup.M_nonneg hsig).le.trans
      (le_max_left SD SE)
  have hFc : 0 ≤ Fc := mul_nonneg (Csup_pos d n htrace 0 0
    (D.toEpsilonLimitSetup.q0 + 1)).le D.toEpsilonLimitSetup.M_nonneg
  have hf0VE : VD.f0 = VE.f0 := by
    simp only [VD, VE, UnregProfileSolutionOn.restrictHorizon, hUDf0, hUEf0]
    exact hf0D.trans hf0E.symm
  have hinitRepD : ∀ alpha ∈ multiIndexLeDeg d n,
      D.toEpsilonLimitSetup.limitMomentRep alpha 0 = f_in alpha := by
    intro alpha halpha
    funext k eta
    have hlim := D.toEpsilonLimitSetup.regMoment_tendsto_limitMomentRep htrace
      ⟨le_rfl, D.toEpsilonLimitSetup.hT0⟩
      (by rw [mem_multiIndexLeDeg] at halpha; omega) k eta
    apply tendsto_nhds_unique hlim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with eps heps
    exact congrFun (congrFun (hinitD eps heps alpha halpha) k) eta |>.symm
  have hinitRepE : ∀ alpha ∈ multiIndexLeDeg d n,
      E.toEpsilonLimitSetup.limitMomentRep alpha 0 = f_in alpha := by
    intro alpha halpha
    funext k eta
    have hlim := E.toEpsilonLimitSetup.regMoment_tendsto_limitMomentRep htrace
      ⟨le_rfl, E.toEpsilonLimitSetup.hT0⟩
      (by rw [mem_multiIndexLeDeg] at halpha; omega) k eta
    apply tendsto_nhds_unique hlim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with eps heps
    exact congrFun (congrFun (hinitE eps heps alpha halpha) k) eta |>.symm
  have hzero : ∀ alpha ∈ multiIndexLeDeg d n, VD.a 0 alpha = VE.a 0 alpha := by
    intro alpha halpha
    simpa only [VD, VE, UnregProfileSolutionOn.restrictHorizon, hUDa, hUEa] using
      (hinitRepD alpha halpha).trans (hinitRepE alpha halpha).symm
  have hu := unregOn_uniqueness_of_envelopes (momentOrderParameters P n hn)
    VD VE CD CE hT hf0VE hS hFc henvDT henvET hf0env hzero
  have hzeroOverlap : ∀ t ∈ Set.Icc (0 : ℝ) T,
      mixedCoeffUncurry (D.toEpsilonLimitSetup.limitMomentRep 0 t)
        =ᵐ[coeffMeasure d d]
          mixedCoeffUncurry (E.toEpsilonLimitSetup.limitMomentRep 0 t) := by
    intro t ht
    simpa only [n, VD, VE, UnregProfileSolutionOn.restrictHorizon, hUDa, hUEa,
      floor_momentOrderParameters_m] using
        hu t ht 0 (zero_mem_multiIndexLeDeg d n)
  constructor
  · intro t ht
    apply mixedCoeff_eq_of_ae_eq_of_continuous
    · intro k
      exact D.toEpsilonLimitSetup.continuous_limitMomentRep_freq htrace
        ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ (by omega) k
    · intro k
      exact E.toEpsilonLimitSetup.continuous_limitMomentRep_freq htrace
        ⟨ht.1, ht.2.trans (min_le_right _ _)⟩ (by omega) k
    · exact hzeroOverlap t (by simpa only [T] using ht)
  · intro t ht alpha halpha
    let tD : Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T :=
      ⟨t, ht.1, ht.2.trans (min_le_left _ _)⟩
    let tE : Set.Icc (0 : ℝ) E.toEpsilonLimitSetup.T :=
      ⟨t, ht.1, ht.2.trans (min_le_right _ _)⟩
    have hrep := hzeroOverlap t (by simpa only [T] using ht)
    have hDcanon : mixedCoeffUncurry (D.toEpsilonLimitSetup.limitMomentRep 0 t)
        =ᵐ[coeffMeasure d d]
          mixedCoeffUncurry (D.toEpsilonLimitSetup.limitMoment tD 0) := by
      rw [D.toEpsilonLimitSetup.limitMomentRep_zero htrace (by omega) tD.property]
      have h := D.toEpsilonLimitSetup.limitCoeffRep_ae_eq_xlowCoeffRep tD.property
      rw [← D.toEpsilonLimitSetup.limitMoment_of_mem tD
        (zero_mem_multiIndexLeDeg d (Nat.floor P.m))] at h
      exact h
    have hEcanon : mixedCoeffUncurry (E.toEpsilonLimitSetup.limitMomentRep 0 t)
        =ᵐ[coeffMeasure d d]
          mixedCoeffUncurry (E.toEpsilonLimitSetup.limitMoment tE 0) := by
      rw [E.toEpsilonLimitSetup.limitMomentRep_zero htrace (by omega) tE.property]
      have h := E.toEpsilonLimitSetup.limitCoeffRep_ae_eq_xlowCoeffRep tE.property
      rw [← E.toEpsilonLimitSetup.limitMoment_of_mem tE
        (zero_mem_multiIndexLeDeg d (Nat.floor P.m))] at h
      exact h
    have hcanonicalZero := hDcanon.symm.trans (hrep.trans hEcanon)
    simpa only [tD, tE] using
      D.toEpsilonLimitSetup.limitMoment_eq_ae_of_zero_eq_ae E.toEpsilonLimitSetup
        tD tE hcanonicalZero halpha

end
end Limit
end LandauDamping
