import LandauDamping.Book.PublicAssembly.IndependentTheorem
import LandauDamping.Limit.DatumBridge.GaussianDatum
import LandauDamping.Limit.DatumBridge.InitialTrace
import LandauDamping.Physical.SourcePhysicalMomentIdentity
import LandauDamping.Book.Independent.SourceShearContinuity
import LandauDamping.Book.Independent.SourceLp
import LandauDamping.Book.Independent.SourceDatumScale

/-! # A concrete nonzero datum for the independent public theorem

The witness is deliberately concrete: dimension one, zero interaction potential, a small real
Gaussian equilibrium, and a small velocity-odd Gaussian perturbation.  Spatial homogeneity makes
the field vanish, but neither datum is zero; the perturbation has zero total mass by velocity
oddness.  The full conclusion still comes from `thm_MV_public_implies_independent`.
-/

namespace LandauDamping
namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

/-- The sole first-order multi-index in dimension one. -/
def firstIndexOne : Fin 1 → ℕ := fun _ => 1

/-- The homogeneous velocity-odd Gaussian perturbation before its final small scaling. -/
def oddGaussianSchwartz : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ :=
  velMomentSchwartz firstIndexOne (velocityDilateInv (physicalGaussianWitness 1 1))

def oddGaussianDatum : X 1 → EuclideanSpace ℝ (Fin 1) → ℂ :=
  fun _ v => oddGaussianSchwartz v

/-- The canonical source coefficients of the odd Gaussian. -/
def oddGaussianCoeff : (Fin 1 → ℕ) → MixedCoeffField 1 1 :=
  fun alpha => IndepMV.physicalMomentCoeff (physCompetitorFamily oddGaussianDatum) alpha

/-- The strong physical datum bundle for the odd Gaussian, at an auxiliary radius twice the
source radius. -/
theorem physicalInitialDatum_oddGaussian :
    PhysicalInitialDatum 4 4 (1 / 2) (fun N => gaussianPhysBudget 1 4 4 (1 / 2) 1
      (N + 1)) oddGaussianDatum := by
  have hbase : PhysicalInitialDatum 4 4 (1 / 2)
      (gaussianPhysBudget 1 4 4 (1 / 2) 1) (gaussianPhysDatum 1 1) := by
    exact physicalInitialDatum_gaussian (d := 1) (by norm_num) (by norm_num) (by norm_num) 1
  have hshift := hbase.momentShift firstIndexOne
  convert hshift using 1
  funext x v
  rw [oddGaussianDatum, oddGaussianSchwartz, velMomentSchwartz_apply]
  rfl

/-- Every retained odd-Gaussian coefficient has joint Gevrey decay at the auxiliary radius. -/
theorem hasMixedGevreyDecay_oddGaussianCoeff (alpha : Fin 1 → ℕ) :
    HasMixedGevreyDecay (oddGaussianCoeff alpha)
      (physDatumConst 1 4 4 (1 / 2)
        (fun N => gaussianPhysBudget 1 4 4 (1 / 2) 1 (N + 1)) (∑ i, alpha i))
      4 (1 / 2) := by
  let D := physicalInitialDatum_oddGaussian
  have hraw : HasMixedGevreyDecay (physCompetitorFamily oddGaussianDatum alpha)
      (physDatumConst 1 4 4 (1 / 2)
        (fun N => gaussianPhysBudget 1 4 4 (1 / 2) 1 (N + 1)) (∑ i, alpha i))
      4 (1 / 2) := by
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · exact fun k => D.continuous_momentFibre alpha k
    · intro k eta
      have hg := D.gevBound alpha k eta
      have hexp : 0 < Real.exp (4 * mixedBracket k eta ^ (1 / 2 : ℝ)) := Real.exp_pos _
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hexp]
      simpa only [mul_comm] using hg
  simpa only [oddGaussianCoeff, IndepMV.physicalMomentCoeff] using
    IndepMV.Limit.HasMixedGevreyDecay.const_mul_of_norm_one hraw
      ((-1 : ℂ) ^ (∑ i, alpha i)) (by simp)

/-- The unscaled odd Gaussian is an independent finite source datum at the public source radius. -/
theorem sourceDatum_oddGaussian :
    IndepMV.SourceDatum 8 2 (1 / 2) oddGaussianDatum oddGaussianCoeff := by
  let D := physicalInitialDatum_oddGaussian
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact D.hclass.contDiff_infty
  · intro i x v
    rfl
  · intro alpha halpha
    have hcoeff : oddGaussianCoeff alpha = IndepMV.physicalMomentCoeff
        (analyticMomentFamilyOfSchwartz (velocityDilate oddGaussianSchwartz)) alpha := by
      simp only [oddGaussianCoeff]
      rw [show oddGaussianDatum = (fun _ : X 1 => fun v => oddGaussianSchwartz v) from rfl,
        physCompetitorFamily_schwartz]
    rw [hcoeff]
    exact IndepMV.isMixedSynthesis_physicalEquilibriumMoment oddGaussianSchwartz alpha
  · intro alpha halpha
    have hdec := hasMixedGevreyDecay_oddGaussianCoeff alpha
    convert IndepMV.Limit.HasMixedGevreyDecay.finiteGevreyCoeff_half hdec using 1
    all_goals norm_num
  · intro x v
    change (starRingEnd ℂ) (oddGaussianDatum x v) = oddGaussianDatum x v
    simp only [oddGaussianDatum, oddGaussianSchwartz, velMomentSchwartz_apply,
      firstIndexOne, velMonomial, Fin.prod_univ_one]
    rw [velocityDilateInv, SchwartzMap.smul_apply, SchwartzMap.compCLM_apply]
    simp only [Function.comp_apply, physicalGaussianWitness_apply]
    rw [physicalGaussian_apply]
    simp only [smul_eq_mul, pow_one, map_mul, Complex.conj_ofReal]

/-- Negating velocity changes the sign of the odd Gaussian. -/
theorem oddGaussianSchwartz_neg (v : EuclideanSpace ℝ (Fin 1)) :
    oddGaussianSchwartz (-v) = -oddGaussianSchwartz v := by
  simp only [oddGaussianSchwartz]
  rw [velMomentSchwartz_apply, velMomentSchwartz_apply]
  have hmono : CylinderFourier.velMonomial firstIndexOne (-v) =
      -CylinderFourier.velMonomial firstIndexOne v := by
    simp [CylinderFourier.velMonomial, firstIndexOne]
  rw [hmono]
  have heven : velocityDilateInv (physicalGaussianWitness 1 1) (-v) =
      velocityDilateInv (physicalGaussianWitness 1 1) v := by
    simp only [velocityDilateInv, SchwartzMap.smul_apply, SchwartzMap.compCLM_apply,
      Function.comp_apply]
    congr 1
    rw [physicalGaussianWitness_apply, physicalGaussianWitness_apply,
      physicalGaussian_apply, physicalGaussian_apply]
    simp only [smul_neg, norm_neg]
  rw [heven]
  ring

/-- The odd Gaussian has zero velocity integral. -/
theorem integral_oddGaussianSchwartz_eq_zero :
    ∫ v : EuclideanSpace ℝ (Fin 1), oddGaussianSchwartz v = 0 := by
  have hreindex := (Measure.measurePreserving_neg
    (volume : Measure (EuclideanSpace ℝ (Fin 1)))).integral_comp measurableEmbedding_neg
      oddGaussianSchwartz
  have hneg : (∫ v : EuclideanSpace ℝ (Fin 1), oddGaussianSchwartz (-v)) =
      -(∫ v : EuclideanSpace ℝ (Fin 1), oddGaussianSchwartz v) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall oddGaussianSchwartz_neg), integral_neg]
  rw [hneg] at hreindex
  exact CharZero.neg_eq_self_iff.mp hreindex

/-- The perturbation has the exact zero total mass required by the public theorem. -/
theorem oddGaussianDatum_zeroMass : IndepMV.HasZeroTotalMass oddGaussianDatum := by
  have hint : Integrable (Function.uncurry oddGaussianDatum) (physProdMeasure 1) :=
    sourceDatum_oddGaussian.integrable (by norm_num) (by norm_num) (q := 1) (by norm_num)
      (by norm_num)
  apply (IndepMV.hasZeroTotalMass_iff_zero_coeff hint).2
  change physCoeff (fun _ : X 1 => fun v => oddGaussianSchwartz v) 0 0 = 0
  rw [physCoeff_const_position_zero, velocityAnalysis_def]
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one,
    integral_oddGaussianSchwartz_eq_zero, mul_zero]

def oneVelocity : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))

theorem oddGaussianDatum_ne_zero : oddGaussianDatum ≠ 0 := by
  intro hz
  have hzero := congrFun (congrFun hz (0 : X 1)) oneVelocity
  have hbase : velocityDilateInv (physicalGaussianWitness 1 1) oneVelocity ≠ 0 := by
    rw [velocityDilateInv, SchwartzMap.smul_apply, SchwartzMap.compCLM_apply]
    simp only [Function.comp_apply, physicalGaussianWitness_apply, physicalGaussian_apply,
      smul_eq_mul]
    apply mul_ne_zero
    · exact_mod_cast (inv_ne_zero (by positivity : (2 * Real.pi) ^ (1 : ℕ) ≠ 0))
    · norm_num
      exact_mod_cast
        (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _).ne'
  rw [oddGaussianDatum, oddGaussianSchwartz, velMomentSchwartz_apply] at hzero
  have hmono : CylinderFourier.velMonomial firstIndexOne oneVelocity = 1 := by
    simp [CylinderFourier.velMonomial, firstIndexOne, oneVelocity]
  rw [hmono, one_mul] at hzero
  exact hbase hzero

/-! ## The small nonzero equilibrium -/

def concreteEquilibriumScale (B : ℝ) : ℝ :=
  B / (1 + physicalMomentSum 8 3 (gaussianMomentFamily 1))

theorem concreteEquilibriumScale_pos {B : ℝ} (hB : 0 < B) :
    0 < concreteEquilibriumScale B := by
  exact div_pos hB (by
    have := physicalMomentSum_nonneg 8 3 (gaussianMomentFamily 1)
    linarith)

def concreteEquilibrium (B : ℝ) : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ :=
  velocityDilateInv (physicalGaussianWitness 1 (concreteEquilibriumScale B))

def concreteEquilibriumCoeff (B : ℝ) :
    (Fin 1 → ℕ) → EuclideanSpace ℝ (Fin 1) → ℂ :=
  fun alpha eta => IndepMV.physicalMomentCoeff
    (scaledGaussianMomentFamily 1 (concreteEquilibriumScale B)) alpha 0 eta

theorem concreteEquilibrium_ne_zero {B : ℝ} (hB : 0 < B) :
    concreteEquilibrium B ≠ 0 := by
  intro hz
  have hdil := congrArg (velocityDilate (d := 1)) hz
  have hdil0 : velocityDilate (0 : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ) = 0 := by
    ext v
    simp [velocityDilate_apply]
  rw [concreteEquilibrium, velocityDilate_velocityDilateInv, hdil0] at hdil
  exact physicalGaussianWitness_ne_zero (concreteEquilibriumScale_pos hB).ne' hdil

theorem concreteEquilibrium_real (B : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    (starRingEnd ℂ) (concreteEquilibrium B v) = concreteEquilibrium B v := by
  rw [concreteEquilibrium, velocityDilateInv, SchwartzMap.smul_apply,
    SchwartzMap.compCLM_apply]
  simp only [Function.comp_apply, physicalGaussianWitness_apply, physicalGaussian_apply,
    smul_eq_mul, map_mul, Complex.conj_ofReal]

theorem concreteEquilibrium_synthesis (B : ℝ) :
    IndepMV.IsVelMomentSynthesisOn 8 (concreteEquilibriumCoeff B) (concreteEquilibrium B) := by
  intro alpha halpha v
  have hm := IndepMV.isMixedSynthesis_physicalEquilibriumMoment
    (concreteEquilibrium B) alpha (0 : X 1) v
  have hfamily : analyticMomentFamilyOfSchwartz (velocityDilate (concreteEquilibrium B)) =
      scaledGaussianMomentFamily 1 (concreteEquilibriumScale B) := by
    rw [concreteEquilibrium, velocityDilate_velocityDilateInv,
      analyticMomentFamilyOfSchwartz_physicalGaussianWitness]
  rw [hfamily] at hm
  rw [tsum_eq_single 0 (fun k hk => by
    simp [IndepMV.physicalMomentCoeff, scaledGaussianMomentFamily_apply,
      gaussianMomentFamily_of_ne alpha hk])] at hm
  simpa [IndepMV.IsVelSynthesis, concreteEquilibriumCoeff,
    IndepMV.physicalMomentCoeff, IndepMV.posChar] using hm

theorem concreteEquilibrium_finite (B : ℝ) (alpha : Fin 1 → ℕ) :
    IndepMV.FiniteAnalyticCoeff 3 (concreteEquilibriumCoeff B alpha) := by
  have hi := integrable_analyticWeight_sq_scaledGaussianMomentFamily (d := 1)
    (c := concreteEquilibriumScale B) (by norm_num : (0 : ℝ) ≤ 3) alpha
  refine ⟨?_, ?_⟩
  · have hc : Continuous (scaledGaussianMomentFamily 1 (concreteEquilibriumScale B) alpha 0) := by
      simpa only [scaledGaussianMomentFamily_apply] using
        (continuous_const.mul (continuous_gaussianMomentFamily_fibre (d := 1) alpha))
    simpa only [concreteEquilibriumCoeff, IndepMV.physicalMomentCoeff] using
      (continuous_const.mul hc).aestronglyMeasurable
  · rw [← lt_top_iff_ne_top, ← hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun eta => sq_nonneg
        (IndepMV.analyticWeight 3 eta * ‖concreteEquilibriumCoeff B alpha eta‖))]
    exact hi.hasFiniteIntegral.congr' (Filter.Eventually.of_forall fun eta => by
      simp only [concreteEquilibriumCoeff, IndepMV.physicalMomentCoeff, norm_mul, norm_pow,
        norm_neg, norm_one, one_pow, one_mul, IndepMV.analyticWeight])

theorem concreteEquilibrium_norm_le {B : ℝ} (hB : 0 < B) :
    (∑ alpha ∈ IndepMV.multiIdx 1 8,
      IndepMV.analyticVelNorm 3 (concreteEquilibriumCoeff B alpha)) ≤ B := by
  set S : ℝ := physicalMomentSum 8 3 (gaussianMomentFamily 1) with hSdef
  have hS : 0 ≤ S := physicalMomentSum_nonneg _ _ _
  have hc := concreteEquilibriumScale_pos hB
  have heq : (∑ alpha ∈ IndepMV.multiIdx 1 8,
      IndepMV.analyticVelNorm 3 (concreteEquilibriumCoeff B alpha)) =
      concreteEquilibriumScale B * S := by
    rw [show IndepMV.multiIdx 1 8 = multiIndexLeDeg 1 8 by
      ext alpha; simp [IndepMV.mem_multiIdx, mem_multiIndexLeDeg]]
    simp only [concreteEquilibriumCoeff, IndepMV.analyticVelNorm,
      IndepMV.physicalMomentCoeff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    change physicalMomentSum 8 3
      (scaledGaussianMomentFamily 1 (concreteEquilibriumScale B)) = _
    rw [physicalMomentSum_scaledGaussian, abs_of_pos hc, ← hSdef]
  rw [heq, concreteEquilibriumScale, ← hSdef]
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by linarith : 0 < 1 + S)).2 (by nlinarith)

/-! ## Concrete invocation of the public theorem -/

/-- A completely explicit non-vacuity witness for the independent theorem.  The potential is zero
and the data are spatially homogeneous, so the produced electric field is allowed to vanish; both
the equilibrium and the mean-zero perturbation themselves are nonzero. -/
theorem exists_nonzero_data_mvConclusion :
    ∃ (f0 : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ)
      (f0hat : (Fin 1 → ℕ) → EuclideanSpace ℝ (Fin 1) → ℂ)
      (hin : X 1 → EuclideanSpace ℝ (Fin 1) → ℂ)
      (hinhat : (Fin 1 → ℕ) → MixedCoeffField 1 1)
      (D : IndepMV.SourceDatum 8 2 (1 / 2) hin hinhat) (C : ℝ),
      IndepMV.IsVelMomentSynthesisOn 8 f0hat f0 ∧
      (∀ alpha ∈ IndepMV.multiIdx 1 8, IndepMV.FiniteAnalyticCoeff 3 (f0hat alpha)) ∧
      f0 ≠ 0 ∧ hin ≠ 0 ∧ 0 < IndepMV.sourceDatumSize D ∧
      IndepMV.HasZeroTotalMass hin ∧ 0 < C ∧
      IndepMV.MVConclusion 1 0 (1 / 2) 2 1 8 11 6 C
        (IndepMV.sourceDatumSize D) f0 hin := by
  have H := thm_MV_public_implies_independent 1 1 (1 / 2) 3 2 1 8 8
  have H' : IndepMV.MVStatement 1 1 (1 / 2) 3 2 1 8 8 := H
  obtain ⟨delta0, hdelta0, hmain⟩ := H' (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let B : ℝ := delta0 / 2
  have hB : 0 < B := div_pos hdelta0 (by norm_num)
  obtain ⟨epsStar, C, hepsStar, hC, hconcl⟩ := hmain B hB.le (by
    dsimp [B]
    linarith)
  let c : ℝ := epsStar /
    (2 * (IndepMV.sourceDatumSize sourceDatum_oddGaussian + 1))
  have hden : 0 < 2 * (IndepMV.sourceDatumSize sourceDatum_oddGaussian + 1) := by
    have hs := IndepMV.sourceDatumSize_nonneg sourceDatum_oddGaussian
    positivity
  have hc : 0 < c := div_pos hepsStar hden
  let hin : X 1 → EuclideanSpace ℝ (Fin 1) → ℂ :=
    fun x v => (c : ℂ) * oddGaussianDatum x v
  let hinhat : (Fin 1 → ℕ) → MixedCoeffField 1 1 :=
    fun alpha k eta => (c : ℂ) * oddGaussianCoeff alpha k eta
  let D : IndepMV.SourceDatum 8 2 (1 / 2) hin hinhat :=
    sourceDatum_oddGaussian.const_mul_real c
  have hsize : IndepMV.sourceDatumSize D ≤ epsStar := by
    rw [show IndepMV.sourceDatumSize D = |c| *
      IndepMV.sourceDatumSize sourceDatum_oddGaussian by
        exact IndepMV.sourceDatumSize_const_mul_real sourceDatum_oddGaussian c]
    rw [abs_of_pos hc]
    dsimp [c]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hden).2 (by
      have hs := IndepMV.sourceDatumSize_nonneg sourceDatum_oddGaussian
      nlinarith [hepsStar])
  have hhin : hin ≠ 0 := by
    intro hz
    apply oddGaussianDatum_ne_zero
    funext x v
    have hp := congrFun (congrFun hz x) v
    change (c : ℂ) * oddGaussianDatum x v = 0 at hp
    exact (mul_eq_zero.mp hp).resolve_left (by exact_mod_cast hc.ne')
  have hmass : IndepMV.HasZeroTotalMass hin := by
    have hint : Integrable (Function.uncurry hin) (physProdMeasure 1) :=
      D.integrable (by norm_num) (by norm_num) (q := 1) (by norm_num) (by norm_num)
    apply (IndepMV.hasZeroTotalMass_iff_zero_coeff hint).2
    change physCoeff (fun _ : X 1 => fun v => (c : ℂ) * oddGaussianSchwartz v) 0 0 = 0
    rw [physCoeff_const_position_zero, velocityAnalysis_def]
    simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
      mul_one]
    have hi : (∫ v : EuclideanSpace ℝ (Fin 1), (c : ℂ) * oddGaussianSchwartz v) =
        (c : ℂ) * ∫ v : EuclideanSpace ℝ (Fin 1), oddGaussianSchwartz v :=
      MeasureTheory.integral_const_mul (c : ℂ) oddGaussianSchwartz
    rw [hi, integral_oddGaussianSchwartz_eq_zero, mul_zero]
    simp
  have hsizepos : 0 < IndepMV.sourceDatumSize D := by
    refine lt_of_le_of_ne (IndepMV.sourceDatumSize_nonneg D) ?_
    intro hz
    apply hhin
    funext x v
    exact D.eq_zero_of_sourceDatumSize_eq_zero hz.symm x v
  have hresult := hconcl 11 6 (by norm_num) (by norm_num) (by norm_num)
    (0 : LatticeVec 1 → ℂ) (by simp) (by simp) (fun k _ => by
      simp only [Pi.zero_apply, norm_zero, one_mul]
      exact Real.rpow_nonneg (IndepMV.freqNorm_nonneg k) _)
    (concreteEquilibrium B) (concreteEquilibriumCoeff B)
    (concreteEquilibrium_real B) (concreteEquilibrium_synthesis B)
    (fun alpha _ => concreteEquilibrium_finite B alpha)
    (concreteEquilibrium_norm_le hB) hin hinhat D hsize hmass
  exact ⟨concreteEquilibrium B, concreteEquilibriumCoeff B, hin, hinhat, D, C,
    concreteEquilibrium_synthesis B, (fun alpha _ => concreteEquilibrium_finite B alpha),
    concreteEquilibrium_ne_zero hB, hhin, hsizepos, hmass, hC, hresult⟩

end
end Limit
end LandauDamping
