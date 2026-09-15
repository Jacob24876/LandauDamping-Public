import LandauDamping.RegularizedVP.Concrete.Continuity
import LandauDamping.RegularizedVP.Concrete.Recovery

/-!
# The single-mode carrier witness, and the field it makes nowhere-vanishing

The analytic half of register entry `MATH-P16-nondegeneracy`: a carrier datum at which the
concrete field `E_ε` of `eq:P00-field-functional` is **nonzero at every spatial point**.
`Concrete/Nondegeneracy.lean` turns that into the bundle-level statements
`(linearizedBundle …).Feps x t ≠ 0` and `(linearizedBundle …).NL t x ≠ 0`.

## The construction

Everything happens at budget `M = 0`, where the velocity weight degenerates: `𝒜 = {0}` so
`P_0 ≡ 1` and `μ_0 = μ_phys` (`muXast_zero`). The carrier is then `L²(μ_phys)`, which **is**
`CylinderFourier.CylinderL2 d d`, so the Plancherel isometry `Fcyl` is available on it and any
prescribed coefficient family can be realized by `Fcyl.symm`.

The prescribed family is the crudest thing that works: the indicator of

    S = {k₀} ×ˢ closedBall 0 1  ⊆  CoeffIndex d d,

a single lattice mode `k₀` times the closed unit ball of velocity frequencies
(`singleModeCoeff`, an `indicatorConstLp` — `coeffMeasure S = 1 · vol(B) < ∞` because the lattice
factor of `coeffMeasure` is counting measure). Then:

1. `singleModeXast` is that family transported to the carrier (`Fcyl.symm`, then `MemLp` across
   `muXast_zero`), and `Aalpha_zero_singleModeXast` says `A₀` sends it back — `A₀` is
   multiplication by `v⁰ = 1`.
2. The physical recovery is the plain inclusion `A₀` (blueprint item 12, branch **P-A**), so the
   recovered family **is** the prescribed one: still supported at `k₀`, still the indicator there
   (`ae_coeffFieldOf_singleMode_self`, `_of_ne`). Both are fibrewise a.e. statements, obtained
   from `coeFn_singleModeCoeff` through `ae_slice_of_ae_coeffMeasure` — the lattice factor being
   counting measure is what makes a `coeffMeasure`-a.e. identity give an honest a.e. identity in
   each fibre. No Fourier symbol intervenes, which is why no Gevrey parameter appears below.
3. At time `t = 0` the heat convolution of `Ĵ^♭_ε` is an integral of the **strictly positive**
   continuous heat kernel over the unit ball (`thetaepsHeat_pos`), hence strictly positive:
   `densityTrace_singleMode_self_ne_zero`. Off `k₀` the fibre is a.e. zero, so the integral
   is `0`: `densityTrace_singleMode_of_ne`.
4. `fieldCoeff` carries the `-i k_j Ŵ(k)` prefactor, so at `k₀` it is nonzero exactly when
   `k₀ j ≠ 0` and `Ŵ(k₀) ≠ 0` — two genuine hypotheses on the witness's choice, not artifacts:
   `Ŵ` is constrained only by an upper decay bound and may be identically zero.
5. `field_eq_finsum` then reads the field as a **one-term** sum, and a single Fourier mode never
   vanishes (`fourierMode_ne_zero`), so the field is nonzero at *every* `x`. No
   Fourier-uniqueness argument is needed anywhere.

## Regime, and why `M = 0` is not the intended regime for anything else

`0 < ε` throughout (that is where the mode cutoff `Π_ε` has finite support),
`latticeNorm k₀ ≤ ε⁻¹` so that `Π_ε(k₀) = 1`, and `k₀ ≠ 0` — which forces `0 < d`, since
`LatticeVec 0` is a singleton. That last point is the companion of
`MATH-P08-witness-dim-positive`. The Gevrey parameters `r`, `s` do **not** appear: the recovery
is the plain inclusion, so no symbol is applied to the witness (`DEC-7`, reopened).

`M = 0` is chosen **only** because `P_0 ≡ 1` removes the velocity weight, and the weight is the
one thing that would obstruct putting an inverse Fourier transform of a compactly supported
coefficient family into the carrier. `def:P00-Xast` wants `M ≫ d`; `M` is irrelevant to
non-degeneracy itself, but a reader should not take `M = 0` as the intended regime for the
embedding clauses, where it is degenerate.
-/

open MeasureTheory Geometry
open CylinderFourier PeriodicBox PeriodicSynthesis FieldTrace

namespace RegularizedVP

/-! ## The carrier measure at `M = 0`

`𝒜 = {0}` at `M = 0`, so the polynomial weight is the constant `1` and the `withDensity`
collapses. This is the only place the `M = 0` restriction is used, and it is used essentially:
it is what makes the carrier a space on which `Fcyl` is defined. -/

/-- At `M = 0` the velocity index set is the single zero multi-index: `∑ᵢ αᵢ ≤ 0` forces `α = 0`. -/
theorem Aindex_zero (d : ℕ) : Aindex d 0 = {(0 : Fin d → ℕ)} := by
  ext α
  rw [mem_Aindex, Finset.mem_singleton, Nat.le_zero, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext i
    exact h i (Finset.mem_univ i)
  · intro h i _
    rw [h]
    rfl

/-- At `M = 0` the polynomial velocity weight is the constant `1`: its only summand is the
`α = 0` monomial. -/
theorem weightPM_zero (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) : weightPM d 0 v = 1 := by
  rw [weightPM, Aindex_zero, Finset.sum_singleton, vMonomial_zero, one_pow]

/-- **The carrier measure degenerates at `M = 0`**: `μ_0 = μ_phys`, so the carrier
`Xast d 0` is `L²(μ_phys)`, which **is** `CylinderFourier.CylinderL2 d d`.

Propositional, not `rfl`: `muXast` is a genuine `withDensity`, and the collapse is
`Measure.withDensity_one` after `weightPM_zero`. -/
theorem muXast_zero (d : ℕ) : muXast d 0 = muPhys d := by
  have h : (fun p : ZV d => ENNReal.ofReal (weightPMmix d 0 p)) = 1 := by
    funext p
    simp [weightPMmix, weightPM_zero]
  rw [muXast, h, withDensity_one]

/-! ## The prescribed coefficient family

A single lattice mode times the closed unit ball of velocity frequencies. Nothing about the
window matters beyond `0 < vol < ∞` and compactness. -/

/-- The velocity-frequency window of the witness: the closed unit ball. -/
def coeffWindow (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 1

theorem measurableSet_coeffWindow (d : ℕ) : MeasurableSet (coeffWindow d) :=
  measurableSet_closedBall

theorem isCompact_coeffWindow (d : ℕ) : IsCompact (coeffWindow d) :=
  isCompact_closedBall _ _

theorem volume_coeffWindow_pos (d : ℕ) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) (coeffWindow d) := by
  rw [coeffWindow]
  exact Metric.measure_closedBall_pos _ 0 one_pos

theorem volume_coeffWindow_ne_top (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (coeffWindow d) ≠ ⊤ := by
  rw [coeffWindow]
  exact measure_closedBall_lt_top.ne

/-- The support of the witness in coefficient space: the fibre over the single lattice mode
`k₀`, cut down to the velocity-frequency window. -/
def singleModeSet (d : ℕ) (k0 : LatticeVec d) : Set (CoeffIndex d d) :=
  {k0} ×ˢ coeffWindow d

theorem measurableSet_singleModeSet (d : ℕ) (k0 : LatticeVec d) :
    MeasurableSet (singleModeSet d k0) :=
  (measurableSet_singleton k0).prod (measurableSet_coeffWindow d)

/-- The coefficient measure of the witness support is the window's volume: the lattice factor of
`coeffMeasure` is **counting** measure, so a singleton there has mass `1`. -/
theorem coeffMeasure_singleModeSet (d : ℕ) (k0 : LatticeVec d) :
    coeffMeasure d d (singleModeSet d k0)
      = (volume : Measure (EuclideanSpace ℝ (Fin d))) (coeffWindow d) := by
  rw [singleModeSet, coeffMeasure_prod, Measure.count_singleton, one_mul]

theorem coeffMeasure_singleModeSet_ne_top (d : ℕ) (k0 : LatticeVec d) :
    coeffMeasure d d (singleModeSet d k0) ≠ ⊤ := by
  rw [coeffMeasure_singleModeSet]
  exact volume_coeffWindow_ne_top d

theorem coeffMeasure_singleModeSet_ne_zero (d : ℕ) (k0 : LatticeVec d) :
    coeffMeasure d d (singleModeSet d k0) ≠ 0 := by
  rw [coeffMeasure_singleModeSet]
  exact (volume_coeffWindow_pos d).ne'

/-- **The prescribed coefficient family**: the `L²` class of the indicator of `{k₀} ×ˢ B`.

Nonnegative-real-valued and supported at a single lattice mode — the two properties the whole
argument uses. -/
noncomputable def singleModeCoeff (d : ℕ) (k0 : LatticeVec d) : CoeffL2 d d :=
  indicatorConstLp 2 (measurableSet_singleModeSet d k0)
    (coeffMeasure_singleModeSet_ne_top d k0) (1 : ℂ)

theorem coeFn_singleModeCoeff (d : ℕ) (k0 : LatticeVec d) :
    (singleModeCoeff d k0 : CoeffIndex d d → ℂ)
      =ᵐ[coeffMeasure d d] (singleModeSet d k0).indicator (fun _ => (1 : ℂ)) :=
  indicatorConstLp_coeFn

theorem singleModeCoeff_ne_zero (d : ℕ) (k0 : LatticeVec d) :
    singleModeCoeff d k0 ≠ 0 := by
  intro hzero
  have hae : (singleModeSet d k0).indicator (fun _ => (1 : ℂ))
      =ᵐ[coeffMeasure d d] 0 := by
    refine ((coeFn_singleModeCoeff d k0).symm).trans ?_
    rw [hzero]
    exact Lp.coeFn_zero ℂ 2 (coeffMeasure d d)
  refine coeffMeasure_singleModeSet_ne_zero d k0 ?_
  refine measure_mono_null (fun p hp => ?_) (ae_iff.mp hae)
  simp only [Set.mem_setOf_eq, Set.indicator_of_mem hp, Pi.zero_apply]
  exact one_ne_zero

/-! ## The carrier witness

`Fcyl.symm` realizes the family on `L²(μ_phys)`; `muXast_zero` moves it into the carrier. -/

/-- The physical-side witness: the `L²_{z,v}` element whose mixed Fourier coefficients are the
single-mode indicator. -/
noncomputable def singleModePhys (d : ℕ) (k0 : LatticeVec d) : CylinderL2 d d :=
  (Fcyl d d).symm (singleModeCoeff d k0)

@[simp] theorem Fcyl_singleModePhys (d : ℕ) (k0 : LatticeVec d) :
    Fcyl d d (singleModePhys d k0) = singleModeCoeff d k0 :=
  (Fcyl d d).apply_symm_apply _

theorem memLp_singleModePhys (d : ℕ) (k0 : LatticeVec d) :
    MemLp (fun p => (singleModePhys d k0 : ZV d → ℂ) p) 2 (muXast d 0) := by
  rw [muXast_zero]
  exact Lp.memLp (singleModePhys d k0)

/-- **The carrier witness** `x_{k₀} ∈ X_*` at budget `M = 0`: the physical witness, read in the
carrier. Legitimate only because `μ_0 = μ_phys` (`muXast_zero`). -/
noncomputable def singleModeXast (d : ℕ) (k0 : LatticeVec d) : Xast d 0 :=
  (memLp_singleModePhys d k0).toLp _

theorem coeFn_singleModeXast (d : ℕ) (k0 : LatticeVec d) :
    (singleModeXast d k0 : ZV d → ℂ) =ᵐ[muXast d 0] (singleModePhys d k0 : ZV d → ℂ) :=
  MemLp.coeFn_toLp _

/-- The same a.e. identity against the **unweighted** measure. Obtained by transporting along
`muPhys ≪ muXast`, not by rewriting the measure: rewriting `muXast d 0` inside `Xast d 0` is not
motive-correct, the carrier type depending on it. -/
theorem coeFn_singleModeXast_muPhys (d : ℕ) (k0 : LatticeVec d) :
    (singleModeXast d k0 : ZV d → ℂ) =ᵐ[muPhys d] (singleModePhys d k0 : ZV d → ℂ) :=
  (coeFn_singleModeXast d k0).filter_mono (muPhys_ac_muXast d 0).ae_le

/-- **`A₀` sends the carrier witness back to the physical witness.** `A₀` is multiplication by
`v⁰ = 1`, so this is the `M = 0` measure collapse and nothing else. -/
theorem Aalpha_zero_singleModeXast (d : ℕ) (k0 : LatticeVec d) :
    Aalpha d 0 0 (singleModeXast d k0) = singleModePhys d k0 := by
  refine Lp_ext_of_coeFn ?_
  filter_upwards [Aalpha_coeFn d 0 (zero_mem_Aindex d 0) (singleModeXast d k0),
    coeFn_singleModeXast_muPhys d k0] with p h1 h2
  rw [h1, vMonomial_zero, h2]
  simp

theorem singleModeXast_ne_zero (d : ℕ) (k0 : LatticeVec d) :
    singleModeXast d k0 ≠ 0 := by
  intro hzero
  have hxae : (singleModeXast d k0 : ZV d → ℂ) =ᵐ[muXast d 0] 0 := by
    rw [hzero]
    exact Lp.coeFn_zero ℂ 2 (muXast d 0)
  have hphys : singleModePhys d k0 = 0 := by
    refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
    refine (coeFn_singleModeXast_muPhys d k0).symm.trans ?_
    exact hxae.filter_mono (muPhys_ac_muXast d 0).ae_le
  refine singleModeCoeff_ne_zero d k0 ?_
  rw [← Fcyl_singleModePhys d k0, hphys, map_zero]

/-! ## The recovered coefficient family

`physicalOf` is the plain inclusion `A₀` (blueprint item 12, branch **P-A**), and
`Aalpha_zero_singleModeXast` says `A₀` sends the carrier witness back to the physical witness. So
the recovered coefficient family **is** the prescribed one, with no symbol in between. -/

/-- **The recovered family, fibrewise.** For every mode `k`, a.e. in the velocity frequency, the
recovered coefficient is the witness indicator itself.

`coeFn_singleModeCoeff` is a `coeffMeasure`-a.e. identity; `ae_slice_of_ae_coeffMeasure` turns it
into an honest a.e. identity in *each* fibre, because the lattice factor of `coeffMeasure` is
counting measure. -/
theorem ae_coeffFieldOf_singleMode (d : ℕ) (k0 : LatticeVec d) (k : LatticeVec d) :
    ∀ᵐ η : EuclideanSpace ℝ (Fin d),
      coeffFieldOf (physicalOf d 0 (singleModeXast d k0)) k η
        = (singleModeSet d k0).indicator (fun _ => (1 : ℂ)) (k, η) := by
  have h2 := ae_slice_of_ae_coeffMeasure
    (P := fun p : CoeffIndex d d =>
      (singleModeCoeff d k0 : CoeffIndex d d → ℂ) p
        = (singleModeSet d k0).indicator (fun _ => (1 : ℂ)) p)
    (coeFn_singleModeCoeff d k0) k
  filter_upwards [h2] with η hη2
  rw [coeffFieldOf, physicalOf_apply, Aalpha_zero_singleModeXast, Fcyl_singleModePhys, hη2]

theorem ae_coeffFieldOf_singleMode_of_ne (d : ℕ) (k0 : LatticeVec d)
    {k : LatticeVec d} (hk : k ≠ k0) :
    coeffFieldOf (physicalOf d 0 (singleModeXast d k0)) k =ᵐ[volume] 0 := by
  filter_upwards [ae_coeffFieldOf_singleMode d k0 k] with η hη
  have hout : (k, η) ∉ singleModeSet d k0 := by
    simp only [singleModeSet, Set.mem_prod, Set.mem_singleton_iff]
    exact fun hmem => hk hmem.1
  simp only [Pi.zero_apply, hη, Set.indicator_of_notMem hout]

theorem ae_coeffFieldOf_singleMode_self (d : ℕ) (k0 : LatticeVec d) :
    ∀ᵐ η : EuclideanSpace ℝ (Fin d),
      coeffFieldOf (physicalOf d 0 (singleModeXast d k0)) k0 η
        = (coeffWindow d).indicator (fun _ => (1 : ℂ)) η := by
  filter_upwards [ae_coeffFieldOf_singleMode d k0 k0] with η hη
  rw [hη]
  by_cases hmem : η ∈ coeffWindow d
  · have hin : (k0, η) ∈ singleModeSet d k0 := by
      simp only [singleModeSet, Set.mem_prod, Set.mem_singleton_iff, true_and]
      exact hmem
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hin]
  · have hout : (k0, η) ∉ singleModeSet d k0 := by
      simp only [singleModeSet, Set.mem_prod, Set.mem_singleton_iff, not_and]
      exact fun _ => hmem
    rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hout]

/-! ## The density trace at time `0`

`ρ̂_ε[h](0,k) = Ĵ^♭_ε h_k(0) = Π_ε(k)·∫ Θ_ε(-ξ) ĥ_k(ξ) dξ`. Off `k₀` the fibre is a.e. zero.
At `k₀` the integrand is the strictly positive continuous heat kernel restricted to a compact set
of positive measure. -/

/-- The witness heat integrand at time `0`: the heat kernel, cut to the window. -/
noncomputable def singleModeHeatIntegrand (d : ℕ) (ε : ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  (coeffWindow d).indicator (fun ξ => thetaepsHeat ε (-ξ))

theorem continuous_thetaepsHeat_neg (d : ℕ) (ε : ℝ) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε (-ξ) := by
  simp only [thetaepsHeat_def]
  exact continuous_const.mul
    (Real.continuous_exp.comp (((continuous_norm.comp continuous_neg).pow 2).neg.div_const _))

/-- The complexified integrand, in the form the density-trace integral presents it: the heat
kernel times the recovered fibre. -/
theorem ofReal_singleModeHeatIntegrand (d : ℕ) (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ((singleModeHeatIntegrand d ε ξ : ℝ) : ℂ)
      = (thetaepsHeat ε (-ξ) : ℂ) * (coeffWindow d).indicator (fun _ => (1 : ℂ)) ξ := by
  rw [singleModeHeatIntegrand]
  by_cases hmem : ξ ∈ coeffWindow d
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, mul_one]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero,
      Complex.ofReal_zero]

theorem singleModeHeatIntegrand_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin d)) : 0 ≤ singleModeHeatIntegrand d ε ξ := by
  rw [singleModeHeatIntegrand]
  by_cases hmem : ξ ∈ coeffWindow d
  · rw [Set.indicator_of_mem hmem]
    exact (thetaepsHeat_pos hε _).le
  · rw [Set.indicator_of_notMem hmem]

theorem support_singleModeHeatIntegrand (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Function.support (singleModeHeatIntegrand d ε) = coeffWindow d := by
  rw [singleModeHeatIntegrand, Set.support_indicator]
  refine Set.inter_eq_self_of_subset_left (fun ξ _ => ?_)
  exact (thetaepsHeat_pos hε _).ne'

theorem integrable_singleModeHeatIntegrand (d : ℕ) (ε : ℝ) :
    Integrable (singleModeHeatIntegrand d ε)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [singleModeHeatIntegrand]
  refine (integrable_indicator_iff (measurableSet_coeffWindow d)).mpr ?_
  exact (continuous_thetaepsHeat_neg d ε).continuousOn.integrableOn_compact
    (isCompact_coeffWindow d)

/-- **The witness heat integral at time `0` is strictly positive.** A strictly positive
continuous function integrated over a compact set of positive measure. -/
theorem integral_singleModeHeatIntegrand_pos (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ ξ : EuclideanSpace ℝ (Fin d), singleModeHeatIntegrand d ε ξ := by
  refine (integral_pos_iff_support_of_nonneg
    (fun ξ => singleModeHeatIntegrand_nonneg d hε ξ)
    (integrable_singleModeHeatIntegrand d ε)).mpr ?_
  rw [support_singleModeHeatIntegrand d hε]
  exact volume_coeffWindow_pos d

theorem densityTrace_singleMode_of_ne (d : ℕ) (ε : ℝ) (k0 : LatticeVec d)
    {k : LatticeVec d} (hk : k ≠ k0) (t : ℝ) :
    densityTrace ε (coeffFieldOf (physicalOf d 0 (singleModeXast d k0))) t k = 0 := by
  rw [densityTrace_def, Jeps_apply]
  have hzero : (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
        * coeffFieldOf (physicalOf d 0 (singleModeXast d k0)) k ξ)
      =ᵐ[volume] fun _ => (0 : ℂ) := by
    filter_upwards [ae_coeffFieldOf_singleMode_of_ne d k0 hk] with ξ hξ
    simp only [Pi.zero_apply] at hξ
    rw [hξ, mul_zero]
  rw [integral_congr_ae hzero]
  simp

/-- **The witness density trace does not vanish at its live mode.** `Π_ε(k₀) = 1` because the
mode is inside the cutoff's support, and the heat integral is strictly positive. -/
theorem densityTrace_singleMode_self_ne_zero (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (k0 : LatticeVec d) (hk0 : latticeNorm k0 ≤ ε⁻¹) :
    densityTrace ε (coeffFieldOf (physicalOf d 0 (singleModeXast d k0))) 0 k0 ≠ 0 := by
  rw [densityTrace_def, Jeps_apply, Pieps_eq_one_of_le hk0]
  have hcongr : (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat ε ((0 : ℝ) • latticeToEuclidean k0 - ξ) : ℂ)
        * coeffFieldOf (physicalOf d 0 (singleModeXast d k0)) k0 ξ)
      =ᵐ[volume] fun ξ => ((singleModeHeatIntegrand d ε ξ : ℝ) : ℂ) := by
    filter_upwards [ae_coeffFieldOf_singleMode_self d k0] with ξ hξ
    rw [hξ, ofReal_singleModeHeatIntegrand, zero_smul, zero_sub]
  have hI : (∫ ξ : EuclideanSpace ℝ (Fin d), ((singleModeHeatIntegrand d ε ξ : ℝ) : ℂ))
      = ((∫ ξ : EuclideanSpace ℝ (Fin d), singleModeHeatIntegrand d ε ξ : ℝ) : ℂ) := by
    simpa using Complex.ofRealLI.integral_comp_comm
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (singleModeHeatIntegrand d ε)
  rw [integral_congr_ae hcongr, hI]
  simp only [Complex.ofReal_one, one_mul, ne_eq, Complex.ofReal_eq_zero]
  exact (integral_singleModeHeatIntegrand_pos d hε).ne'

/-! ## The field coefficient and the one-term field -/

theorem fieldCoeff_singleMode_of_ne (d : ℕ) (ε : ℝ) (W : LatticeVec d → ℂ)
    (k0 : LatticeVec d) {k : LatticeVec d} (hk : k ≠ k0) (t : ℝ) (j : Fin d) :
    fieldCoeff ε W (coeffFieldOf (physicalOf d 0 (singleModeXast d k0))) t k j = 0 := by
  rw [fieldCoeff_apply, densityTrace_singleMode_of_ne d ε k0 hk t, mul_zero]

/-- **The witness field coefficient is nonzero at its live mode**, given the two hypotheses the
`-i k_j Ŵ(k)` prefactor forces: the mode has a nonzero `j`-th coordinate, and the interaction
symbol does not vanish there. Neither is an artifact — `Ŵ` is constrained only by an upper decay
bound and may be identically zero. -/
theorem fieldCoeff_singleMode_self_ne_zero (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) (k0 : LatticeVec d) (hk0 : latticeNorm k0 ≤ ε⁻¹)
    (hW0 : W k0 ≠ 0) {j : Fin d} (hj : k0 j ≠ 0) :
    fieldCoeff ε W (coeffFieldOf (physicalOf d 0 (singleModeXast d k0))) 0 k0 j ≠ 0 := by
  rw [fieldCoeff_apply]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) hW0)
    (densityTrace_singleMode_self_ne_zero d hε k0 hk0)
  · exact neg_ne_zero.mpr Complex.I_ne_zero
  · exact Int.cast_ne_zero.mpr hj

/-- **The witness field vanishes at no spatial point.** `field_eq_finsum` reads it as a finite
mode sum; every mode but `k₀` contributes `0`, and the surviving term is a nonzero coefficient
times a Fourier mode, which is never `0`.

This is the statement `Concrete/Nondegeneracy.lean` consumes, and it is *pointwise in `x`* —
no Fourier-uniqueness argument is involved. -/
theorem field_singleMode_ne_zero (d : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    (k0 : LatticeVec d) (hk0 : latticeNorm k0 ≤ ε⁻¹) (hW0 : W k0 ≠ 0)
    {j : Fin d} (hj : k0 j ≠ 0) (x0 : Geometry.X d) :
    field ε W (coeffFieldOf (physicalOf d 0 (singleModeXast d k0))) 0 x0 j ≠ 0 := by
  have hmem : k0 ∈ (FieldTrace.finite_support_Pieps (d := d) (ε := ε) hε).toFinset := by
    refine (Set.Finite.mem_toFinset _).mpr ?_
    rw [Set.mem_setOf_eq, Pieps_eq_one_of_le hk0]
    exact one_ne_zero
  have hmode : fourierMode k0 x0 ≠ 0 := by
    rw [fourierMode_def]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) (Complex.exp_ne_zero _)
    rw [fourierModeNormalization]
    positivity
  rw [field_eq_finsum hε W _ 0 x0 j,
    Finset.sum_eq_single_of_mem k0 hmem (fun k _ hk => ?_)]
  · exact mul_ne_zero (fieldCoeff_singleMode_self_ne_zero d hε W k0 hk0 hW0 hj) hmode
  · rw [fieldCoeff_singleMode_of_ne d ε W k0 hk 0 j, zero_mul]

end RegularizedVP
