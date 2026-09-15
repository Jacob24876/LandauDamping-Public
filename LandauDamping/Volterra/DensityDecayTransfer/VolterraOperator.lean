import LandauDamping.Volterra.DensityDecayTransfer.KernelNorms

/-!
# Density-decay transfer -- VolterraOperator

The per-mode causal Volterra operator and its iterates (`eq:TK`, `cor:picard`). Defines
`volterraOp`, proves the non-absorbing per-step weighted `L²` bound
`‖A·‖T_K F‖‖₂ ≤ ε₀·‖A·‖F‖‖₂`, then measurability, `MemLp` and the geometric `eLpNorm` bound
for the iterates `(T_K)^[n]`, `ε₀ < 1`, and the closed form of `∑' n, ε₀ⁿ`.

The genuine content is the per-step bound: the pointwise Bochner domination
`A(t,k)·‖(T_K F)(t)‖ ≤ ∫_{(0,t]} K0maj(t−τ,k)·(A(τ,k)·‖F τ‖) dτ` (from `eq:K0-control`)
turns the weighted operator into an *unweighted* causal convolution against the majorant
kernel `K0maj(·,k)`, at which point `AnalysisBase`'s `volterra_absorption_Lp` at `p = 2`
supplies `‖·‖₂ ≤ ‖K0maj(·,k)‖₁·‖A·‖F‖‖₂` and `le_iSup` replaces the per-mode kernel mass by
the mode-uniform `ε₀`. Everything after that is induction on `n` plus `ℝ≥0∞` geometric
algebra: no further analysis enters.

## Migration notes -- the velocity-frequency type

As in `Basic.lean` and `KernelNorms.lean`, every bracket carries its velocity-frequency slot
in `EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)` rather than the source's sup-normed
`PDEGeometry.X d = Fin d → ℝ`: `latticeVecToX k` is `CylinderFourier.latticeToEuclidean k`,
`sgWeight` is `CylinderFourier.sobolevGevreyWeight` (and `sgWeight_def` is
`sobolevGevreyWeight_apply`), and `latticeFreqSq k` is `CylinderFourier.latticeNorm k ^ 2`
(`latticeNorm_sq`) -- so the source's `Real.sqrt (latticeFreqSq k)`, which is the separation
magnitude `|k|` appearing in `K0maj_le_const`, is spelled `latticeNorm k`. Statements are
verbatim modulo that re-typing, which changes no real number.

Two proof-body differences, neither touching a statement:

* `K0maj_le_const`'s Gaussian-factor step drops the source's `latticeFreqSq_nonneg k` in
  favour of `sq_nonneg _` -- `latticeNorm k ^ 2` is already a square;
* `continuous_A` is `CylinderFourier.continuous_mixedBracket` composed with
  `t ↦ t • latticeToEuclidean k`, instead of the source's rewrite of the on-line bracket to
  `Real.sqrt (1 + (1+t²)·latticeFreqSq k)` followed by `Real.continuous_sqrt` (that rewrite
  existed only to expose a `√` the base's `continuous_mixedBracket` already supplies).

## Provenance

Migrated from `PDE/HarmonicAnalysis/Volterra/DensityDecayTransfer/VolterraOperator.lean` at
TestProject tag `phase4-volterra-split` (`adf5841`), itself the byte-exact third slice of the
2,269-line `DensityDecayTransfer.lean`. Statements verbatim modulo the re-typing above.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped ENNReal BigOperators

namespace Volterra

variable {d : Nat}

/-! ## The per-mode causal operator and the non-absorbing per-step `L²` bound -/

/-- **Per-mode causal Volterra operator** (`eq:TK`):
`volterraOp K k f t = ∫_{(0,t]} K(t−τ,k)·f(τ) dτ`. Verbatim the causal-integral form consumed
by `AnalysisBase.HarmonicAnalysis.ConvolutionLp`'s `volterra_absorption_Lp`, so the absorption
engine plugs in with no domain rewriting.

Regime: all real `t` (the integral over `Set.Ioc 0 t` is `0` for `t ≤ 0`); the forward-time
interpretation `t ≥ 0` is imposed by the consumers, not by the definition. -/
noncomputable def volterraOp (K : ℝ → LatticeVec d → ℂ) (k : LatticeVec d) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun t => ∫ τ in Set.Ioc 0 t, K (t - τ) k * f τ

theorem volterraOp_def (K : ℝ → LatticeVec d → ℂ) (k : LatticeVec d) (f : ℝ → ℂ) (t : ℝ) :
    volterraOp K k f t = ∫ τ in Set.Ioc 0 t, K (t - τ) k * f τ := rfl

/-- **Unweighted `L¹` kernel-mass membership** `K0maj(·,k) ∈ L¹(Ioi 0)` for `k ≠ 0`.
`ε₀` is built from the unweighted `K0maj`, whereas `KernelNorms` only landed `L¹` for the
weighted `Kβmaj`, so this is the missing helper feeding `volterra_absorption_Lp`. Dominate
`K0maj ≤ Kβmaj` at `β = 0` (`K0maj_le_Kβmaj`) by the integrable `Kβmaj(·,k)`
(`Kβmaj_integrableOn`) via `Integrable.mono'`, with measurability from `measurable_K0maj`.

Regime: the half-line `(0, ∞)`, `k ≠ 0`; parameters `0 ≤ σ`, `0 ≤ λ`, `0 ≤ s < 1`. -/
theorem memLp_K0maj_one {σ lam s : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k) :
    MemLp (fun r => K0maj σ lam s K r k) 1 (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hβint : IntegrableOn (fun r => Kβmaj σ lam s 0 K r k) (Set.Ioi 0) :=
    Kβmaj_integrableOn hσ le_rfl hlam hs0 hs1 hKb hk hKmeas
  have hmeas : Measurable fun r => K0maj σ lam s K r k := measurable_K0maj hs0 k hKmeas
  have hint : Integrable (fun r => K0maj σ lam s K r k) (volume.restrict (Set.Ioi 0)) := by
    refine Integrable.mono' hβint hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun r _ => ?_))
    rw [Real.norm_of_nonneg (K0maj_nonneg σ lam s K r k)]
    exact K0maj_le_Kβmaj le_rfl K r k
  exact memLp_one_iff_integrable.mpr hint

/-- **Finite-interval boundedness of `K0maj`**: for `0 ≤ r ≤ t` and `k ≠ 0`, the majorant
kernel is bounded by an `r`-independent constant. The Gaussian model bound makes
`‖K r k‖ ≤ C*·δ·t` (drop `exp(-a*|k|²r²) ≤ 1`, then `r ≤ t`), and the weight prefactors are
monotone in `r` on `[0,t]`. This is what supplies finite-interval integrability of the upper
Bochner integrand in `volterraOp_weighted_pointwise_le`.

Regime: the **bounded** interval `0 ≤ r ≤ t` only -- the bound grows linearly in `t` and is
useless on `(0, ∞)`; `k ≠ 0` (the model kernel bound's own restriction). Parameters
`0 ≤ σ`, `0 ≤ λ`, `0 ≤ s`. -/
theorem K0maj_le_const {σ lam s : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    K0maj σ lam s K r k
      ≤ (2 : ℝ) ^ (σ / 2)
          * (1 + (latticeNorm k * t) ^ 2) ^ (σ / 2)
          * Real.exp (lam * (latticeNorm k * t) ^ s)
          * (Cstar * δ * t) := by
  rw [K0maj_def, velocityBracket_onLine_rpow_half σ r k]
  set nk := latticeNorm k with hnk
  have hnk0 : 0 ≤ nk := latticeNorm_nonneg k
  have ht0 : 0 ≤ t := le_trans hr hrt
  have hnkr : 0 ≤ nk * r := mul_nonneg hnk0 hr
  have hnkrt : nk * r ≤ nk * t := mul_le_mul_of_nonneg_left hrt hnk0
  have hsq : (nk * r) ^ 2 ≤ (nk * t) ^ 2 := by
    rw [sq, sq]; exact mul_le_mul hnkrt hnkrt hnkr (le_trans hnkr hnkrt)
  have hB1 : (1 + (nk * r) ^ 2) ^ (σ / 2) ≤ (1 + (nk * t) ^ 2) ^ (σ / 2) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have hB2 : Real.exp (lam * (nk * r) ^ s) ≤ Real.exp (lam * (nk * t) ^ s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnkr hnkrt hs0) hlam)
  have hCδ : 0 ≤ Cstar * δ := mul_nonneg hKb.1 hKb.2.2.1
  have hB3 : ‖K r k‖ ≤ Cstar * δ * t := by
    have hker := hKb.2.2.2 r hr k hk
    have hexp1 : Real.exp (-(astar * latticeNorm k ^ 2 * r ^ 2)) ≤ 1 := by
      rw [← Real.exp_zero]
      refine Real.exp_le_exp.mpr ?_
      have hpos : 0 ≤ astar * latticeNorm k ^ 2 * r ^ 2 :=
        mul_nonneg (mul_nonneg hKb.2.1.le (sq_nonneg _)) (sq_nonneg r)
      linarith
    calc ‖K r k‖ ≤ Cstar * δ * r * Real.exp (-(astar * latticeNorm k ^ 2 * r ^ 2)) := hker
      _ ≤ Cstar * δ * r * 1 := mul_le_mul_of_nonneg_left hexp1 (mul_nonneg hCδ hr)
      _ = Cstar * δ * r := mul_one _
      _ ≤ Cstar * δ * t := mul_le_mul_of_nonneg_left hrt hCδ
  have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (σ / 2) := Real.rpow_nonneg (by norm_num) _
  have hB1tnn : (0 : ℝ) ≤ (1 + (nk * t) ^ 2) ^ (σ / 2) := Real.rpow_nonneg (by positivity) _
  have step1 : (2 : ℝ) ^ (σ / 2) * (1 + (nk * r) ^ 2) ^ (σ / 2)
      ≤ (2 : ℝ) ^ (σ / 2) * (1 + (nk * t) ^ 2) ^ (σ / 2) :=
    mul_le_mul_of_nonneg_left hB1 h2nn
  have step2 : (2 : ℝ) ^ (σ / 2) * (1 + (nk * r) ^ 2) ^ (σ / 2) * Real.exp (lam * (nk * r) ^ s)
      ≤ (2 : ℝ) ^ (σ / 2) * (1 + (nk * t) ^ 2) ^ (σ / 2) * Real.exp (lam * (nk * t) ^ s) :=
    mul_le_mul step1 hB2 (Real.exp_pos _).le (mul_nonneg h2nn hB1tnn)
  exact mul_le_mul step2 hB3 (norm_nonneg _)
    (mul_nonneg (mul_nonneg h2nn hB1tnn) (Real.exp_pos _).le)

/-- **Pointwise Bochner domination** (step (i) of the per-step bound): for `t ≥ 0`,
`A(t,k)·‖(T_K F)(t)‖ ≤ ∫_{(0,t]} K0maj(t−τ,k)·(A(τ,k)·‖F τ‖) dτ`. Uses
`norm_integral_le_integral_norm`, the pointwise control
`A(t)·‖K(t−τ,k)‖ ≤ K0maj(t−τ,k)·A(τ)` (`eq:K0-control`), and `integral_mono_of_nonneg`, whose
upper-integrand integrability on the **finite** interval `(0,t]` comes from
`Integrable.bdd_mul` (`K0maj(t−·,k)` bounded by `K0maj_le_const`, and `A·‖F‖` in `L²` hence
`L¹` on a bounded set).

Regime: a single forward time `t ≥ 0`; `k ≠ 0`; parameters `0 ≤ σ`, `0 ≤ λ`, `0 ≤ s ≤ 1`
(the closed range, since only `eq:A-ratio` is used here, not integrability). -/
theorem volterraOp_weighted_pointwise_le {σ lam s : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k)
    {F : ℝ → ℂ}
    (hF : MemLp (fun t => A σ lam s k t * ‖F t‖) 2 (volume.restrict (Set.Ioi 0)))
    {t : ℝ} (_ht : 0 ≤ t) :
    A σ lam s k t * ‖volterraOp K k F t‖
      ≤ ∫ τ in Set.Ioc 0 t, K0maj σ lam s K (t - τ) k * (A σ lam s k τ * ‖F τ‖) := by
  have hAt : 0 ≤ A σ lam s k t := A_nonneg σ lam s k t
  have hsub : Set.Ioc 0 t ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
  -- the weighted profile is `L²` hence `L¹` on the finite interval `(0,t]`
  have hGmem : MemLp (fun τ => A σ lam s k τ * ‖F τ‖) 2 (volume.restrict (Set.Ioc 0 t)) :=
    hF.mono_measure (Measure.restrict_mono hsub le_rfl)
  haveI hfin : IsFiniteMeasure (volume.restrict (Set.Ioc 0 t)) := by
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hGint : Integrable (fun τ => A σ lam s k τ * ‖F τ‖) (volume.restrict (Set.Ioc 0 t)) :=
    hGmem.integrable one_le_two
  -- the upper Bochner integrand is integrable on `(0,t]` (bounded kernel × L¹ profile)
  have hKmeas' : Measurable fun τ => K0maj σ lam s K (t - τ) k :=
    (measurable_K0maj hs0 k hKmeas).comp (measurable_const.sub measurable_id)
  have hbound : ∀ᵐ τ ∂(volume.restrict (Set.Ioc 0 t)),
      ‖K0maj σ lam s K (t - τ) k‖
        ≤ (2 : ℝ) ^ (σ / 2) * (1 + (latticeNorm k * t) ^ 2) ^ (σ / 2)
            * Real.exp (lam * (latticeNorm k * t) ^ s) * (Cstar * δ * t) := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun τ hτ => ?_))
    rw [Real.norm_of_nonneg (K0maj_nonneg σ lam s K (t - τ) k)]
    have hτ0 : 0 ≤ t - τ := by have := hτ.2; linarith
    have hτt : t - τ ≤ t := by have := hτ.1; linarith
    exact K0maj_le_const hσ hlam hs0 hKb hk hτ0 hτt
  have hupper : Integrable
      (fun τ => K0maj σ lam s K (t - τ) k * (A σ lam s k τ * ‖F τ‖))
      (volume.restrict (Set.Ioc 0 t)) :=
    hGint.bdd_mul hKmeas'.aestronglyMeasurable hbound
  -- assemble the domination
  have hnorm : ‖volterraOp K k F t‖ ≤ ∫ τ in Set.Ioc 0 t, ‖K (t - τ) k * F τ‖ := by
    rw [volterraOp_def]; exact norm_integral_le_integral_norm _
  calc A σ lam s k t * ‖volterraOp K k F t‖
      ≤ A σ lam s k t * ∫ τ in Set.Ioc 0 t, ‖K (t - τ) k * F τ‖ :=
        mul_le_mul_of_nonneg_left hnorm hAt
    _ = ∫ τ in Set.Ioc 0 t, A σ lam s k t * ‖K (t - τ) k * F τ‖ :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ τ in Set.Ioc 0 t, K0maj σ lam s K (t - τ) k * (A σ lam s k τ * ‖F τ‖) := by
        refine integral_mono_of_nonneg (ae_of_all _ (fun τ => ?_)) hupper ?_
        · exact mul_nonneg hAt (norm_nonneg _)
        · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun τ hτ => ?_))
          have hτ0 : (0 : ℝ) ≤ τ := le_of_lt hτ.1
          have hτt : τ ≤ t := hτ.2
          have hAτpos : 0 < A σ lam s k τ := by
            rw [A_def, sobolevGevreyWeight_apply]
            exact mul_pos
              (Real.rpow_pos_of_pos
                (lt_of_lt_of_le zero_lt_one (one_le_mixedBracket_onLine τ k)) σ)
              (Real.exp_pos _)
          have hc := K0maj_control hσ hlam hs0 hs1 hτ0 hτt K k
          have key : A σ lam s k t * ‖K (t - τ) k‖
              ≤ K0maj σ lam s K (t - τ) k * A σ lam s k τ := by
            have h2 := mul_le_mul_of_nonneg_right hc hAτpos.le
            rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hAτpos.ne'] at h2
          calc A σ lam s k t * ‖K (t - τ) k * F τ‖
              = A σ lam s k t * ‖K (t - τ) k‖ * ‖F τ‖ := by rw [norm_mul]; ring
            _ ≤ K0maj σ lam s K (t - τ) k * A σ lam s k τ * ‖F τ‖ :=
                mul_le_mul_of_nonneg_right key (norm_nonneg _)
            _ = K0maj σ lam s K (t - τ) k * (A σ lam s k τ * ‖F τ‖) := by ring

/-- **Non-absorbing per-step weighted `L²` bound**: for `k ≠ 0` and a profile-finite `F`,
`‖A·‖T_K F‖‖_{L²(0,∞)} ≤ ε₀·‖A·‖F‖‖_{L²(0,∞)}`.
Combine the pointwise domination (`eLpNorm` monotonicity) with `volterra_absorption_Lp` at
`p = 2` (kernel `K0maj(·,k)`, data `A·‖F‖`) and `‖K0maj(·,k)‖₁ ≤ ε₀` (`le_iSup` at `⟨k,hk⟩`).

This is the single Young application of `cor:picard`'s proof, used **without** absorption --
no finiteness of the solution profile is consumed, which is what breaks the apparent
circularity with the absorbed `eq:Lp-transfer` downstream.

Regime: the half-line `(0, ∞)` at exponent `p = 2`, `k ≠ 0`; parameters `0 ≤ σ`, `0 ≤ λ`,
`0 ≤ s < 1` (the strict upper end is inherited from `memLp_K0maj_one`). -/
theorem eLpNorm_A_volterraOp_le {σ lam s : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k)
    {F : ℝ → ℂ}
    (hF : MemLp (fun t => A σ lam s k t * ‖F t‖) 2 (volume.restrict (Set.Ioi 0))) :
    eLpNorm (fun t => A σ lam s k t * ‖volterraOp K k F t‖) 2 (volume.restrict (Set.Ioi 0))
      ≤ eps0 σ lam s K
        * eLpNorm (fun t => A σ lam s k t * ‖F t‖) 2 (volume.restrict (Set.Ioi 0)) := by
  have hK0 := memLp_K0maj_one hσ hlam hs0 hs1 hKb hk hKmeas
  obtain ⟨_, hcbd⟩ := volterra_absorption_Lp (p := 2) one_le_two hK0 hF
  calc eLpNorm (fun t => A σ lam s k t * ‖volterraOp K k F t‖) 2 (volume.restrict (Set.Ioi 0))
      ≤ eLpNorm (fun t => ∫ τ in Set.Ioc 0 t,
            K0maj σ lam s K (t - τ) k * (A σ lam s k τ * ‖F τ‖)) 2
          (volume.restrict (Set.Ioi 0)) := by
        refine eLpNorm_mono_ae_real ((ae_restrict_iff' measurableSet_Ioi).mpr
          (ae_of_all _ (fun t ht => ?_)))
        rw [Real.norm_of_nonneg (mul_nonneg (A_nonneg σ lam s k t) (norm_nonneg _))]
        exact volterraOp_weighted_pointwise_le hσ hlam hs0 (le_of_lt hs1) hKb hk hKmeas hF
          (le_of_lt (Set.mem_Ioi.mp ht))
    _ ≤ eLpNorm (fun r => K0maj σ lam s K r k) 1 (volume.restrict (Set.Ioi 0))
          * eLpNorm (fun t => A σ lam s k t * ‖F t‖) 2 (volume.restrict (Set.Ioi 0)) := hcbd
    _ ≤ eps0 σ lam s K
          * eLpNorm (fun t => A σ lam s k t * ‖F t‖) 2 (volume.restrict (Set.Ioi 0)) := by
        refine mul_le_mul' ?_ le_rfl
        exact le_iSup (fun j : {k : LatticeVec d // k ≠ 0} =>
          eLpNorm (fun r => K0maj σ lam s K r j.1) 1 (volume.restrict (Set.Ioi (0 : ℝ)))) ⟨k, hk⟩

/-- **Continuity of the on-line weight** `A σ lam s k` (for `0 ≤ σ`, `0 ≤ s`): the on-line
mixed bracket `t ↦ ⟨k, kt⟩` is continuous (`CylinderFourier.continuous_mixedBracket` composed
with the continuous line `t ↦ t • latticeToEuclidean k`), and `A = ⟨·⟩^σ·exp(λ⟨·⟩^s)` is a
continuous combination of it. Supplies the strong measurability of `A` for the single-step
`MemLp` export.

Regime: all real `t`; the sign hypotheses `0 ≤ σ`, `0 ≤ s` are what let `Real.rpow_const`
be continuous at the base value (here the base is in fact `≥ 1`, so they are not sharp). -/
theorem continuous_A {σ lam s : ℝ} (hσ : 0 ≤ σ) (hs0 : 0 ≤ s) (k : LatticeVec d) :
    Continuous (A σ lam s k) := by
  have hmb : Continuous fun t : ℝ => mixedBracket k (t • latticeToEuclidean k) :=
    (continuous_mixedBracket k).comp (continuous_id.smul continuous_const)
  have heqA : (A σ lam s k) = fun t => mixedBracket k (t • latticeToEuclidean k) ^ σ
      * Real.exp (lam * mixedBracket k (t • latticeToEuclidean k) ^ s) := by
    funext t; rw [A_def, sobolevGevreyWeight_apply]
  rw [heqA]
  exact (hmb.rpow_const (fun _ => Or.inr hσ)).mul
    (Real.continuous_exp.comp (continuous_const.mul (hmb.rpow_const (fun _ => Or.inr hs0))))

/-- **Strong measurability of the causal output** `volterraOp K k F`, given `K(·,k)` and `F`
measurable. Write the variable-domain causal integral as the full-line integral of a jointly
measurable indicator `1_{τ ≤ t}·K(t−τ,k)·F(τ)` and apply
`AEStronglyMeasurable.integral_prod_right'`.

Regime: the half-line `(0, ∞)` (the ambient measure of the statement); no parameter
hypotheses and no kernel bound. -/
theorem aestronglyMeasurable_volterraOp
    {K : ℝ → LatticeVec d → ℂ} {k : LatticeVec d} (hKmeas : Measurable fun r => K r k)
    {F : ℝ → ℂ} (hFmeas : Measurable F) :
    AEStronglyMeasurable (volterraOp K k F) (volume.restrict (Set.Ioi 0)) := by
  set H : ℝ × ℝ → ℂ :=
    fun p => Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1} (fun q => K (q.1 - q.2) k * F q.2) p with hH
  have hHmeas : Measurable H := by
    refine Measurable.indicator ?_ (measurableSet_le measurable_snd measurable_fst)
    exact (hKmeas.comp (measurable_fst.sub measurable_snd)).mul (hFmeas.comp measurable_snd)
  have hHfun : ∀ t τ : ℝ, H (t, τ) = (Set.Iic t).indicator (fun u => K (t - u) k * F u) τ := by
    intro t τ
    simp only [hH, Set.indicator_apply, Set.mem_setOf_eq, Set.mem_Iic]
  have hconv : ∀ t : ℝ, ∫ τ, H (t, τ) ∂(volume.restrict (Set.Ioi 0)) = volterraOp K k F t := by
    intro t
    rw [volterraOp_def]
    calc ∫ τ, H (t, τ) ∂(volume.restrict (Set.Ioi 0))
        = ∫ τ in Set.Ioi 0, (Set.Iic t).indicator (fun u => K (t - u) k * F u) τ := by
          simp_rw [hHfun]
      _ = ∫ τ in Set.Ioi 0 ∩ Set.Iic t, K (t - τ) k * F τ :=
          setIntegral_indicator measurableSet_Iic
      _ = ∫ τ in Set.Ioc 0 t, K (t - τ) k * F τ := by rw [Set.Ioi_inter_Iic]
  have hAESM := (hHmeas.aestronglyMeasurable
    (μ := (volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0)))).integral_prod_right'
  exact hAESM.congr (ae_of_all _ hconv)

/-- **Single-step output `MemLp`** (the export consumed by the iterate induction): for
`k ≠ 0`, `F` measurable, and a profile-finite `F`, `A·‖T_K F‖ ∈ L²(0,∞)`. Strong
measurability from `continuous_A` × `aestronglyMeasurable_volterraOp`; finiteness from
domination by the `volterra_absorption_Lp` causal output (which is `MemLp`) via the pointwise
bound and `MemLp.mono'`.

Regime: the half-line `(0, ∞)` at exponent `2`, `k ≠ 0`; parameters `0 ≤ σ`, `0 ≤ λ`,
`0 ≤ s < 1`. -/
theorem memLp_A_volterraOp {σ lam s : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k)
    {F : ℝ → ℂ} (hFmeas : Measurable F)
    (hF : MemLp (fun t => A σ lam s k t * ‖F t‖) 2 (volume.restrict (Set.Ioi 0))) :
    MemLp (fun t => A σ lam s k t * ‖volterraOp K k F t‖) 2 (volume.restrict (Set.Ioi 0)) := by
  have hK0 := memLp_K0maj_one hσ hlam hs0 hs1 hKb hk hKmeas
  obtain ⟨hcmem, _⟩ := volterra_absorption_Lp (p := 2) one_le_two hK0 hF
  have hfmeas : AEStronglyMeasurable (fun t => A σ lam s k t * ‖volterraOp K k F t‖)
      (volume.restrict (Set.Ioi 0)) :=
    (continuous_A hσ hs0 k).aestronglyMeasurable.mul
      (aestronglyMeasurable_volterraOp hKmeas hFmeas).norm
  refine hcmem.mono' hfmeas ((ae_restrict_iff' measurableSet_Ioi).mpr
    (ae_of_all _ (fun t ht => ?_)))
  rw [Real.norm_of_nonneg (mul_nonneg (A_nonneg σ lam s k t) (norm_nonneg _))]
  exact volterraOp_weighted_pointwise_le hσ hlam hs0 (le_of_lt hs1) hKb hk hKmeas hF
    (le_of_lt (Set.mem_Ioi.mp ht))

/-! ## Geometric iterate bound and summability (`cor:picard`, per-term half)

Pure induction on `n` plus `ℝ≥0∞` geometric algebra over the single-step exports above (no
new analysis). The induction carries the weighted profile `MemLp 2` of each iterate
(`memLp_A_volterraOp_iterate`, via `memLp_A_volterraOp`) alongside the geometric `eLpNorm`
contraction (`eLpNorm_A_volterraOp_iterate_le`, via `eLpNorm_A_volterraOp_le`). Because the
single-step `MemLp` export needs the iterate to be measurable, `measurable_volterraOp`
strengthens `aestronglyMeasurable_volterraOp` to a genuine `Measurable` output, propagated
through the iterates by `measurable_volterraOp_iterate`. The contraction ratio satisfies
`ε₀ < 1` under the smallness hypotheses of `KernelNorms` (`eps0_lt_one`), and the closed-form
geometric value `∑' n, ε₀ⁿ = (1 − ε₀)⁻¹` (`tsum_eps0_pow`) is recorded for the Neumann sum. -/

/-- **Measurability of the causal output** (genuine `Measurable`, strengthening
`aestronglyMeasurable_volterraOp`): for `K(·,k)` and `F` measurable, `volterraOp K k F` is
measurable. Same jointly-measurable indicator `1_{τ ≤ t}·K(t−τ,k)·F(τ)` as the `AE` version,
but landing in `StronglyMeasurable` via `StronglyMeasurable.integral_prod_right'` (hence
`Measurable`, `ℂ` being a second-countable metric space). Needed to feed
`memLp_A_volterraOp` at each induction step, where the iterate is not measurable a priori.

Regime: all of `ℝ` -- unlike the `AE` version this carries no measure and no restriction to
`(0, ∞)`; no parameter hypotheses and no kernel bound. -/
theorem measurable_volterraOp
    {K : ℝ → LatticeVec d → ℂ} {k : LatticeVec d} (hKmeas : Measurable fun r => K r k)
    {F : ℝ → ℂ} (hFmeas : Measurable F) :
    Measurable (volterraOp K k F) := by
  set H : ℝ × ℝ → ℂ :=
    fun p => Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1} (fun q => K (q.1 - q.2) k * F q.2) p with hH
  have hHmeas : Measurable H := by
    refine Measurable.indicator ?_ (measurableSet_le measurable_snd measurable_fst)
    exact (hKmeas.comp (measurable_fst.sub measurable_snd)).mul (hFmeas.comp measurable_snd)
  have hHfun : ∀ t τ : ℝ, H (t, τ) = (Set.Iic t).indicator (fun u => K (t - u) k * F u) τ := by
    intro t τ
    simp only [hH, Set.indicator_apply, Set.mem_setOf_eq, Set.mem_Iic]
  have hconv : ∀ t : ℝ, ∫ τ, H (t, τ) ∂(volume.restrict (Set.Ioi 0)) = volterraOp K k F t := by
    intro t
    rw [volterraOp_def]
    calc ∫ τ, H (t, τ) ∂(volume.restrict (Set.Ioi 0))
        = ∫ τ in Set.Ioi 0, (Set.Iic t).indicator (fun u => K (t - u) k * F u) τ := by
          simp_rw [hHfun]
      _ = ∫ τ in Set.Ioi 0 ∩ Set.Iic t, K (t - τ) k * F τ :=
          setIntegral_indicator measurableSet_Iic
      _ = ∫ τ in Set.Ioc 0 t, K (t - τ) k * F τ := by rw [Set.Ioi_inter_Iic]
  have hSM : StronglyMeasurable (fun t => ∫ τ, H (t, τ) ∂(volume.restrict (Set.Ioi 0))) :=
    hHmeas.stronglyMeasurable.integral_prod_right'
  have heq : (fun t => ∫ τ, H (t, τ) ∂(volume.restrict (Set.Ioi 0))) = volterraOp K k F :=
    funext hconv
  rw [← heq]
  exact hSM.measurable

/-- **Measurability of every Volterra iterate** `(volterraOp K k)^[n] H` for `H` measurable.
Iterates `measurable_volterraOp` over `n`. -/
theorem measurable_volterraOp_iterate
    {K : ℝ → LatticeVec d → ℂ} {k : LatticeVec d} (hKmeas : Measurable fun r => K r k)
    {H : ℝ → ℂ} (hHmeas : Measurable H) (n : ℕ) :
    Measurable ((volterraOp K k)^[n] H) := by
  induction n with
  | zero => simpa only [Function.iterate_zero, id_eq] using hHmeas
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact measurable_volterraOp hKmeas ih

/-- **Weighted profile `MemLp 2` of every Volterra iterate**: for `k ≠ 0`, `H` measurable,
and `A·‖H‖ ∈ L²(0,∞)`, each iterate's weighted profile `A·‖(volterraOp K k)^[n] H‖` lies in
`L²(0,∞)`. Induction on `n`: the base case is `H`'s hypothesis; the step applies the
single-step `memLp_A_volterraOp` to `F := (volterraOp K k)^[n] H`, using the carried iterate
measurability and the inductive profile membership.

Regime: the half-line `(0, ∞)` at exponent `2`, `k ≠ 0`, every `n`; parameters `0 ≤ σ`,
`0 ≤ λ`, `0 ≤ s < 1`. -/
theorem memLp_A_volterraOp_iterate {σ lam s : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k)
    {H : ℝ → ℂ} (hHmeas : Measurable H)
    (hH : MemLp (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0))) (n : ℕ) :
    MemLp (fun t => A σ lam s k t * ‖(volterraOp K k)^[n] H t‖) 2
      (volume.restrict (Set.Ioi 0)) := by
  induction n with
  | zero => simpa only [Function.iterate_zero, id_eq] using hH
  | succ n ih =>
      simp_rw [Function.iterate_succ_apply']
      exact memLp_A_volterraOp hσ hlam hs0 hs1 hKb hk hKmeas
        (measurable_volterraOp_iterate hKmeas hHmeas n) ih

/-- **Geometric iterate `eLpNorm` bound** (`cor:picard`'s per-term estimate at `p = 2`, per
mode): for `k ≠ 0`, `H` measurable, and `A·‖H‖ ∈ L²(0,∞)`,
`‖A·‖(volterraOp K k)^[n] H‖‖₂ ≤ ε₀ⁿ·‖A·‖H‖‖₂`.
Induction on `n`: the base case (`n = 0`) is reflexivity after `Function.iterate_zero`,
`pow_zero`, `one_mul`; the step applies the single-step `eLpNorm_A_volterraOp_le` (with the
iterate's profile `MemLp` from `memLp_A_volterraOp_iterate`), chains the inductive bound, and
closes with `pow_succ` arithmetic in `ℝ≥0∞`.

Regime: the half-line `(0, ∞)` at the **fixed** exponent `p = 2` and a **fixed** mode `k ≠ 0`;
the constant `ε₀ⁿ` is `k`-free, which is what makes the paper's `ℓ^q_k(w)` version immediate
but it is not stated here. Parameters `0 ≤ σ`, `0 ≤ λ`, `0 ≤ s < 1`. -/
theorem eLpNorm_A_volterraOp_iterate_le {σ lam s : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k)
    {H : ℝ → ℂ} (hHmeas : Measurable H)
    (hH : MemLp (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0))) (n : ℕ) :
    eLpNorm (fun t => A σ lam s k t * ‖(volterraOp K k)^[n] H t‖) 2
        (volume.restrict (Set.Ioi 0))
      ≤ eps0 σ lam s K ^ n
          * eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0)) := by
  induction n with
  | zero =>
      refine le_of_eq ?_
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
  | succ n ih =>
      have hFmem := memLp_A_volterraOp_iterate hσ hlam hs0 hs1 hKb hk hKmeas hHmeas hH n
      have hstep := eLpNorm_A_volterraOp_le (F := (volterraOp K k)^[n] H)
        hσ hlam hs0 hs1 hKb hk hKmeas hFmem
      simp_rw [Function.iterate_succ_apply']
      calc eLpNorm (fun t => A σ lam s k t * ‖volterraOp K k ((volterraOp K k)^[n] H) t‖) 2
              (volume.restrict (Set.Ioi 0))
          ≤ eps0 σ lam s K
              * eLpNorm (fun t => A σ lam s k t * ‖(volterraOp K k)^[n] H t‖) 2
                  (volume.restrict (Set.Ioi 0)) := hstep
        _ ≤ eps0 σ lam s K
              * (eps0 σ lam s K ^ n
                  * eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0))) :=
            mul_le_mul' le_rfl ih
        _ = eps0 σ lam s K ^ (n + 1)
              * eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0)) := by
            rw [pow_succ]; ring

/-- **`ε₀ < 1`** (geometric summability of the contraction ratio): `ε₀ ≤ ε_β < 1`
(`eps0_le_epsBeta` chained with `epsBeta_lt_one`).

Regime: the smallness window `δ ≤ δ_β = 1/(2·CintBeta)` with `0 < CintBeta`; parameters
`0 ≤ σ`, `0 ≤ β`, `0 ≤ λ`, `0 ≤ s < 1`. -/
theorem eps0_lt_one {σ lam s β : ℝ}
    (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    (hKmeas : ∀ k : LatticeVec d, Measurable fun r => K r k)
    (hCpos : 0 < CintBeta σ lam s β Cstar astar)
    (hδ : δ ≤ deltaBeta σ lam s β Cstar astar) :
    eps0 σ lam s K < 1 :=
  lt_of_le_of_lt (eps0_le_epsBeta hβ K) (epsBeta_lt_one hσ hβ hlam hs0 hs1 hKb hKmeas hCpos hδ)

/-- **Closed-form geometric tsum** `∑' n, ε₀ⁿ = (1 − ε₀)⁻¹` in `ℝ≥0∞` (unconditional,
`ENNReal.tsum_geometric`) -- no smallness hypothesis is needed, since in `ℝ≥0∞` the identity
also holds degenerately at `ε₀ ≥ 1` (both sides `∞`). Recorded as the named input to the
Neumann-series sum. -/
theorem tsum_eps0_pow (σ lam s : ℝ) (K : ℝ → LatticeVec d → ℂ) :
    ∑' n : ℕ, eps0 σ lam s K ^ n = (1 - eps0 σ lam s K)⁻¹ :=
  ENNReal.tsum_geometric (eps0 σ lam s K)

end Volterra
