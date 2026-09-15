import LandauDamping.Volterra.DensityDecayTransfer.Basic

/-!
# Density-decay transfer -- KernelNorms

Kernel-norm finiteness and smallness (`lem:eps-small`). The moment integrand and its
integrability, `Kβmaj(·,k) ∈ L¹(Ioi 0)`, the bound `epsBeta ≤ CintBeta·δ` (`eq:eps-beta`),
and the smallness thresholds: `deltaBeta`, `epsBeta ≤ 1/2`, `epsBeta < 1`,
`CpBeta·epsBeta < 1`.

The genuine content: the per-mode majorant `Kβmaj(·,k)` is in `L¹(Set.Ioi 0)`, with
`L¹`-norm `≤ CintBeta·δ·|k|⁻² ≤ CintBeta·δ` (using `|k| ≥ 1`), hence `ε_β ≤ CintBeta·δ` and
(via `eps0_le_epsBeta`) `ε₀ ≤ ε_β`. Smallness follows: with `δ_β := 1/(2·CintBeta)` we get
`ε_β ≤ 1/2 < 1`, and `CpBeta·ε_β < 1` once `CpBeta·CintBeta·δ* ≤ 1/2` and `δ ≤ δ*`.

The mechanism is the substitution `u = |k|·r`, which turns the pointwise bound
`Kβmaj(r,k) ≤ C*·2^(σ/2)·δ·|k|⁻¹·(moment integrand)(|k|·r)` into the `|k|⁻²` factor after the
scaling change of variables, consuming exactly
`OneDimIntegralEstimates.integrableOn_mul_exp_neg_mul_sq_one_add_sq_rpow_mul_exp_rpow` (R3b)
and the `eq:A-ratio` majorant `K0maj` of `Basic`.

## Migration notes -- the velocity-frequency type

As in `Volterra/DensityDecayTransfer/Basic.lean`, every bracket carries its velocity-frequency
slot in `EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)` rather than the source's sup-normed
`PDEGeometry.X d = Fin d → ℝ`: `latticeVecToX k` is `CylinderFourier.latticeToEuclidean k`,
and `latticeFreqSq k` is `CylinderFourier.latticeNorm k ^ 2` (`latticeNorm_sq`) -- so the
source's `Real.sqrt (latticeFreqSq k)` is spelled `latticeNorm k`. Statements are verbatim
modulo that re-typing. It **shortens** three proofs rather than complicating them: the
source's `latticeFreqSq_nonneg` / `Real.sq_sqrt` / `Real.mul_self_sqrt` steps (needed only to
undo its `√`) all disappear, since `latticeNorm k ^ 2` is already the square. Correspondingly
`one_le_sqrt_latticeFreqSq` is `CylinderFourier.one_le_latticeNorm`,
`one_le_latticeFreqSq` is `CylinderFourier.one_le_latticeNorm_sq`, and
`velocityBracket_smul_latticeVecToX_sq` is
`CylinderFourier.velocityBracket_smul_latticeToEuclidean_sq`.

`velocityBracket_onLine_rpow_half` is a **local** declaration of this module (it was one in
the source too), not a base export.

## Provenance

Migrated from `PDE/HarmonicAnalysis/Volterra/DensityDecayTransfer/KernelNorms.lean` at
TestProject tag `phase4-volterra-split` (`adf5841`), itself the byte-exact second slice of the
2,269-line `DensityDecayTransfer.lean`. Statements verbatim modulo the re-typing above.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped ENNReal BigOperators

namespace Volterra

variable {d : Nat}

/-- The 1-D **moment integrand** whose `Set.Ioi 0` integral is `CintBeta/(C*·2^(σ/2))`:
`u ↦ u·exp(-a*·u²)·(1+u²)^((σ+β)/2)·exp(λ·u^s)`. This is the integrand appearing in
`CintBeta` and the target of the R3b integrability lemma after the substitution `u = |k|r`. -/
noncomputable def momentIntegrand (σ β astar lam s : ℝ) (u : ℝ) : ℝ :=
  u * Real.exp (-(astar * u ^ 2)) * (1 + u ^ 2) ^ ((σ + β) / 2) * Real.exp (lam * u ^ s)

theorem momentIntegrand_def (σ β astar lam s u : ℝ) :
    momentIntegrand σ β astar lam s u
      = u * Real.exp (-(astar * u ^ 2)) * (1 + u ^ 2) ^ ((σ + β) / 2) * Real.exp (lam * u ^ s) :=
  rfl

/-- Nonnegativity of the moment integrand for `0 ≤ u`. -/
theorem momentIntegrand_nonneg {σ β astar lam s u : ℝ} (hu : 0 ≤ u) :
    0 ≤ momentIntegrand σ β astar lam s u := by
  rw [momentIntegrand_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg hu (Real.exp_pos _).le)
    (Real.rpow_nonneg (by positivity) _)) (Real.exp_pos _).le

/-- **R3b consumption**: the moment integrand is integrable on `Set.Ioi 0`. Reduces
verbatim (`neg_mul` to align `-a*u²` with `-(a*u²)`) to
`OneDimIntegralEstimates.integrableOn_mul_exp_neg_mul_sq_one_add_sq_rpow_mul_exp_rpow`
with `a := astar`, `n := σ + β`.

Regime: the half-line `(0, ∞)`; the sub-Gaussian exponent must satisfy `0 ≤ s < 1` (at
`s = 1` the `exp(λu)` factor is not beaten by `exp(-a*u²)` uniformly in `λ` at the level of
this proof's threshold argument), the Gaussian rate `0 < a*`, and `0 ≤ σ + β`. -/
theorem integrableOn_momentIntegrand {σ β astar lam s : ℝ}
    (hσβ : 0 ≤ σ + β) (hastar : 0 < astar) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    IntegrableOn (fun u => momentIntegrand σ β astar lam s u) (Set.Ioi 0) := by
  have h := OneDimIntegralEstimates.integrableOn_mul_exp_neg_mul_sq_one_add_sq_rpow_mul_exp_rpow
    (a := astar) (n := σ + β) (lam := lam) (s := s) hastar hσβ hlam hs0 hs1
  have heq : (fun u => momentIntegrand σ β astar lam s u)
      = (fun u : ℝ => u * Real.exp (-astar * u ^ 2) * (1 + u ^ 2) ^ ((σ + β) / 2)
          * Real.exp (lam * u ^ s)) := by
    funext u; simp only [momentIntegrand_def, neg_mul]
  rw [heq]; exact h

/-- The integral constant `CintBeta` is nonnegative (for `0 ≤ C*`), since the moment
integrand is nonnegative on `Set.Ioi 0` and `2^(σ/2) ≥ 0`. -/
theorem CintBeta_nonneg {σ lam s β astar Cstar : ℝ} (hCstar : 0 ≤ Cstar) :
    0 ≤ CintBeta σ lam s β Cstar astar := by
  unfold CintBeta
  apply mul_nonneg (mul_nonneg hCstar (Real.rpow_nonneg (by norm_num) _))
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  have hu0 : 0 ≤ u := le_of_lt (Set.mem_Ioi.mp hu)
  have hnn := momentIntegrand_nonneg (σ := σ) (β := β) (astar := astar) (lam := lam) (s := s) hu0
  rwa [momentIntegrand_def] at hnn

/-- **On-line separation bracket as a scaled bracket**: for any exponent `μ` and any real `r`,
`⟨kr⟩^μ = (1 + (|k|·r)²)^(μ/2)` with `|k| = latticeNorm k`, from
`velocityBracket_smul_latticeToEuclidean_sq` (`⟨kr⟩² = 1 + r²|k|²`).

Regime: **all** real `r` and **all** `μ`, and every `k` (including `k = 0`, where both sides
are `1`); no sign hypothesis is needed because `velocityBracket ≥ 1 > 0`. -/
theorem velocityBracket_onLine_rpow_half (μ r : ℝ) (k : LatticeVec d) :
    velocityBracket (r • latticeToEuclidean k) ^ μ
      = (1 + (latticeNorm k * r) ^ 2) ^ (μ / 2) := by
  have hvb2 : velocityBracket (r • latticeToEuclidean k) ^ (2 : ℕ)
      = 1 + (latticeNorm k * r) ^ 2 := by
    rw [velocityBracket_smul_latticeToEuclidean_sq, mul_pow]; ring
  rw [← hvb2, ← Real.rpow_natCast (velocityBracket (r • latticeToEuclidean k)) 2,
    ← Real.rpow_mul (velocityBracket_nonneg _)]
  rw [show ((2 : ℕ) : ℝ) * (μ / 2) = μ by rw [Nat.cast_ofNat]; ring]

/-- **Pointwise majorant of `Kβmaj` by a scaled moment integrand** (the crux of the
`L¹`-norm bound). For `r > 0` and `k ≠ 0`, the model kernel bound gives
`Kβmaj(r,k) ≤ C*·2^(σ/2)·δ·|k|⁻¹·(moment integrand)(|k|·r)`,
i.e. combining `⟨kr⟩^β·⟨kr⟩^σ = ⟨kr⟩^(σ+β) = (1+(|k|r)²)^((σ+β)/2)` with the Gaussian
kernel bound `‖K(r,k)‖ ≤ C*·δ·r·exp(-a*|k|²r²)`.

Regime: `r ∈ (0, ∞)` and `k ≠ 0` -- exactly the domain of `ModelKernelBound`'s clause. -/
theorem Kβmaj_le_scaledMoment {σ lam s β : ℝ}
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ}
    (hKb : ModelKernelBound K Cstar astar δ)
    {r : ℝ} (hr : r ∈ Set.Ioi (0 : ℝ)) {k : LatticeVec d} (hk : k ≠ 0) :
    Kβmaj σ lam s β K r k
      ≤ (Cstar * (2 : ℝ) ^ (σ / 2) * δ * (latticeNorm k)⁻¹)
          * momentIntegrand σ β astar lam s (latticeNorm k * r) := by
  have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
  have hnkpos : (0 : ℝ) < latticeNorm k := lt_of_lt_of_le one_pos (one_le_latticeNorm hk)
  have hnk0 : latticeNorm k ≠ 0 := ne_of_gt hnkpos
  have hvbpos := velocityBracket_pos (r • latticeToEuclidean k)
  have hker : ‖K r k‖ ≤ Cstar * δ * r * Real.exp (-(astar * latticeNorm k ^ 2 * r ^ 2)) :=
    hKb.2.2.2 r hr0 k hk
  have hpref : (0 : ℝ) ≤ (2 : ℝ) ^ (σ / 2) * velocityBracket (r • latticeToEuclidean k) ^ (σ + β)
      * Real.exp (lam * (latticeNorm k * r) ^ s) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (velocityBracket_nonneg _) _)) (Real.exp_pos _).le
  have hbr : velocityBracket (r • latticeToEuclidean k) ^ (σ + β)
      = (1 + (latticeNorm k * r) ^ 2) ^ ((σ + β) / 2) :=
    velocityBracket_onLine_rpow_half (σ + β) r k
  have hexp : Real.exp (-(astar * latticeNorm k ^ 2 * r ^ 2))
      = Real.exp (-(astar * (latticeNorm k * r) ^ 2)) := by
    congr 1; rw [mul_pow]; ring
  rw [Kβmaj_def, K0maj_def]
  calc velocityBracket (r • latticeToEuclidean k) ^ β
          * ((2 : ℝ) ^ (σ / 2) * velocityBracket (r • latticeToEuclidean k) ^ σ
              * Real.exp (lam * (latticeNorm k * r) ^ s) * ‖K r k‖)
        = ((2 : ℝ) ^ (σ / 2) * velocityBracket (r • latticeToEuclidean k) ^ (σ + β)
            * Real.exp (lam * (latticeNorm k * r) ^ s)) * ‖K r k‖ := by
          rw [Real.rpow_add hvbpos]; ring
      _ ≤ ((2 : ℝ) ^ (σ / 2) * velocityBracket (r • latticeToEuclidean k) ^ (σ + β)
            * Real.exp (lam * (latticeNorm k * r) ^ s))
            * (Cstar * δ * r * Real.exp (-(astar * latticeNorm k ^ 2 * r ^ 2))) :=
          mul_le_mul_of_nonneg_left hker hpref
      _ = (Cstar * (2 : ℝ) ^ (σ / 2) * δ * (latticeNorm k)⁻¹)
            * momentIntegrand σ β astar lam s (latticeNorm k * r) := by
          rw [momentIntegrand_def, hbr, hexp]
          field_simp

/-- The scaled moment majorant `r ↦ c·(moment integrand)(|k|·r)` is integrable on
`Set.Ioi 0` (change of variables `integrableOn_Ioi_comp_mul_left_iff` + R3b).

Regime: `(0, ∞)` and `k ≠ 0` (needed so the dilation factor `|k|` is positive and the
change of variables maps `Ioi 0` onto itself). -/
theorem scaledMoment_integrableOn {σ β astar lam s : ℝ}
    (hσβ : 0 ≤ σ + β) (hastar : 0 < astar) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (c : ℝ) {k : LatticeVec d} (hk : k ≠ 0) :
    IntegrableOn
      (fun r => c * momentIntegrand σ β astar lam s (latticeNorm k * r))
      (Set.Ioi 0) := by
  have hnkpos : (0 : ℝ) < latticeNorm k := lt_of_lt_of_le one_pos (one_le_latticeNorm hk)
  have hbase : IntegrableOn
      (fun r => momentIntegrand σ β astar lam s (latticeNorm k * r)) (Set.Ioi 0) := by
    have hiff := (integrableOn_Ioi_comp_mul_left_iff
      (fun u => momentIntegrand σ β astar lam s u) 0 hnkpos).mpr
    simp only [mul_zero] at hiff
    exact hiff (integrableOn_momentIntegrand hσβ hastar hlam hs0 hs1)
  exact hbase.const_mul c

/-- The exact value of the scaled moment integral: `∫₀^∞ c·(moment integrand)(|k|·r) dr`
equals `CintBeta·δ·|k|⁻²` once `c = C*·2^(σ/2)·δ·|k|⁻¹` (using `|k|⁻¹·|k|⁻¹ = (|k|²)⁻¹`).

Regime: `(0, ∞)` and `k ≠ 0`; an exact identity, no integrability hypothesis needed
(`integral_comp_mul_left_Ioi` is unconditional). -/
theorem scaledMoment_integral_eq {σ lam s β astar : ℝ} (Cstar δ : ℝ)
    {k : LatticeVec d} (hk : k ≠ 0) :
    ∫ r in Set.Ioi 0, (Cstar * (2 : ℝ) ^ (σ / 2) * δ * (latticeNorm k)⁻¹)
        * momentIntegrand σ β astar lam s (latticeNorm k * r)
      = CintBeta σ lam s β Cstar astar * δ * (latticeNorm k ^ 2)⁻¹ := by
  have hnkpos : (0 : ℝ) < latticeNorm k := lt_of_lt_of_le one_pos (one_le_latticeNorm hk)
  have hcomp : ∫ r in Set.Ioi 0, momentIntegrand σ β astar lam s (latticeNorm k * r)
      = (latticeNorm k)⁻¹ * ∫ u in Set.Ioi 0, momentIntegrand σ β astar lam s u := by
    have h := integral_comp_mul_left_Ioi (fun u => momentIntegrand σ β astar lam s u) 0 hnkpos
    simp only [mul_zero, smul_eq_mul] at h
    exact h
  have hLinv : (latticeNorm k)⁻¹ * (latticeNorm k)⁻¹ = (latticeNorm k ^ 2)⁻¹ := by
    rw [← mul_inv, ← pow_two]
  rw [integral_const_mul, hcomp]
  simp only [CintBeta, momentIntegrand_def]
  rw [← hLinv]
  ring

/-- **`Kβmaj(·,k) ∈ L¹(Set.Ioi 0)`** for `k ≠ 0` under the model kernel bound:
dominate `Kβmaj` by the integrable scaled moment majorant.

Regime: `(0, ∞)`, `k ≠ 0`; parameters `0 ≤ σ`, `0 ≤ β`, `0 ≤ λ`, `0 ≤ s < 1`. -/
theorem Kβmaj_integrableOn {σ lam s β : ℝ}
    (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k) :
    IntegrableOn (fun r => Kβmaj σ lam s β K r k) (Set.Ioi 0) := by
  have hastar : 0 < astar := hKb.2.1
  have hscaled := scaledMoment_integrableOn (add_nonneg hσ hβ) hastar hlam hs0 hs1
    (Cstar * (2 : ℝ) ^ (σ / 2) * δ * (latticeNorm k)⁻¹) hk
  refine Integrable.mono' hscaled
    (measurable_Kβmaj hs0 k hKmeas).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun r hr => ?_))
  rw [Real.norm_of_nonneg (Kβmaj_nonneg σ lam s β K r k)]
  exact Kβmaj_le_scaledMoment hKb hr hk

/-- **`L¹`-norm bound with the sharp `|k|⁻²` factor**:
`∫₀^∞ Kβmaj(·,k) ≤ CintBeta·δ·(|k|²)⁻¹`.

Regime: `(0, ∞)`, `k ≠ 0`; parameters `0 ≤ σ`, `0 ≤ β`, `0 ≤ λ`, `0 ≤ s < 1`. -/
theorem Kβmaj_setIntegral_le {σ lam s β : ℝ}
    (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k) :
    ∫ r in Set.Ioi 0, Kβmaj σ lam s β K r k
      ≤ CintBeta σ lam s β Cstar astar * δ * (latticeNorm k ^ 2)⁻¹ := by
  have hastar : 0 < astar := hKb.2.1
  have hint := Kβmaj_integrableOn hσ hβ hlam hs0 hs1 hKb hk hKmeas
  have hscaled := scaledMoment_integrableOn (add_nonneg hσ hβ) hastar hlam hs0 hs1
    (Cstar * (2 : ℝ) ^ (σ / 2) * δ * (latticeNorm k)⁻¹) hk
  calc ∫ r in Set.Ioi 0, Kβmaj σ lam s β K r k
      ≤ ∫ r in Set.Ioi 0, (Cstar * (2 : ℝ) ^ (σ / 2) * δ * (latticeNorm k)⁻¹)
          * momentIntegrand σ β astar lam s (latticeNorm k * r) :=
        setIntegral_mono_on hint hscaled measurableSet_Ioi
          (fun r hr => Kβmaj_le_scaledMoment hKb hr hk)
    _ = CintBeta σ lam s β Cstar astar * δ * (latticeNorm k ^ 2)⁻¹ :=
        scaledMoment_integral_eq Cstar δ hk

/-- **Per-mode `eLpNorm` bound**: `‖Kβmaj(·,k)‖_{L¹(Ioi 0)} ≤ CintBeta·δ`, using
`(|k|²)⁻¹ ≤ 1` (i.e. the integer quantization `|k| ≥ 1`).

Regime: `(0, ∞)`, `k ≠ 0` -- and `k ≠ 0` is what makes `|k| ≥ 1` and hence the mode-uniform
constant `k`-free; parameters `0 ≤ σ`, `0 ≤ β`, `0 ≤ λ`, `0 ≤ s < 1`. -/
theorem eLpNorm_Kβmaj_le {σ lam s β : ℝ}
    (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k) :
    eLpNorm (fun r => Kβmaj σ lam s β K r k) 1 (volume.restrict (Set.Ioi (0 : ℝ)))
      ≤ ENNReal.ofReal (CintBeta σ lam s β Cstar astar * δ) := by
  have hint := Kβmaj_integrableOn hσ hβ hlam hs0 hs1 hKb hk hKmeas
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] (fun r => Kβmaj σ lam s β K r k) :=
    ae_of_all _ (fun r => Kβmaj_nonneg σ lam s β K r k)
  have hCδ : 0 ≤ CintBeta σ lam s β Cstar astar * δ :=
    mul_nonneg (CintBeta_nonneg hKb.1) hKb.2.2.1
  have hLpos : (0 : ℝ) < latticeNorm k ^ 2 :=
    lt_of_lt_of_le zero_lt_one (one_le_latticeNorm_sq hk)
  have hkbound : ∫ r in Set.Ioi 0, Kβmaj σ lam s β K r k
      ≤ CintBeta σ lam s β Cstar astar * δ := by
    refine le_trans (Kβmaj_setIntegral_le hσ hβ hlam hs0 hs1 hKb hk hKmeas) ?_
    calc CintBeta σ lam s β Cstar astar * δ * (latticeNorm k ^ 2)⁻¹
        ≤ CintBeta σ lam s β Cstar astar * δ * 1 := by
          apply mul_le_mul_of_nonneg_left _ hCδ
          rw [inv_le_one₀ hLpos]; exact one_le_latticeNorm_sq hk
      _ = CintBeta σ lam s β Cstar astar * δ := mul_one _
  rw [eLpNorm_one_eq_lintegral_enorm]
  calc ∫⁻ r, ‖Kβmaj σ lam s β K r k‖ₑ ∂(volume.restrict (Set.Ioi 0))
      = ∫⁻ r, ENNReal.ofReal (Kβmaj σ lam s β K r k) ∂(volume.restrict (Set.Ioi 0)) :=
        lintegral_congr (fun r => by rw [Real.enorm_of_nonneg (Kβmaj_nonneg σ lam s β K r k)])
    _ = ENNReal.ofReal (∫ r in Set.Ioi 0, Kβmaj σ lam s β K r k) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ ≤ ENNReal.ofReal (CintBeta σ lam s β Cstar astar * δ) := ENNReal.ofReal_le_ofReal hkbound

/-- **`ε_β ≤ CintBeta·δ`** (`eq:eps-beta`): the weighted mode-uniform Volterra constant is
bounded by the `k`-free integral constant times `δ`.

Regime: the `⨆` is over the **nonzero** modes `k ≠ 0` (`epsBeta`'s own index type), on the
time half-line `(0, ∞)`; parameters `0 ≤ σ`, `0 ≤ β`, `0 ≤ λ`, `0 ≤ s < 1`. -/
theorem epsBeta_le {σ lam s β : ℝ}
    (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    (hKmeas : ∀ k : LatticeVec d, Measurable fun r => K r k) :
    epsBeta σ lam s β K ≤ ENNReal.ofReal (CintBeta σ lam s β Cstar astar * δ) := by
  unfold epsBeta
  refine iSup_le (fun k => ?_)
  exact eLpNorm_Kβmaj_le hσ hβ hlam hs0 hs1 hKb k.2 (hKmeas k.1)

/-- **`ε₀ ≤ CintBeta·δ`** (`eq:eps-beta`, monotone form): `ε₀ ≤ ε_β` chained with
`epsBeta_le`. Same regime as `epsBeta_le`. -/
theorem eps0_le {σ lam s β : ℝ}
    (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    (hKmeas : ∀ k : LatticeVec d, Measurable fun r => K r k) :
    eps0 σ lam s K ≤ ENNReal.ofReal (CintBeta σ lam s β Cstar astar * δ) :=
  le_trans (eps0_le_epsBeta hβ K) (epsBeta_le hσ hβ hlam hs0 hs1 hKb hKmeas)

/-- **Smallness threshold** `δ_β := 1/(2·CintBeta)` (`lem:eps-small`). -/
noncomputable def deltaBeta (σ lam s β Cstar astar : ℝ) : ℝ :=
  1 / (2 * CintBeta σ lam s β Cstar astar)

/-- **Smallness** (`lem:eps-small`): for `0 < CintBeta` and `δ ≤ δ_β`, `ε_β ≤ 1/2`.

Regime: the smallness window `δ ≤ δ_β = 1/(2·CintBeta)` with `0 < CintBeta` (strict
positivity is a hypothesis here; it is supplied downstream for the Vlasov-Poisson kernel);
parameters `0 ≤ σ`, `0 ≤ β`, `0 ≤ λ`, `0 ≤ s < 1`. -/
theorem epsBeta_le_half {σ lam s β : ℝ}
    (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    (hKmeas : ∀ k : LatticeVec d, Measurable fun r => K r k)
    (hCpos : 0 < CintBeta σ lam s β Cstar astar)
    (hδ : δ ≤ deltaBeta σ lam s β Cstar astar) :
    epsBeta σ lam s β K ≤ ENNReal.ofReal (1 / 2) := by
  refine le_trans (epsBeta_le hσ hβ hlam hs0 hs1 hKb hKmeas) (ENNReal.ofReal_le_ofReal ?_)
  have hCne : CintBeta σ lam s β Cstar astar ≠ 0 := ne_of_gt hCpos
  calc CintBeta σ lam s β Cstar astar * δ
      ≤ CintBeta σ lam s β Cstar astar * deltaBeta σ lam s β Cstar astar :=
        mul_le_mul_of_nonneg_left hδ hCpos.le
    _ = 1 / 2 := by
        rw [deltaBeta, mul_one_div, div_eq_iff (mul_ne_zero two_ne_zero hCne)]; ring

/-- **`ε_β < 1`** (`lem:eps-small`) under the smallness threshold `δ ≤ δ_β`; same regime as
`epsBeta_le_half`. -/
theorem epsBeta_lt_one {σ lam s β : ℝ}
    (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    (hKmeas : ∀ k : LatticeVec d, Measurable fun r => K r k)
    (hCpos : 0 < CintBeta σ lam s β Cstar astar)
    (hδ : δ ≤ deltaBeta σ lam s β Cstar astar) :
    epsBeta σ lam s β K < 1 :=
  lt_of_le_of_lt (epsBeta_le_half hσ hβ hlam hs0 hs1 hKb hKmeas hCpos hδ)
    (ENNReal.ofReal_lt_one.mpr (by norm_num))

/-- **`CpBeta·ε_β < 1`**: the smallness product feeding the pointwise absorption.

Regime: the smallness window `δ ≤ δ*` where the threshold `δ*` satisfies
`CpBeta·CintBeta·δ* ≤ 1/2` -- note this is the **product** threshold, strictly stronger than
`deltaBeta`, because the Peetre constant `CpBeta = 2^(β/2)` must also be absorbed;
parameters `0 ≤ σ`, `0 ≤ β`, `0 ≤ λ`, `0 ≤ s < 1`. -/
theorem CpBeta_mul_epsBeta_lt_one {σ lam s β : ℝ}
    (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    (hKmeas : ∀ k : LatticeVec d, Measurable fun r => K r k)
    {δstar : ℝ}
    (hδstar : CpBeta β * CintBeta σ lam s β Cstar astar * δstar ≤ 1 / 2)
    (hδ : δ ≤ δstar) :
    ENNReal.ofReal (CpBeta β) * epsBeta σ lam s β K < 1 := by
  have hCp : 0 ≤ CpBeta β := by rw [CpBeta_def]; positivity
  have hCint : 0 ≤ CintBeta σ lam s β Cstar astar := CintBeta_nonneg hKb.1
  calc ENNReal.ofReal (CpBeta β) * epsBeta σ lam s β K
      ≤ ENNReal.ofReal (CpBeta β) * ENNReal.ofReal (CintBeta σ lam s β Cstar astar * δ) :=
        by gcongr; exact epsBeta_le hσ hβ hlam hs0 hs1 hKb hKmeas
    _ = ENNReal.ofReal (CpBeta β * (CintBeta σ lam s β Cstar astar * δ)) :=
        (ENNReal.ofReal_mul hCp).symm
    _ ≤ ENNReal.ofReal (1 / 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc CpBeta β * (CintBeta σ lam s β Cstar astar * δ)
            = CpBeta β * CintBeta σ lam s β Cstar astar * δ := by ring
          _ ≤ CpBeta β * CintBeta σ lam s β Cstar astar * δstar :=
              mul_le_mul_of_nonneg_left hδ (mul_nonneg hCp hCint)
          _ ≤ 1 / 2 := hδstar
    _ < 1 := ENNReal.ofReal_lt_one.mpr (by norm_num)

end Volterra
