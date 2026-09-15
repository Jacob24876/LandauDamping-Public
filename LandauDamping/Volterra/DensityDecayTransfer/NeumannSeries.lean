import LandauDamping.Base.CountableMinkowskiL2
import LandauDamping.Volterra.DensityDecayTransfer.VolterraOperator

/-!
# Density-decay transfer -- NeumannSeries

The Neumann sum `ρ_N = ∑' n, (T_K)^[n] H` (`cor:picard`), its a-priori weighted `L²`
finiteness with constant `(1−ε₀)⁻¹`, and the fact that it solves `eq:volterra` a.e.

The representation-fixing node of the development: everything downstream that speaks of "the"
solution of the per-mode Volterra equation is either this constructed object or an arbitrary
solution hypothesised to satisfy the same identity.

## The countable `L²` Minkowski input

Summing the iterate decomposition needs the countable triangle inequality
`eLpNorm (fun x => ∑' n, f n x) 2 μ ≤ ∑' n, eLpNorm (f n) 2 μ`, which Mathlib does not have
(its countable variant is `private` and Cauchy-specific). It is supplied by
`MeasureTheory.eLpNorm_two_tsum_le` in `LandauDamping/Base/CountableMinkowskiL2.lean` --
domain-agnostic content, quarantined under `Base/` as a D1 promotion candidate rather than
kept here where no other consumer could find it. This module `open MeasureTheory`, so the call
sites read unqualified.

## Migration notes -- the velocity-frequency type

As in `Basic.lean`, `KernelNorms.lean` and `VolterraOperator.lean`, every bracket carries its
velocity-frequency slot in `EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)` rather than the
source's sup-normed `PDEGeometry.X d = Fin d → ℝ`: `latticeVecToX k` is
`CylinderFourier.latticeToEuclidean k`, `sgWeight_def` is `sobolevGevreyWeight_apply`, and
`latticeFreqSq k` is `CylinderFourier.latticeNorm k ^ 2` (`latticeNorm_sq`). Statements are
verbatim modulo that re-typing, which changes no real number. The only proof-body difference
is in `volterra_slice_gate`, whose Gaussian-factor step drops the source's
`latticeFreqSq_nonneg k` in favour of `sq_nonneg _`.

## Provenance

Migrated from `PDE/HarmonicAnalysis/Volterra/DensityDecayTransfer/NeumannSeries.lean` at
TestProject tag `phase4-volterra-split` (`adf5841`), itself the byte-exact fourth slice of the
2,269-line `DensityDecayTransfer.lean`. Statements verbatim modulo the re-typing above. The
source's seven countable-`L²` Minkowski declarations were split out to
`LandauDamping/Base/CountableMinkowskiL2.lean` verbatim (statements, proofs and
`maxHeartbeats` guards unchanged; only the enclosing namespace differs), so this module holds
10 of the source file's 17 declarations.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped ENNReal BigOperators

namespace Volterra

variable {d : Nat}

/-! ## The Neumann sum, its a-priori `L²` finiteness, and `eq:volterra` -/

/-- The on-line weight is `≥ 1` (for `σ, λ ≥ 0`): both `⟨k,kt⟩^σ ≥ 1` and
`exp(λ⟨k,kt⟩^s) ≥ 1`.

Regime: all real `t` and every `k` (including `k = 0`, where the on-line bracket is still
`≥ 1`); the sign hypotheses `0 ≤ σ`, `0 ≤ λ` are essential -- at negative `σ` the weight
drops below `1`. No hypothesis on `s`. -/
theorem one_le_A {σ lam s : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (k : LatticeVec d) (t : ℝ) :
    1 ≤ A σ lam s k t := by
  rw [A_def, sobolevGevreyWeight_apply]
  have hb : 1 ≤ mixedBracket k (t • latticeToEuclidean k) :=
    one_le_mixedBracket_onLine t k
  have h1 : 1 ≤ mixedBracket k (t • latticeToEuclidean k) ^ σ := Real.one_le_rpow hb hσ
  have h2 : 1 ≤ Real.exp (lam * mixedBracket k (t • latticeToEuclidean k) ^ s) :=
    Real.one_le_exp (mul_nonneg hlam (Real.rpow_nonneg (le_trans zero_le_one hb) s))
  exact le_trans h1 (le_mul_of_one_le_right (le_trans zero_le_one h1) h2)

/-- **Neumann series** `ρ_N(t) = ∑' n, (T_K)^[n] H t` (`cor:picard`'s
`ρ = ∑_{n≥0} T_K^n H`). The representation-fixing object for the density-decay transfer.

Regime: defined at every real `t`; where the series fails to converge the `tsum` is `0` by
Mathlib's convention, so the object is only meaningful on the a.e.-summability set supplied by
`ae_summable_iterate`. -/
noncomputable def rhoNeumann (K : ℝ → LatticeVec d → ℂ) (k : LatticeVec d) (H : ℝ → ℂ) : ℝ → ℂ :=
  fun t => ∑' n : ℕ, ((volterraOp K k)^[n] H) t

theorem rhoNeumann_def (K : ℝ → LatticeVec d → ℂ) (k : LatticeVec d) (H : ℝ → ℂ) (t : ℝ) :
    rhoNeumann K k H t = ∑' n : ℕ, ((volterraOp K k)^[n] H) t := rfl

/-- The weighted `L²` norm of a real-scaled `ℂ`-function `(↑A)·g` equals that of `A·‖g‖`.
The bookkeeping lemma that lets the countable Minkowski toolkit (stated for a
`NormedAddCommGroup`-valued family, here `ℂ`) be applied to the real profiles the transfer
estimates are phrased in.

Regime: any measure `μ` on `ℝ`, exponent `2`, all parameters -- it is an identity, using only
`A ≥ 0`. -/
theorem eLpNorm_A_mul_eq (σ lam s : ℝ) (k : LatticeVec d) (g : ℝ → ℂ) (μ : Measure ℝ) :
    eLpNorm (fun t => (A σ lam s k t : ℂ) * g t) 2 μ
      = eLpNorm (fun t => A σ lam s k t * ‖g t‖) 2 μ := by
  rw [← eLpNorm_norm (fun t => (A σ lam s k t : ℂ) * g t)]
  have hfun : (fun t => ‖(A σ lam s k t : ℂ) * g t‖) = (fun t => A σ lam s k t * ‖g t‖) := by
    funext t
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (A_nonneg σ lam s k t)]
  rw [hfun]

set_option maxHeartbeats 1000000 in
-- The `set`-bound family `F` is a `ℂ`-valued function of two arguments carrying six
-- weight parameters, and `eLpNorm_A_mul_eq` is rewritten under a binder inside a
-- `tsum`; the resulting unification exceeds the default budget.
/-- **A-priori `L²` finiteness of the Neumann profile** (`cor:picard`'s absolute-convergence
half, at `p = 2` per mode): the weighted profile `A·‖ρ_N‖` has `L²` norm
`≤ (1−ε₀)⁻¹·‖A·‖H‖‖₂`. Countable `L²` Minkowski over the iterate decomposition + the geometric
iterate bound + the `ℝ≥0∞` geometric sum `∑ ε₀ⁿ = (1−ε₀)⁻¹`.

Regime: the half-line `(0, ∞)` at the **fixed** exponent `p = 2` and a **fixed** mode `k ≠ 0`;
parameters `0 ≤ σ`, `0 ≤ λ`, `0 ≤ s < 1`. No smallness hypothesis is needed for the
inequality itself -- at `ε₀ ≥ 1` the right-hand side is `∞`; smallness is what makes it
useful, and is what `memLp_A_rhoNeumann` adds. -/
theorem eLpNorm_A_rhoNeumann_le {σ lam s : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    (hKmeas : ∀ k : LatticeVec d, Measurable fun r => K r k)
    {k : LatticeVec d} (hk : k ≠ 0)
    {H : ℝ → ℂ} (hHmeas : Measurable H)
    (hH : MemLp (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0))) :
    eLpNorm (fun t => A σ lam s k t * ‖rhoNeumann K k H t‖) 2 (volume.restrict (Set.Ioi 0))
      ≤ (1 - eps0 σ lam s K)⁻¹
        * eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0)) := by
  set μ := volume.restrict (Set.Ioi (0:ℝ)) with hμ
  set F : ℕ → ℝ → ℂ := fun n t => (A σ lam s k t : ℂ) * (volterraOp K k)^[n] H t with hF
  have hFmeas : ∀ n, AEStronglyMeasurable (F n) μ := fun n =>
    (Complex.continuous_ofReal.comp (continuous_A hσ hs0 k)).aestronglyMeasurable.mul
      (measurable_volterraOp_iterate (hKmeas k) hHmeas n).aestronglyMeasurable
  have hFbound : ∀ n, eLpNorm (F n) 2 μ
      ≤ eps0 σ lam s K ^ n * eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 μ := by
    intro n
    simp only [hF]
    rw [eLpNorm_A_mul_eq σ lam s k ((volterraOp K k)^[n] H) μ]
    exact eLpNorm_A_volterraOp_iterate_le hσ hlam hs0 hs1 hKb hk (hKmeas k) hHmeas hH n
  have htsum_eq :
      (fun t => ∑' n, F n t) = (fun t => (A σ lam s k t : ℂ) * rhoNeumann K k H t) := by
    funext t
    simp only [hF]
    rw [rhoNeumann_def]
    exact tsum_mul_left
  have hmink := eLpNorm_two_tsum_le hFmeas
  rw [htsum_eq, eLpNorm_A_mul_eq σ lam s k (rhoNeumann K k H) μ] at hmink
  refine le_trans hmink ?_
  calc ∑' n, eLpNorm (F n) 2 μ
      ≤ ∑' n, eps0 σ lam s K ^ n * eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 μ :=
        ENNReal.tsum_le_tsum hFbound
    _ = (∑' n, eps0 σ lam s K ^ n) * eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 μ :=
        ENNReal.tsum_mul_right
    _ = (1 - eps0 σ lam s K)⁻¹ * eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 μ := by
        rw [tsum_eps0_pow]

set_option maxHeartbeats 1000000 in
-- Long proof: it repeats the geometric `tsum` estimate of `eLpNorm_A_rhoNeumann_le` and
-- then walks the `ℝ≥0∞` → `ℝ≥0` → `ℝ` summability ladder
-- (`ENNReal.tsum_coe_ne_top_iff_summable`, `NNReal.summable_coe`, `Summable.of_norm`);
-- the default budget is not enough for the whole chain.
/-- **A.e. summability of the iterate series** under the smallness hypotheses. From
`∫⁻ (∑' ‖A·iterateₙ‖ₑ)² < ∞` (finite by `eLpNorm_A_rhoNeumann_le`) we get
`∑' ‖A·iterateₙ‖ₑ < ∞` a.e., hence absolute (and so genuine) summability of the per-mode
iterate series for a.e. `t`.

Regime: a.e. `t` on the half-line `(0, ∞)`, a **fixed** mode `k ≠ 0`; the smallness window
`δ ≤ δ_β` with `0 < CintBeta` is essential here (it is what makes `(1−ε₀)⁻¹ ≠ ∞`), unlike in
`eLpNorm_A_rhoNeumann_le`. Parameters `0 ≤ σ`, `0 ≤ β`, `0 ≤ λ`, `0 ≤ s < 1`. -/
theorem ae_summable_iterate {σ lam s β : ℝ}
    (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    (hKmeas : ∀ k : LatticeVec d, Measurable fun r => K r k)
    (hCpos : 0 < CintBeta σ lam s β Cstar astar)
    (hδ : δ ≤ deltaBeta σ lam s β Cstar astar)
    {k : LatticeVec d} (hk : k ≠ 0)
    {H : ℝ → ℂ} (hHmeas : Measurable H)
    (hH : MemLp (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0))) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0:ℝ))),
      Summable (fun n => (volterraOp K k)^[n] H t) := by
  set μ := volume.restrict (Set.Ioi (0:ℝ)) with hμ
  set F : ℕ → ℝ → ℂ := fun n t => (A σ lam s k t : ℂ) * (volterraOp K k)^[n] H t with hF
  have hFmeas : ∀ n, AEStronglyMeasurable (F n) μ := fun n =>
    (Complex.continuous_ofReal.comp (continuous_A hσ hs0 k)).aestronglyMeasurable.mul
      (measurable_volterraOp_iterate (hKmeas k) hHmeas n).aestronglyMeasurable
  have hFbound : ∀ n, eLpNorm (F n) 2 μ
      ≤ eps0 σ lam s K ^ n * eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 μ := by
    intro n
    simp only [hF]
    rw [eLpNorm_A_mul_eq σ lam s k ((volterraOp K k)^[n] H) μ]
    exact eLpNorm_A_volterraOp_iterate_le hσ hlam hs0 hs1 hKb hk (hKmeas k) hHmeas hH n
  have hTfin : ∑' n, eLpNorm (F n) 2 μ < ∞ := by
    have hb : ∑' n, eLpNorm (F n) 2 μ
        ≤ (1 - eps0 σ lam s K)⁻¹ * eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 μ := by
      calc ∑' n, eLpNorm (F n) 2 μ
          ≤ ∑' n, eps0 σ lam s K ^ n * eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 μ :=
            ENNReal.tsum_le_tsum hFbound
        _ = (∑' n, eps0 σ lam s K ^ n) * eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 μ :=
            ENNReal.tsum_mul_right
        _ = (1 - eps0 σ lam s K)⁻¹ * eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 μ := by
            rw [tsum_eps0_pow]
    refine lt_of_le_of_lt hb ?_
    have h1 : eps0 σ lam s K < 1 := eps0_lt_one hσ hβ hlam hs0 hs1 hKb hKmeas hCpos hδ
    have hinv : (1 - eps0 σ lam s K)⁻¹ ≠ ∞ := by
      rw [ne_eq, ENNReal.inv_eq_top, tsub_eq_zero_iff_le, not_le]; exact h1
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hinv) hH.2
  have hg_meas : AEMeasurable (fun t => ∑' n, ‖F n t‖ₑ) μ :=
    AEMeasurable.ennreal_tsum (fun n => (hFmeas n).enorm)
  have hsqfin : ∫⁻ t, (∑' n, ‖F n t‖ₑ) ^ 2 ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.pow_lt_top hTfin).ne (lintegral_sq_tsum_enorm_le hFmeas)
  have hg2 : ∀ᵐ t ∂μ, (∑' n, ‖F n t‖ₑ) ^ 2 < ∞ :=
    ae_lt_top' (hg_meas.pow_const 2) hsqfin
  refine hg2.mono (fun t ht => ?_)
  have hAne : A σ lam s k t ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_A hσ hlam k t))
  have hgt : (∑' n, ‖F n t‖ₑ) < ∞ := by
    rcases eq_or_ne (∑' n, ‖F n t‖ₑ) ∞ with he | hne
    · rw [he] at ht; simp at ht
    · exact lt_top_iff_ne_top.mpr hne
  have hsummable_nn : Summable (fun n => ‖F n t‖₊) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    simp_rw [← enorm_eq_nnnorm]
    exact (lt_top_iff_ne_top.mp hgt)
  have hsummable_norm : Summable (fun n => ‖F n t‖) := by
    simpa using (NNReal.summable_coe.mpr hsummable_nn)
  have hsummable_F : Summable (fun n => F n t) := hsummable_norm.of_norm
  have hAne' : (A σ lam s k t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAne
  have hsummable_smul : Summable (fun n => (A σ lam s k t : ℂ)⁻¹ * F n t) :=
    hsummable_F.mul_left (A σ lam s k t : ℂ)⁻¹
  have heq : (fun n => (A σ lam s k t : ℂ)⁻¹ * F n t) = (fun n => (volterraOp K k)^[n] H t) := by
    funext n
    simp only [hF]
    rw [← mul_assoc, inv_mul_cancel₀ hAne', one_mul]
  rwa [heq] at hsummable_smul

set_option maxHeartbeats 1000000 in
-- `aestronglyMeasurable_of_tendsto_ae` is applied to a `Finset.range` partial-sum family
-- whose measurability is itself assembled by `Finset.aestronglyMeasurable_sum`, and the
-- second component re-derives the geometric bound; the default budget is not enough.
/-- **MemLp of the weighted Neumann profile**: `A·‖ρ_N‖ ∈ L²(0,∞)`. Strong measurability of
`ρ_N` from a.e. convergence of partial sums (`ae_summable_iterate`) +
`aestronglyMeasurable_of_tendsto_ae`; finiteness from `eLpNorm_A_rhoNeumann_le` together with
`(1−ε₀)⁻¹ < ∞` (smallness) and `hH`.

Regime: the half-line `(0, ∞)` at exponent `2`, a fixed mode `k ≠ 0`, inside the smallness
window `δ ≤ δ_β` with `0 < CintBeta`; parameters `0 ≤ σ`, `0 ≤ β`, `0 ≤ λ`, `0 ≤ s < 1`. -/
theorem memLp_A_rhoNeumann {σ lam s β : ℝ}
    (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    (hKmeas : ∀ k : LatticeVec d, Measurable fun r => K r k)
    (hCpos : 0 < CintBeta σ lam s β Cstar astar)
    (hδ : δ ≤ deltaBeta σ lam s β Cstar astar)
    {k : LatticeVec d} (hk : k ≠ 0)
    {H : ℝ → ℂ} (hHmeas : Measurable H)
    (hH : MemLp (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0))) :
    MemLp (fun t => A σ lam s k t * ‖rhoNeumann K k H t‖) 2 (volume.restrict (Set.Ioi 0)) := by
  set μ := volume.restrict (Set.Ioi (0:ℝ)) with hμ
  refine ⟨?_, ?_⟩
  · have hpartial : ∀ N, AEStronglyMeasurable
        (fun t => ∑ n ∈ Finset.range N, (volterraOp K k)^[n] H t) μ := by
      intro N
      have h := Finset.aestronglyMeasurable_sum (Finset.range N)
        (fun n (_ : n ∈ Finset.range N) =>
          (measurable_volterraOp_iterate (hKmeas k) hHmeas n).aestronglyMeasurable (μ := μ))
      refine h.congr (ae_of_all _ (fun t => ?_))
      simp [Finset.sum_apply]
    have htend : ∀ᵐ t ∂μ, Filter.Tendsto
        (fun N => ∑ n ∈ Finset.range N, (volterraOp K k)^[n] H t) Filter.atTop
        (nhds (rhoNeumann K k H t)) := by
      filter_upwards [ae_summable_iterate hσ hβ hlam hs0 hs1 hKb hKmeas hCpos hδ hk hHmeas hH]
        with t ht
      rw [rhoNeumann_def]
      exact ht.hasSum.tendsto_sum_nat
    have hAESMrho : AEStronglyMeasurable (rhoNeumann K k H) μ :=
      aestronglyMeasurable_of_tendsto_ae Filter.atTop hpartial htend
    exact (continuous_A hσ hs0 k).aestronglyMeasurable.mul hAESMrho.norm
  · refine lt_of_le_of_lt
      (eLpNorm_A_rhoNeumann_le hσ hlam hs0 hs1 hKb hKmeas hk hHmeas hH) ?_
    have h1 : eps0 σ lam s K < 1 := eps0_lt_one hσ hβ hlam hs0 hs1 hKb hKmeas hCpos hδ
    have hinv : (1 - eps0 σ lam s K)⁻¹ ≠ ∞ := by
      rw [ne_eq, ENNReal.inv_eq_top, tsub_eq_zero_iff_le, not_le]; exact h1
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hinv) hH.2

set_option maxHeartbeats 1000000 in
-- The longest proof in the file: five `set`-bound abbreviations feed an eight-step
-- `ℝ≥0∞` `calc` with `gcongr` side goals under `lintegral`, plus the Cauchy-Schwarz
-- exponent step; the default budget is not enough.
/-- **Per-slice summability gate** for the `integral_tsum` interchange: the `tsum` over `n` of
the `L¹(0,t]` masses of `τ ↦ K(t−τ,k)·(T_K)^[n] H τ` is finite. The kernel is bounded by
`C*·δ·t` on `(0,t]`; the iterate `L¹` mass is controlled via Cauchy--Schwarz (exponent
monotonicity on the finite interval) by `ε₀ⁿ·‖A·‖H‖‖₂·|(0,t]|^{1/2}`, and
`∑ ε₀ⁿ = (1−ε₀)⁻¹ < ∞` under smallness.

Regime: one **bounded** time slice `(0,t]` at a time -- the `|(0,t]|^{1/2}` factor from
Cauchy--Schwarz is finite only because the interval is bounded, so this does not extend to
`(0, ∞)`; a fixed mode `k ≠ 0` inside the smallness window `δ ≤ δ_β` with `0 < CintBeta`.
Parameters `0 ≤ σ`, `0 ≤ β`, `0 ≤ λ`, `0 ≤ s < 1`. -/
theorem volterra_slice_gate {σ lam s β : ℝ}
    (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    (hKmeas : ∀ k : LatticeVec d, Measurable fun r => K r k)
    (hCpos : 0 < CintBeta σ lam s β Cstar astar)
    (hδ : δ ≤ deltaBeta σ lam s β Cstar astar)
    {k : LatticeVec d} (hk : k ≠ 0)
    {H : ℝ → ℂ} (hHmeas : Measurable H)
    (hH : MemLp (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0)))
    {t : ℝ} (_ht : 0 ≤ t) :
    ∑' n, ∫⁻ τ, ‖K (t - τ) k * (volterraOp K k)^[n] H τ‖ₑ ∂(volume.restrict (Set.Ioc 0 t))
      ≠ ∞ := by
  set ν := volume.restrict (Set.Ioc (0:ℝ) t) with hν
  set μ := volume.restrict (Set.Ioi (0:ℝ)) with hμ
  set D := eLpNorm (fun τ => A σ lam s k τ * ‖H τ‖) 2 μ with hD
  set e : ℝ := 1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal with he
  have he_nonneg : 0 ≤ e := by rw [he, ENNReal.toReal_one, ENNReal.toReal_ofNat]; norm_num
  set B : ℝ≥0∞ := ENNReal.ofReal (Cstar * δ * t) * (D * ν Set.univ ^ e) with hB
  -- kernel enorm bound on (0,t]
  have hKbd : ∀ τ ∈ Set.Ioc (0:ℝ) t,
      ‖K (t - τ) k‖ₑ ≤ ENNReal.ofReal (Cstar * δ * t) := by
    intro τ hτ
    have hτ0 : 0 ≤ t - τ := by have := hτ.2; linarith
    have hker := hKb.2.2.2 (t - τ) hτ0 k hk
    have hCδ : 0 ≤ Cstar * δ := mul_nonneg hKb.1 hKb.2.2.1
    have hexp : Real.exp (-(astar * latticeNorm k ^ 2 * (t - τ) ^ 2)) ≤ 1 := by
      rw [← Real.exp_zero]
      refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ astar * latticeNorm k ^ 2 * (t - τ) ^ 2 :=
        mul_nonneg (mul_nonneg hKb.2.1.le (sq_nonneg _)) (sq_nonneg _)
      linarith
    have hnorm : ‖K (t - τ) k‖ ≤ Cstar * δ * t := by
      calc ‖K (t - τ) k‖
          ≤ Cstar * δ * (t - τ) * Real.exp (-(astar * latticeNorm k ^ 2 * (t - τ) ^ 2)) := hker
        _ ≤ Cstar * δ * (t - τ) * 1 := mul_le_mul_of_nonneg_left hexp (mul_nonneg hCδ hτ0)
        _ = Cstar * δ * (t - τ) := mul_one _
        _ ≤ Cstar * δ * t := by
            apply mul_le_mul_of_nonneg_left _ hCδ; have := hτ.1; linarith
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal hnorm
  -- per-iterate 2-norm bound on the finite interval
  have hit2 : ∀ n, eLpNorm ((volterraOp K k)^[n] H) 2 ν ≤ eps0 σ lam s K ^ n * D := by
    intro n
    calc eLpNorm ((volterraOp K k)^[n] H) 2 ν
        ≤ eLpNorm (fun τ => A σ lam s k τ * ‖(volterraOp K k)^[n] H τ‖) 2 ν :=
          eLpNorm_mono_real (fun τ => le_mul_of_one_le_left (norm_nonneg _) (one_le_A hσ hlam k τ))
      _ ≤ eLpNorm (fun τ => A σ lam s k τ * ‖(volterraOp K k)^[n] H τ‖) 2 μ :=
          eLpNorm_mono_measure _ (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)
      _ ≤ eps0 σ lam s K ^ n * D :=
          eLpNorm_A_volterraOp_iterate_le hσ hlam hs0 hs1 hKb hk (hKmeas k) hHmeas hH n
  -- per-slice bound
  have hslice : ∀ n, ∫⁻ τ, ‖K (t - τ) k * (volterraOp K k)^[n] H τ‖ₑ ∂ν
      ≤ B * eps0 σ lam s K ^ n := by
    intro n
    have hmeas_it : Measurable (fun τ => ‖(volterraOp K k)^[n] H τ‖ₑ) :=
      (measurable_volterraOp_iterate (hKmeas k) hHmeas n).enorm
    calc ∫⁻ τ, ‖K (t - τ) k * (volterraOp K k)^[n] H τ‖ₑ ∂ν
        = ∫⁻ τ, ‖K (t - τ) k‖ₑ * ‖(volterraOp K k)^[n] H τ‖ₑ ∂ν := by simp_rw [enorm_mul]
      _ ≤ ∫⁻ τ, ENNReal.ofReal (Cstar * δ * t) * ‖(volterraOp K k)^[n] H τ‖ₑ ∂ν := by
          refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
            (ae_of_all _ (fun τ hτ => ?_)))
          gcongr
          exact hKbd τ hτ
      _ = ENNReal.ofReal (Cstar * δ * t) * ∫⁻ τ, ‖(volterraOp K k)^[n] H τ‖ₑ ∂ν :=
          lintegral_const_mul _ hmeas_it
      _ = ENNReal.ofReal (Cstar * δ * t) * eLpNorm ((volterraOp K k)^[n] H) 1 ν := by
          rw [eLpNorm_one_eq_lintegral_enorm]
      _ ≤ ENNReal.ofReal (Cstar * δ * t)
            * (eLpNorm ((volterraOp K k)^[n] H) 2 ν * ν Set.univ ^ e) := by
          gcongr
          exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
            (measurable_volterraOp_iterate (hKmeas k) hHmeas n).aestronglyMeasurable
      _ ≤ ENNReal.ofReal (Cstar * δ * t) * ((eps0 σ lam s K ^ n * D) * ν Set.univ ^ e) := by
          gcongr
          exact hit2 n
      _ = B * eps0 σ lam s K ^ n := by rw [hB]; ring
  -- sum the per-slice bounds and conclude finiteness
  have hsum_le : ∑' n, ∫⁻ τ, ‖K (t - τ) k * (volterraOp K k)^[n] H τ‖ₑ ∂ν
      ≤ B * (1 - eps0 σ lam s K)⁻¹ := by
    calc ∑' n, ∫⁻ τ, ‖K (t - τ) k * (volterraOp K k)^[n] H τ‖ₑ ∂ν
        ≤ ∑' n, B * eps0 σ lam s K ^ n := ENNReal.tsum_le_tsum hslice
      _ = B * ∑' n, eps0 σ lam s K ^ n := ENNReal.tsum_mul_left
      _ = B * (1 - eps0 σ lam s K)⁻¹ := by rw [tsum_eps0_pow]
  refine ne_top_of_le_ne_top ?_ hsum_le
  have hνuniv_ne : ν Set.univ ≠ ∞ := by
    rw [hν, Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hBfin : B ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hH.2.ne (ENNReal.rpow_lt_top_of_nonneg he_nonneg hνuniv_ne).ne)
  have h1 : eps0 σ lam s K < 1 := eps0_lt_one hσ hβ hlam hs0 hs1 hKb hKmeas hCpos hδ
  have hinv : (1 - eps0 σ lam s K)⁻¹ ≠ ∞ := by
    rw [ne_eq, ENNReal.inv_eq_top, tsub_eq_zero_iff_le, not_le]; exact h1
  exact ENNReal.mul_ne_top hBfin hinv

set_option maxHeartbeats 1000000 in
-- `integral_tsum` is instantiated with the full twelve-hypothesis `volterra_slice_gate`
-- term and an `AEStronglyMeasurable` family built by composition; elaborating that
-- application exceeds the default budget.
/-- **Volterra integral--`tsum` interchange**: `T_K ρ_N = ∑' n, (T_K)^[n+1] H` (pointwise, at
each `t ≥ 0`). `integral_tsum` justified by the per-slice gate `volterra_slice_gate`.

Regime: one forward time `t ≥ 0` at a time; fixed mode `k ≠ 0` inside the smallness window
`δ ≤ δ_β` with `0 < CintBeta`. Parameters `0 ≤ σ`, `0 ≤ β`, `0 ≤ λ`, `0 ≤ s < 1`. -/
theorem volterraOp_rhoNeumann_eq {σ lam s β : ℝ}
    (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    (hKmeas : ∀ k : LatticeVec d, Measurable fun r => K r k)
    (hCpos : 0 < CintBeta σ lam s β Cstar astar)
    (hδ : δ ≤ deltaBeta σ lam s β Cstar astar)
    {k : LatticeVec d} (hk : k ≠ 0)
    {H : ℝ → ℂ} (hHmeas : Measurable H)
    (hH : MemLp (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0)))
    {t : ℝ} (ht : 0 ≤ t) :
    volterraOp K k (rhoNeumann K k H) t = ∑' n, (volterraOp K k)^[n + 1] H t := by
  rw [volterraOp_def]
  have hAESM : ∀ n, AEStronglyMeasurable
      (fun τ => K (t - τ) k * (volterraOp K k)^[n] H τ) (volume.restrict (Set.Ioc 0 t)) := fun n =>
    (((hKmeas k).comp (measurable_const.sub measurable_id)).mul
      (measurable_volterraOp_iterate (hKmeas k) hHmeas n)).aestronglyMeasurable
  have hint1 : ∫ τ in Set.Ioc 0 t, K (t - τ) k * rhoNeumann K k H τ
      = ∫ τ in Set.Ioc 0 t, ∑' n, K (t - τ) k * (volterraOp K k)^[n] H τ := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun τ _ => ?_)
    rw [rhoNeumann_def, ← tsum_mul_left]
  rw [hint1, integral_tsum hAESM
    (volterra_slice_gate hσ hβ hlam hs0 hs1 hKb hKmeas hCpos hδ hk hHmeas hH ht)]
  refine tsum_congr (fun n => ?_)
  rw [Function.iterate_succ_apply', volterraOp_def]

set_option maxHeartbeats 1000000 in
-- The closing `rw` chains `Summable.tsum_eq_zero_add` with the full twelve-hypothesis
-- `volterraOp_rhoNeumann_eq` application inside a `filter_upwards` goal; elaborating it
-- exceeds the default budget.
/-- **The Neumann sum solves `eq:volterra` a.e.**: for a.e. `t > 0`,
`ρ_N(t) = H(t) + (T_K ρ_N)(t)`. Combine the integral--`tsum` interchange with the reindex
`∑' a (n+1) = (∑' a n) − a 0` (`Summable.tsum_eq_zero_add`, valid for a.e. `t` by
`ae_summable_iterate`) and `a 0 = H` (`Function.iterate_zero`).

Regime: a.e. `t` on the half-line `(0, ∞)` -- **not** every `t`, since the summability that
lets the series be reindexed is only available a.e.; a fixed mode `k ≠ 0` inside the smallness
window `δ ≤ δ_β` with `0 < CintBeta`. Parameters `0 ≤ σ`, `0 ≤ β`, `0 ≤ λ`, `0 ≤ s < 1`. -/
theorem rhoNeumann_solves_volterra {σ lam s β : ℝ}
    (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    (hKmeas : ∀ k : LatticeVec d, Measurable fun r => K r k)
    (hCpos : 0 < CintBeta σ lam s β Cstar astar)
    (hδ : δ ≤ deltaBeta σ lam s β Cstar astar)
    {k : LatticeVec d} (hk : k ≠ 0)
    {H : ℝ → ℂ} (hHmeas : Measurable H)
    (hH : MemLp (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0))) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0:ℝ))),
      rhoNeumann K k H t = H t + volterraOp K k (rhoNeumann K k H) t := by
  filter_upwards [ae_summable_iterate hσ hβ hlam hs0 hs1 hKb hKmeas hCpos hδ hk hHmeas hH,
    ae_restrict_mem measurableSet_Ioi] with t ht htmem
  have htle : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp htmem)
  rw [rhoNeumann_def, ht.tsum_eq_zero_add, Function.iterate_zero_apply,
    volterraOp_rhoNeumann_eq hσ hβ hlam hs0 hs1 hKb hKmeas hCpos hδ hk hHmeas hH htle]

end Volterra
