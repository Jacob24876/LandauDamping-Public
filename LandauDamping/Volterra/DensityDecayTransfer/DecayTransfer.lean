import LandauDamping.Volterra.DensityDecayTransfer.NeumannSeries

/-!
# Density-decay transfer -- DecayTransfer

The three transfer estimates for an arbitrary solution of the per-mode Volterra equation:

* the **weighted `L²` absorbed transfer** `‖A·‖ρ‖‖₂ ≤ (1−ε₀)⁻¹·‖A·‖H‖‖₂` (`lem:general-transfer`
  at `p = 2`, `eq:Lp-transfer`);
* the **pointwise (weighted `L∞`) decay transfer** `⟨kt⟩^β·A·‖ρ‖ ≤ B_k/(1 − CpBeta·ε_β)`
  (`eq:rho-pointwise`) and its divided form `A·‖ρ‖ ≤ D_k·⟨kt⟩^{-β}` (`eq:rho-decay-final`),
  via a one-step contraction plus an iterate/limit argument;
* the **`L¹`-in-time bound** obtained by integrating that decay against the mode-free constant
  `c_β` (`eq:summary-L1-pointwise`).

The `L²` and the `L∞` routes are genuinely different absorptions: the first absorbs inside
`ℝ≥0∞` against the a-priori finiteness of `‖A·‖ρ‖‖₂`, the second absorbs a geometric sequence
of *sup* bounds. Both are kept at `p = 2` / `p = ∞` per mode; the paper's mixed-norm
`L^p_t ℓ^q_k(w)` generality is deferred (see the module page's `divergence:` rows).

## Migration notes -- the velocity-frequency type

As in `Basic.lean`, `KernelNorms.lean`, `VolterraOperator.lean` and `NeumannSeries.lean`, every
bracket carries its velocity-frequency slot in `EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)`
rather than the source's sup-normed `PDEGeometry.X d = Fin d → ℝ`: the source's
`latticeVecToX k` is `CylinderFourier.latticeToEuclidean k`, its `sgWeight_def` is
`sobolevGevreyWeight_apply`, and its `latticeFreqSq k` is `CylinderFourier.latticeNorm k ^ 2`
(`latticeNorm_sq`) -- so the source's `Real.sqrt (latticeFreqSq k)`, the separation magnitude
`|k|` carrying the `L¹`-in-time Jacobian, is spelled `latticeNorm k`. Statements are verbatim
modulo that re-typing, which changes no real number.

One proof-body consequence, not touching a statement: in
`A_mul_volterraSolution_setIntegral_le` the source's `one_le_sqrt_latticeFreqSq hk` (giving
`1 ≤ √(latticeFreqSq k)`) becomes `CylinderFourier.one_le_latticeNorm hk`, with no
`Real.sqrt`-squaring step to undo.

## Provenance

Migrated from `PDE/HarmonicAnalysis/Volterra/DensityDecayTransfer/DecayTransfer.lean` at
TestProject tag `phase4-volterra-split` (`adf5841`), itself the byte-exact fifth slice of the
2,269-line `DensityDecayTransfer.lean`. All 10 declarations carried over under their own names;
nothing restated, reordered or reproved.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped ENNReal BigOperators

namespace Volterra

variable {d : Nat}

/-! ## Weighted `L²` absorbed transfer (`lem:general-transfer` at `p = 2`, `eq:Lp-transfer`)

The per-mode transfer bound for **any** profile-finite `ρ` solving `eq:volterra` (not only the
Neumann series of `NeumannSeries`). Argument exactly as in `lem:general-transfer` specialized to
`p = 2`: from the a.e. Volterra equation `ρ = H + T_K ρ` and `A ≥ 0`,
`A·‖ρ‖ ≤ A·‖H‖ + A·‖T_K ρ‖` pointwise a.e.; `eLpNorm` monotonicity + the triangle inequality
`eLpNorm_add_le` give `‖A·‖ρ‖‖₂ ≤ ‖A·‖H‖‖₂ + ‖A·‖T_K ρ‖‖₂`; the non-absorbing per-step bound
`eLpNorm_A_volterraOp_le` bounds the last term by `ε₀·‖A·‖ρ‖‖₂`; and the a-priori finiteness of
`‖A·‖ρ‖‖₂` together with `ε₀ < 1` absorbs the right-hand contraction term. Kept at `p = 2`; the
mixed-norm/general-`p` generality is deferred. -/

/-- **`ℝ≥0∞` absorption algebra**: if `X ≠ ∞`, `ε < 1`, and `X ≤ Y + ε·X`, then
`X ≤ (1−ε)⁻¹·Y`. The arithmetic heart of the absorbed transfer: rearrange `X ≤ Y + ε·X` to
`(1−ε)·X = X − ε·X ≤ Y` (`tsub_le_iff_right`; truncated subtraction is exact here because
`ε·X ≤ X`), then divide by the nonzero finite `(1−ε)` (`ENNReal.mul_le_iff_le_inv`).

Regime: arbitrary `X, Y, ε : ℝ≥0∞` with `X ≠ ∞` and `ε < 1` -- both hypotheses are essential
(`X = ∞` makes the truncated subtraction lossy, `ε ≥ 1` makes `(1−ε)⁻¹ = ∞` and the
rearrangement vacuous). No measure theory and nothing Landau-damping-specific enters: this is
pure `ℝ≥0∞` order arithmetic. -/
theorem ennreal_absorb_le {X Y ε : ℝ≥0∞} (hXfin : X ≠ ∞) (hε : ε < 1) (hXle : X ≤ Y + ε * X) :
    X ≤ (1 - ε)⁻¹ * Y := by
  have hεne : (1 - ε) ≠ 0 := by rw [ne_eq, tsub_eq_zero_iff_le, not_le]; exact hε
  have hεtop : (1 - ε) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hmul : (1 - ε) * X = X - ε * X := by rw [ENNReal.sub_mul (fun _ _ => hXfin), one_mul]
  have hkey : (1 - ε) * X ≤ Y := by rw [hmul]; exact tsub_le_iff_right.mpr hXle
  exact (ENNReal.mul_le_iff_le_inv hεne hεtop).mp hkey

/-- **Weighted `L²` absorbed transfer** (`lem:general-transfer` at `p = 2`, per mode): for
`k ≠ 0`, `ε₀ < 1`, a profile-finite `ρ` (`A·‖ρ‖ ∈ L²`) and a profile-finite source `H`, if `ρ`
solves `eq:volterra` a.e. on `(0,∞)` then
`‖A·‖ρ‖‖_{L²(0,∞)} ≤ (1−ε₀)⁻¹·‖A·‖H‖‖_{L²(0,∞)}`.

Regime: the half-line `(0, ∞)` at the **fixed** exponent `p = 2` and a **fixed** mode `k ≠ 0`;
parameters `0 ≤ σ`, `0 ≤ λ`, `0 ≤ s < 1`. The Volterra identity is needed only a.e. The
profile finiteness `hρ` is what the absorption consumes and is an *added* hypothesis relative to
the paper, which instead derives it from the Neumann representation of `cor:picard`. -/
theorem eLpNorm_A_volterraSolution_le {σ lam s : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k)
    (heps : eps0 σ lam s K < 1)
    {ρ H : ℝ → ℂ} (hρmeas : Measurable ρ)
    (hρ : MemLp (fun t => A σ lam s k t * ‖ρ t‖) 2 (volume.restrict (Set.Ioi 0)))
    (hH : MemLp (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0)))
    (hvolt : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0:ℝ))), ρ t = H t + volterraOp K k ρ t) :
    eLpNorm (fun t => A σ lam s k t * ‖ρ t‖) 2 (volume.restrict (Set.Ioi 0))
      ≤ (1 - eps0 σ lam s K)⁻¹
        * eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0)) := by
  set μ := volume.restrict (Set.Ioi (0:ℝ)) with hμ
  -- strong measurability of the `T_K ρ` weighted profile (needed for the triangle inequality)
  have hg_aesm : AEStronglyMeasurable (fun t => A σ lam s k t * ‖volterraOp K k ρ t‖) μ :=
    (continuous_A hσ hs0 k).aestronglyMeasurable.mul
      (aestronglyMeasurable_volterraOp hKmeas hρmeas).norm
  -- the non-absorbing per-step bound applied to `F := ρ`
  have hstep : eLpNorm (fun t => A σ lam s k t * ‖volterraOp K k ρ t‖) 2 μ
      ≤ eps0 σ lam s K * eLpNorm (fun t => A σ lam s k t * ‖ρ t‖) 2 μ :=
    eLpNorm_A_volterraOp_le hσ hlam hs0 hs1 hKb hk hKmeas hρ
  -- pointwise a.e. domination from `eq:volterra` and `A ≥ 0`
  have hpt : ∀ᵐ t ∂μ, ‖A σ lam s k t * ‖ρ t‖‖
      ≤ A σ lam s k t * ‖H t‖ + A σ lam s k t * ‖volterraOp K k ρ t‖ := by
    filter_upwards [hvolt] with t ht
    have hAt : 0 ≤ A σ lam s k t := A_nonneg σ lam s k t
    rw [Real.norm_of_nonneg (mul_nonneg hAt (norm_nonneg _))]
    have hnrm : ‖ρ t‖ ≤ ‖H t‖ + ‖volterraOp K k ρ t‖ := by rw [ht]; exact norm_add_le _ _
    calc A σ lam s k t * ‖ρ t‖
        ≤ A σ lam s k t * (‖H t‖ + ‖volterraOp K k ρ t‖) :=
          mul_le_mul_of_nonneg_left hnrm hAt
      _ = A σ lam s k t * ‖H t‖ + A σ lam s k t * ‖volterraOp K k ρ t‖ := by ring
  -- triangle + monotonicity: `X ≤ Y + ε₀·X`
  have hXle : eLpNorm (fun t => A σ lam s k t * ‖ρ t‖) 2 μ
      ≤ eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 μ
        + eps0 σ lam s K * eLpNorm (fun t => A σ lam s k t * ‖ρ t‖) 2 μ := by
    calc eLpNorm (fun t => A σ lam s k t * ‖ρ t‖) 2 μ
        ≤ eLpNorm ((fun t => A σ lam s k t * ‖H t‖)
            + (fun t => A σ lam s k t * ‖volterraOp K k ρ t‖)) 2 μ :=
          eLpNorm_mono_ae_real hpt
      _ ≤ eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 μ
            + eLpNorm (fun t => A σ lam s k t * ‖volterraOp K k ρ t‖) 2 μ :=
          eLpNorm_add_le hH.1 hg_aesm one_le_two
      _ ≤ eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 μ
            + eps0 σ lam s K * eLpNorm (fun t => A σ lam s k t * ‖ρ t‖) 2 μ :=
          add_le_add le_rfl hstep
  -- absorb the contraction term
  exact ennreal_absorb_le hρ.2.ne heps hXle

/-- **Complex-form weighted `L²` absorbed transfer** (`eq:Lp-transfer` at `p = 2`, the paper's
literal `A·ρ̂` display): `‖(↑A)·ρ‖_{L²(0,∞)} ≤ (1−ε₀)⁻¹·‖(↑A)·H‖_{L²(0,∞)}`. Identical to
`eLpNorm_A_volterraSolution_le` after `eLpNorm_A_mul_eq` identifies the `ℂ`-multiplied weight
with the real `A·‖·‖` profile on both sides.

Regime: identical to `eLpNorm_A_volterraSolution_le` -- half-line `(0, ∞)`, fixed `p = 2`,
fixed mode `k ≠ 0`, `0 ≤ σ`, `0 ≤ λ`, `0 ≤ s < 1`. -/
theorem eLpNorm_A_mul_volterraSolution_le {σ lam s : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k)
    (heps : eps0 σ lam s K < 1)
    {ρ H : ℝ → ℂ} (hρmeas : Measurable ρ)
    (hρ : MemLp (fun t => A σ lam s k t * ‖ρ t‖) 2 (volume.restrict (Set.Ioi 0)))
    (hH : MemLp (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0)))
    (hvolt : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0:ℝ))), ρ t = H t + volterraOp K k ρ t) :
    eLpNorm (fun t => (A σ lam s k t : ℂ) * ρ t) 2 (volume.restrict (Set.Ioi 0))
      ≤ (1 - eps0 σ lam s K)⁻¹
        * eLpNorm (fun t => (A σ lam s k t : ℂ) * H t) 2 (volume.restrict (Set.Ioi 0)) := by
  rw [eLpNorm_A_mul_eq σ lam s k ρ (volume.restrict (Set.Ioi 0)),
    eLpNorm_A_mul_eq σ lam s k H (volume.restrict (Set.Ioi 0))]
  exact eLpNorm_A_volterraSolution_le hσ hlam hs0 hs1 hKb hk hKmeas heps hρmeas hρ hH hvolt

/-! ## Pointwise (weighted `L∞`) decay transfer (`eq:rho-pointwise`, `eq:rho-decay-final`)

A `sup`/weighted-`L∞` absorption rather than the `L²` absorption above. For `k ≠ 0`, with the
per-mode smallness `CpBeta·ε_β < 1` and a source obeying the pointwise-in-time bound
`⟨kt⟩^β·A·|H| ≤ B_k` (`eq:H-pointwise-assumption`), the solution `ρ` of `eq:volterra` inherits
the **same** weighted bound with the absorbed constant `(1 − CpBeta·ε_β)⁻¹`:

  `⟨kt⟩^β·A(t,k)·|ρ̂(t,k)| ≤ B_k/(1 − CpBeta·ε_β)`  (`eq:rho-pointwise`),  equivalently
  `A(t,k)·|ρ̂(t,k)| ≤ (B_k/(1 − CpBeta·ε_β))·⟨kt⟩^{-β}`  (`eq:rho-decay-final`).

Per `rmk:numerator` the numerator stays `B_k` (no extra `CpBeta`); `CpBeta` enters only the
denominator product `CpBeta·ε_β`.

The genuine analytic content is the **one-step** bound `A_mul_volterra_pointwise_step`:
multiplying `eq:volterra` by `⟨kt⟩^β·A`, the pointwise control `eq:K0-control` (`K0maj_control`)
and the Peetre / time-weight split (`velocityBracket_time_weight_split`) collapse the
convolution integrand into `CpBeta·K_β(t−τ)·(⟨kτ⟩^β·A(τ)·|ρ̂(τ)|)`, and a uniform sup bound `M`
on the weighted profile plus `∫₀^∞ K_β ≤ ε_β` give `⟨kt⟩^β·A·|ρ̂| ≤ B_k + CpBeta·ε_β·M`.
Iterating this contraction from an a-priori bound `R_k` (`hR`) and passing to the limit of the
geometric sequence `L + (CpBeta·ε_β)ⁿ·(R_k − L)` (with `L = B_k/(1 − CpBeta·ε_β)`) absorbs the
right-hand term -- the sup-norm analogue of the geometric finiteness of `NeumannSeries`.

The per-mode `L¹` mass `∫₀^∞ K_β(·,k)` is reflected onto `(0,t]` via
`intervalIntegral.integral_comp_sub_left`; the constant `ε_β` is taken as a real hypothesis
`∫₀^∞ K_β(·,k) ≤ ε_β` with `CpBeta·ε_β < 1` (`KernelNorms`' `Kβmaj_setIntegral_le` /
`CpBeta_mul_epsBeta_lt_one` supply it). -/

/-- **One-step weighted-`L∞` contraction** (the analytic heart of the pointwise transfer): for
`k ≠ 0`, a profile sup bound `M` on `⟨kτ⟩^β·A(τ)·|ρ̂(τ)|`, a source sup bound `B_k`, and the
per-mode kernel mass `∫₀^∞ K_β(·,k) ≤ ε_β`, the Volterra equation gives, for every `t ≥ 0`,
`⟨kt⟩^β·A(t)·|ρ̂(t)| ≤ B_k + CpBeta·ε_β·M`. Combines `eq:K0-control` (`K0maj_control`) with the
Peetre time-weight split (`velocityBracket_time_weight_split`) on the convolution integrand, the
reflection `∫_{(0,t]} K_β(t−·) = ∫_{(0,t]} K_β ≤ ε_β`, and `‖∫‖ ≤ ∫‖·‖`.

Regime: one forward time `t ≥ 0` at a time, a **fixed** mode `k ≠ 0`; parameters `0 ≤ σ`,
`0 ≤ λ`, `0 ≤ s < 1`, `0 ≤ β`. Both sup hypotheses `hB`/`hMbd` are needed only on `[0, ∞)`,
and the Volterra identity is needed pointwise there (not merely a.e.) because the conclusion is
pointwise. -/
theorem A_mul_volterra_pointwise_step {σ lam s β : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1) (hβ : 0 ≤ β)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k)
    {εβ : ℝ} (hεβ : ∫ τ in Set.Ioi 0, Kβmaj σ lam s β K τ k ≤ εβ)
    {ρ H : ℝ → ℂ} {Bk M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ t, 0 ≤ t →
      velocityBracket (t • latticeToEuclidean k) ^ β * (A σ lam s k t * ‖H t‖) ≤ Bk)
    (hMbd : ∀ τ, 0 ≤ τ →
      velocityBracket (τ • latticeToEuclidean k) ^ β * (A σ lam s k τ * ‖ρ τ‖) ≤ M)
    (hvolt : ∀ t, 0 ≤ t → ρ t = H t + volterraOp K k ρ t)
    {t : ℝ} (ht : 0 ≤ t) :
    velocityBracket (t • latticeToEuclidean k) ^ β * (A σ lam s k t * ‖ρ t‖)
      ≤ Bk + CpBeta β * εβ * M := by
  have hAt : 0 ≤ A σ lam s k t := A_nonneg σ lam s k t
  have hvbt : 0 ≤ velocityBracket (t • latticeToEuclidean k) ^ β :=
    Real.rpow_nonneg (velocityBracket_nonneg _) β
  have hCp : 0 ≤ CpBeta β := by rw [CpBeta_def]; positivity
  -- the weighted convolution term is bounded by `CpBeta·ε_β·M`
  have hconv : velocityBracket (t • latticeToEuclidean k) ^ β
        * (A σ lam s k t * ‖volterraOp K k ρ t‖) ≤ CpBeta β * εβ * M := by
    have hc0 : 0 ≤ velocityBracket (t • latticeToEuclidean k) ^ β * A σ lam s k t :=
      mul_nonneg hvbt hAt
    -- `‖T_K ρ (t)‖ ≤ ∫_{(0,t]} ‖K(t−τ,k)‖·‖ρ τ‖ dτ`
    have hnorm : ‖volterraOp K k ρ t‖ ≤ ∫ τ in Set.Ioc 0 t, ‖K (t - τ) k‖ * ‖ρ τ‖ := by
      rw [volterraOp_def]
      refine le_trans (norm_integral_le_integral_norm _) (le_of_eq ?_)
      refine setIntegral_congr_fun measurableSet_Ioc (fun τ _ => ?_)
      rw [norm_mul]
    -- the reflected kernel `τ ↦ K_β(t−τ,k)` is integrable on `(0,t]`
    have hKβItv : IntegrableOn (fun r => Kβmaj σ lam s β K r k) (Set.Ioc 0 t) :=
      (Kβmaj_integrableOn hσ hβ hlam hs0 hs1 hKb hk hKmeas).mono_set Set.Ioc_subset_Ioi_self
    have hreflInt : IntegrableOn (fun τ => Kβmaj σ lam s β K (t - τ) k) (Set.Ioc 0 t) := by
      have h1 : IntervalIntegrable (fun r => Kβmaj σ lam s β K r k) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hKβItv
      have h2 : IntervalIntegrable (fun x => Kβmaj σ lam s β K (t - x) k) volume (t - 0) (t - t) :=
        h1.comp_sub_left t
      rw [sub_zero, sub_self] at h2
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp h2.symm
    have hupper : IntegrableOn
        (fun τ => CpBeta β * M * Kβmaj σ lam s β K (t - τ) k) (Set.Ioc 0 t) :=
      hreflInt.const_mul _
    -- reflection of the kernel mass and the `ε_β` bound
    have hrefl : ∫ τ in Set.Ioc 0 t, Kβmaj σ lam s β K (t - τ) k
        = ∫ τ in Set.Ioc 0 t, Kβmaj σ lam s β K τ k := by
      have hcs := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
        (fun τ => Kβmaj σ lam s β K τ k) t
      simp only [sub_self, sub_zero] at hcs
      rw [← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le ht]
      exact hcs
    have hintle : ∫ τ in Set.Ioc 0 t, Kβmaj σ lam s β K (t - τ) k ≤ εβ := by
      rw [hrefl]
      exact le_trans (setIntegral_mono_set
        (Kβmaj_integrableOn hσ hβ hlam hs0 hs1 hKb hk hKmeas)
        (ae_of_all _ (fun τ => Kβmaj_nonneg σ lam s β K τ k))
        (HasSubset.Subset.eventuallyLE Set.Ioc_subset_Ioi_self)) hεβ
    calc velocityBracket (t • latticeToEuclidean k) ^ β * (A σ lam s k t * ‖volterraOp K k ρ t‖)
        = velocityBracket (t • latticeToEuclidean k) ^ β * A σ lam s k t
            * ‖volterraOp K k ρ t‖ := by ring
      _ ≤ velocityBracket (t • latticeToEuclidean k) ^ β * A σ lam s k t
            * ∫ τ in Set.Ioc 0 t, ‖K (t - τ) k‖ * ‖ρ τ‖ :=
          mul_le_mul_of_nonneg_left hnorm hc0
      _ = ∫ τ in Set.Ioc 0 t, velocityBracket (t • latticeToEuclidean k) ^ β * A σ lam s k t
            * (‖K (t - τ) k‖ * ‖ρ τ‖) := (integral_const_mul _ _).symm
      _ ≤ ∫ τ in Set.Ioc 0 t, CpBeta β * M * Kβmaj σ lam s β K (t - τ) k := by
          refine integral_mono_of_nonneg
            (ae_of_all _ (fun τ =>
              mul_nonneg hc0 (mul_nonneg (norm_nonneg _) (norm_nonneg _)))) hupper ?_
          refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun τ hτ => ?_))
          have hτ0 : (0 : ℝ) ≤ τ := le_of_lt hτ.1
          have hτt : τ ≤ t := hτ.2
          have hAτpos : 0 < A σ lam s k τ := by
            rw [A_def, sobolevGevreyWeight_apply]
            exact mul_pos (Real.rpow_pos_of_pos
              (lt_of_lt_of_le zero_lt_one (one_le_mixedBracket_onLine τ k)) σ) (Real.exp_pos _)
          have hctrl := K0maj_control hσ hlam hs0 (le_of_lt hs1) hτ0 hτt K k
          have key1 : A σ lam s k t * ‖K (t - τ) k‖
              ≤ K0maj σ lam s K (t - τ) k * A σ lam s k τ := by
            have h2 := mul_le_mul_of_nonneg_right hctrl hAτpos.le
            rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hAτpos.ne'] at h2
          have key2 := velocityBracket_time_weight_split hβ hτ0 hτt k
          have hvbd : 0 ≤ velocityBracket ((t - τ) • latticeToEuclidean k) ^ β :=
            Real.rpow_nonneg (velocityBracket_nonneg _) β
          have hK0nn : 0 ≤ K0maj σ lam s K (t - τ) k := K0maj_nonneg σ lam s K (t - τ) k
          have hAτ : 0 ≤ A σ lam s k τ := hAτpos.le
          calc velocityBracket (t • latticeToEuclidean k) ^ β * A σ lam s k t
                  * (‖K (t - τ) k‖ * ‖ρ τ‖)
              = velocityBracket (t • latticeToEuclidean k) ^ β
                  * (A σ lam s k t * ‖K (t - τ) k‖) * ‖ρ τ‖ := by ring
            _ ≤ velocityBracket (t • latticeToEuclidean k) ^ β
                  * (K0maj σ lam s K (t - τ) k * A σ lam s k τ) * ‖ρ τ‖ := by
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                exact mul_le_mul_of_nonneg_left key1 hvbt
            _ ≤ (CpBeta β * velocityBracket ((t - τ) • latticeToEuclidean k) ^ β
                    * velocityBracket (τ • latticeToEuclidean k) ^ β)
                  * (K0maj σ lam s K (t - τ) k * A σ lam s k τ) * ‖ρ τ‖ := by
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                exact mul_le_mul_of_nonneg_right key2 (mul_nonneg hK0nn hAτ)
            _ = CpBeta β
                  * (velocityBracket ((t - τ) • latticeToEuclidean k) ^ β
                      * K0maj σ lam s K (t - τ) k)
                  * (velocityBracket (τ • latticeToEuclidean k) ^ β
                      * (A σ lam s k τ * ‖ρ τ‖)) := by ring
            _ ≤ CpBeta β
                  * (velocityBracket ((t - τ) • latticeToEuclidean k) ^ β
                      * K0maj σ lam s K (t - τ) k) * M := by
                refine mul_le_mul_of_nonneg_left (hMbd τ hτ0) ?_
                exact mul_nonneg hCp (mul_nonneg hvbd hK0nn)
            _ = CpBeta β * M * Kβmaj σ lam s β K (t - τ) k := by rw [Kβmaj_def]; ring
      _ = CpBeta β * M * ∫ τ in Set.Ioc 0 t, Kβmaj σ lam s β K (t - τ) k :=
          integral_const_mul _ _
      _ ≤ CpBeta β * M * εβ := mul_le_mul_of_nonneg_left hintle (mul_nonneg hCp hM)
      _ = CpBeta β * εβ * M := by ring
  -- assemble with the source term via the triangle inequality on `eq:volterra`
  have hsplit : ‖ρ t‖ ≤ ‖H t‖ + ‖volterraOp K k ρ t‖ := by
    rw [hvolt t ht]; exact norm_add_le _ _
  have hmono : A σ lam s k t * ‖ρ t‖
      ≤ A σ lam s k t * (‖H t‖ + ‖volterraOp K k ρ t‖) := mul_le_mul_of_nonneg_left hsplit hAt
  calc velocityBracket (t • latticeToEuclidean k) ^ β * (A σ lam s k t * ‖ρ t‖)
      ≤ velocityBracket (t • latticeToEuclidean k) ^ β
          * (A σ lam s k t * (‖H t‖ + ‖volterraOp K k ρ t‖)) :=
        mul_le_mul_of_nonneg_left hmono hvbt
    _ = velocityBracket (t • latticeToEuclidean k) ^ β * (A σ lam s k t * ‖H t‖)
          + velocityBracket (t • latticeToEuclidean k) ^ β
              * (A σ lam s k t * (‖volterraOp K k ρ t‖)) := by ring
    _ ≤ Bk + CpBeta β * εβ * M := add_le_add (hB t ht) hconv

set_option maxHeartbeats 1000000 in
-- The geometric iteration instantiates the twelve-hypothesis `A_mul_volterra_pointwise_step`
-- inside an induction step and then rewrites the resulting bound through `heq`, whose `ring`
-- normalizes a degree-`n+1` polynomial in `c`; the default budget is not enough.
/-- **Pointwise weighted-`L∞` decay transfer** (`eq:rho-pointwise`): for `k ≠ 0`, the per-mode
smallness `CpBeta·ε_β < 1` (with `∫₀^∞ K_β(·,k) ≤ ε_β`), a source obeying
`⟨kt⟩^β·A·|H| ≤ B_k` and **any** solution `ρ` of `eq:volterra` obeying an a-priori weighted
bound `⟨kt⟩^β·A·|ρ̂| ≤ R_k`, one has for all `t ≥ 0`
`⟨kt⟩^β·A(t,k)·|ρ̂(t,k)| ≤ B_k/(1 − CpBeta·ε_β)`. The numerator is `B_k` (`rmk:numerator`).
Proof: iterate the one-step contraction `A_mul_volterra_pointwise_step` and pass to the limit of
the geometric sequence `L + (CpBeta·ε_β)ⁿ·(R_k − L)`, `L := B_k/(1 − CpBeta·ε_β)`.

Regime: all forward times `t ≥ 0` and a **fixed** mode `k ≠ 0`; parameters `0 ≤ σ`, `0 ≤ λ`,
`0 ≤ s < 1`, `0 ≤ β`, `0 ≤ ε_β`, and the smallness `CpBeta β · ε_β < 1` -- which is what makes
the geometric sequence converge and is *not* implied by `ε_β < 1` alone. The a-priori bound
`hR` is an **added** hypothesis: the paper derives the finiteness of `R_k` from the Neumann
representation instead of assuming it. -/
theorem A_mul_volterraSolution_pointwise_le {σ lam s β : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1) (hβ : 0 ≤ β)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k)
    {εβ : ℝ} (hεβ0 : 0 ≤ εβ)
    (hεβ : ∫ τ in Set.Ioi 0, Kβmaj σ lam s β K τ k ≤ εβ)
    (hsmall : CpBeta β * εβ < 1)
    {ρ H : ℝ → ℂ} {Bk Rk : ℝ}
    (hB : ∀ t, 0 ≤ t →
      velocityBracket (t • latticeToEuclidean k) ^ β * (A σ lam s k t * ‖H t‖) ≤ Bk)
    (hR : ∀ t, 0 ≤ t →
      velocityBracket (t • latticeToEuclidean k) ^ β * (A σ lam s k t * ‖ρ t‖) ≤ Rk)
    (hvolt : ∀ t, 0 ≤ t → ρ t = H t + volterraOp K k ρ t) :
    ∀ t, 0 ≤ t →
      velocityBracket (t • latticeToEuclidean k) ^ β * (A σ lam s k t * ‖ρ t‖)
        ≤ Bk / (1 - CpBeta β * εβ) := by
  have hCp : 0 ≤ CpBeta β := by rw [CpBeta_def]; positivity
  have hBk0 : 0 ≤ Bk :=
    le_trans (mul_nonneg (Real.rpow_nonneg (velocityBracket_nonneg _) β)
      (mul_nonneg (A_nonneg σ lam s k 0) (norm_nonneg _))) (hB 0 le_rfl)
  have hRk0 : 0 ≤ Rk :=
    le_trans (mul_nonneg (Real.rpow_nonneg (velocityBracket_nonneg _) β)
      (mul_nonneg (A_nonneg σ lam s k 0) (norm_nonneg _))) (hR 0 le_rfl)
  set c := CpBeta β * εβ with hc
  have hc0 : 0 ≤ c := by rw [hc]; exact mul_nonneg hCp hεβ0
  have hc1 : c < 1 := hsmall
  have hcne : (1 : ℝ) - c ≠ 0 := by linarith
  set L := Bk / (1 - c) with hL
  have hL0 : 0 ≤ L := by rw [hL]; exact div_nonneg hBk0 (by linarith)
  have hLfix : L * (1 - c) = Bk := by rw [hL]; exact div_mul_cancel₀ Bk hcne
  -- geometric iteration of the one-step contraction
  have hiter : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
      velocityBracket (t • latticeToEuclidean k) ^ β * (A σ lam s k t * ‖ρ t‖)
        ≤ L + c ^ n * (Rk - L) := by
    intro n
    induction n with
    | zero =>
        intro t ht
        have he : L + c ^ 0 * (Rk - L) = Rk := by rw [pow_zero]; ring
        rw [he]; exact hR t ht
    | succ n ih =>
        intro t ht
        have hMnn : 0 ≤ L + c ^ n * (Rk - L) := by
          have hcn0 : 0 ≤ c ^ n := pow_nonneg hc0 n
          have hcn1 : c ^ n ≤ 1 := pow_le_one₀ hc0 (le_of_lt hc1)
          have t1 : 0 ≤ L * (1 - c ^ n) := mul_nonneg hL0 (by linarith)
          have t2 : 0 ≤ c ^ n * Rk := mul_nonneg hcn0 hRk0
          nlinarith [t1, t2]
        have hstep := A_mul_volterra_pointwise_step hσ hlam hs0 hs1 hβ hKb hk hKmeas hεβ
          hMnn hB (fun τ hτ => ih τ hτ) hvolt ht
        rw [← hc] at hstep
        have heq : Bk + c * (L + c ^ n * (Rk - L)) = L + c ^ (n + 1) * (Rk - L) := by
          have hBkL : Bk = L * (1 - c) := hLfix.symm
          rw [hBkL]; ring
        rw [heq] at hstep
        exact hstep
  -- pass to the limit `L + (CpBeta·ε_β)ⁿ·(R_k − L) → L`
  intro t ht
  have hlim : Filter.Tendsto (fun n : ℕ => L + c ^ n * (Rk - L)) Filter.atTop (nhds L) := by
    have h0 : Filter.Tendsto (fun n : ℕ => c ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1
    have h1 := (h0.mul_const (Rk - L)).const_add L
    simpa using h1
  exact ge_of_tendsto' hlim (fun n => hiter n t ht)

/-- **`eq:rho-decay-final`**: the pointwise decay form of
`A_mul_volterraSolution_pointwise_le`. Dividing the weighted bound by `⟨kt⟩^β > 0`,
`A(t,k)·|ρ̂(t,k)| ≤ (B_k/(1 − CpBeta·ε_β))·⟨kt⟩^{-β}` for all `t ≥ 0`.

Regime: identical to `A_mul_volterraSolution_pointwise_le` -- all `t ≥ 0`, fixed mode `k ≠ 0`,
`0 ≤ σ`, `0 ≤ λ`, `0 ≤ s < 1`, `0 ≤ β`, `CpBeta β · ε_β < 1`, and the same added a-priori
hypothesis `hR`. The division is lossless because `⟨kt⟩ > 0` always. -/
theorem A_mul_volterraSolution_decay {σ lam s β : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1) (hβ : 0 ≤ β)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k)
    {εβ : ℝ} (hεβ0 : 0 ≤ εβ)
    (hεβ : ∫ τ in Set.Ioi 0, Kβmaj σ lam s β K τ k ≤ εβ)
    (hsmall : CpBeta β * εβ < 1)
    {ρ H : ℝ → ℂ} {Bk Rk : ℝ}
    (hB : ∀ t, 0 ≤ t →
      velocityBracket (t • latticeToEuclidean k) ^ β * (A σ lam s k t * ‖H t‖) ≤ Bk)
    (hR : ∀ t, 0 ≤ t →
      velocityBracket (t • latticeToEuclidean k) ^ β * (A σ lam s k t * ‖ρ t‖) ≤ Rk)
    (hvolt : ∀ t, 0 ≤ t → ρ t = H t + volterraOp K k ρ t) :
    ∀ t, 0 ≤ t →
      A σ lam s k t * ‖ρ t‖
        ≤ (Bk / (1 - CpBeta β * εβ)) * velocityBracket (t • latticeToEuclidean k) ^ (-β) := by
  intro t ht
  have hmain := A_mul_volterraSolution_pointwise_le hσ hlam hs0 hs1 hβ hKb hk hKmeas
    hεβ0 hεβ hsmall hB hR hvolt t ht
  have hvbpos : 0 < velocityBracket (t • latticeToEuclidean k) := velocityBracket_pos _
  have hvbβpos : 0 < velocityBracket (t • latticeToEuclidean k) ^ β := Real.rpow_pos_of_pos hvbpos β
  rw [Real.rpow_neg (le_of_lt hvbpos), le_mul_inv_iff₀' hvbβpos]
  exact hmain

/-! ## `L¹` in time from pointwise decay (`eq:summary-L1-pointwise`)

Integrate the pointwise decay `A·‖ρ‖ ≤ D_k·⟨kt⟩^{-β}` (with `D_k = B_k/(1 − CpBeta·ε_β)`) in
time. The change of variables `u = |k|·t` (`|k| = latticeNorm k`) turns
`⟨kt⟩^{-β} = (1+(|k|t)²)^{-β/2}` into `|k|⁻¹·(1+u²)^{-β/2}`, so the time integral gains the
explicit `|k|⁻¹` factor and the mode-free constant `c_β := ∫_{Ioi 0} (1+u²)^{-β/2} du`, finite
**iff `β > 1`** (`OneDimIntegralEstimates.integrableOn_one_add_sq_rpow` /
`zero_lt_integral_one_add_sq_rpow`). -/

/-- **Mode-free `L¹`-in-time constant** `c_β := ∫_{Ioi 0} (1+u²)^{-β/2} du`.

Regime: the definition is unconditional, but the value is finite only for `β > 1`; it is
`k`-free, so the only frequency dependence in the `L¹_t` bound is the explicit `|k|⁻¹`. -/
noncomputable def cBeta (β : ℝ) : ℝ := ∫ u in Set.Ioi (0 : ℝ), (1 + u ^ 2) ^ (-β / 2)

theorem cBeta_def (β : ℝ) : cBeta β = ∫ u in Set.Ioi (0 : ℝ), (1 + u ^ 2) ^ (-β / 2) := rfl

/-- `c_β > 0` for `β > 1`.

Regime: `1 < β` is exactly the convergence threshold of the defining integral; below it the
`Bochner` integral of a non-integrable nonnegative function is `0` and the statement is false. -/
theorem cBeta_pos {β : ℝ} (hβ : 1 < β) : 0 < cBeta β :=
  OneDimIntegralEstimates.zero_lt_integral_one_add_sq_rpow hβ

/-- **`eq:summary-L1-pointwise`**: integrating the pointwise decay
`A(t,k)·‖ρ(t,k)‖ ≤ (B_k/(1−CpBeta·ε_β))·⟨kt⟩^{-β}` in time, for `β > 1`,
`∫_{Ioi 0} A(t,k)·‖ρ(t,k)‖ dt ≤ (c_β/(1−CpBeta·ε_β))·|k|⁻¹·B_k`,
with `c_β = ∫_{Ioi 0} (1+u²)^{-β/2} du` and `|k| = latticeNorm k`. The `|k|⁻¹` gain is exactly
the Jacobian of the substitution `u = |k|·t`.

Regime: the whole half-line `(0, ∞)` and a **fixed** mode `k ≠ 0` (`k ≠ 0` is what makes
`|k| ≥ 1 > 0`, hence `|k|⁻¹` meaningful); `1 < β` is essential -- it is the convergence
threshold of `c_β`, and at `β ≤ 1` the conclusion is false. Parameters `0 ≤ σ`, `0 ≤ λ`,
`0 ≤ s < 1`, `0 ≤ ε_β`, `CpBeta β · ε_β < 1`, plus the same added a-priori hypothesis `hR` as
the pointwise transfer it integrates. -/
theorem A_mul_volterraSolution_setIntegral_le {σ lam s β : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1) (hβ1 : 1 < β)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k)
    {εβ : ℝ} (hεβ0 : 0 ≤ εβ)
    (hεβ : ∫ τ in Set.Ioi 0, Kβmaj σ lam s β K τ k ≤ εβ)
    (hsmall : CpBeta β * εβ < 1)
    {ρ H : ℝ → ℂ} {Bk Rk : ℝ}
    (hB : ∀ t, 0 ≤ t →
      velocityBracket (t • latticeToEuclidean k) ^ β * (A σ lam s k t * ‖H t‖) ≤ Bk)
    (hR : ∀ t, 0 ≤ t →
      velocityBracket (t • latticeToEuclidean k) ^ β * (A σ lam s k t * ‖ρ t‖) ≤ Rk)
    (hvolt : ∀ t, 0 ≤ t → ρ t = H t + volterraOp K k ρ t)
    (hρmeas : AEStronglyMeasurable ρ (volume.restrict (Set.Ioi (0 : ℝ)))) :
    ∫ t in Set.Ioi 0, A σ lam s k t * ‖ρ t‖
      ≤ cBeta β / (1 - CpBeta β * εβ) * (latticeNorm k)⁻¹ * Bk := by
  have hβ : (0 : ℝ) ≤ β := by linarith
  have hnkpos : 0 < latticeNorm k := lt_of_lt_of_le one_pos (one_le_latticeNorm hk)
  -- the pointwise decay, rewritten through the scaled-bracket identity `u = |k|·t`
  have hpt : ∀ t, 0 ≤ t →
      A σ lam s k t * ‖ρ t‖
        ≤ Bk / (1 - CpBeta β * εβ) * (1 + (latticeNorm k * t) ^ 2) ^ (-β / 2) := by
    intro t ht
    have hd := A_mul_volterraSolution_decay hσ hlam hs0 hs1 hβ hKb hk hKmeas
      hεβ0 hεβ hsmall hB hR hvolt t ht
    rwa [velocityBracket_onLine_rpow_half (-β) t k] at hd
  -- the dominating profile `t ↦ D·(1+(|k|t)²)^{-β/2}` is integrable on `Ioi 0`
  have hg_base : IntegrableOn
      (fun t => (1 + (latticeNorm k * t) ^ 2) ^ (-β / 2)) (Set.Ioi 0) := by
    have hiff := (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => (1 + u ^ 2) ^ (-β / 2)) 0 hnkpos).mpr
    simp only [mul_zero] at hiff
    exact hiff (OneDimIntegralEstimates.integrableOn_one_add_sq_rpow hβ1)
  have hg : IntegrableOn
      (fun t => Bk / (1 - CpBeta β * εβ)
        * (1 + (latticeNorm k * t) ^ 2) ^ (-β / 2)) (Set.Ioi 0) :=
    hg_base.const_mul _
  -- the integrand `A·‖ρ‖` is integrable (nonneg, dominated by `g`, AEStronglyMeasurable)
  have hf : IntegrableOn (fun t => A σ lam s k t * ‖ρ t‖) (Set.Ioi 0) := by
    refine Integrable.mono' hg
      ((continuous_A hσ hs0 k).aestronglyMeasurable.mul hρmeas.norm) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t ht => ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (A_nonneg σ lam s k t) (norm_nonneg _))]
    exact hpt t (le_of_lt (Set.mem_Ioi.mp ht))
  -- exact value of the dominating integral via the `u = |k|·t` substitution
  have hI : ∫ t in Set.Ioi 0, (1 + (latticeNorm k * t) ^ 2) ^ (-β / 2)
      = (latticeNorm k)⁻¹ * cBeta β := by
    have h := integral_comp_mul_left_Ioi (fun u : ℝ => (1 + u ^ 2) ^ (-β / 2)) 0 hnkpos
    simp only [mul_zero, smul_eq_mul] at h
    rw [cBeta_def]; exact h
  calc ∫ t in Set.Ioi 0, A σ lam s k t * ‖ρ t‖
      ≤ ∫ t in Set.Ioi 0, Bk / (1 - CpBeta β * εβ)
          * (1 + (latticeNorm k * t) ^ 2) ^ (-β / 2) :=
        setIntegral_mono_on hf hg measurableSet_Ioi
          (fun t ht => hpt t (le_of_lt (Set.mem_Ioi.mp ht)))
    _ = Bk / (1 - CpBeta β * εβ)
          * ∫ t in Set.Ioi 0, (1 + (latticeNorm k * t) ^ 2) ^ (-β / 2) := by
        rw [integral_const_mul]
    _ = Bk / (1 - CpBeta β * εβ) * ((latticeNorm k)⁻¹ * cBeta β) := by rw [hI]
    _ = cBeta β / (1 - CpBeta β * εβ) * (latticeNorm k)⁻¹ * Bk := by ring

end Volterra
