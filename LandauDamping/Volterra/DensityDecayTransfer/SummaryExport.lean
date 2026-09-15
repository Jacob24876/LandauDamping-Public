import LandauDamping.Volterra.DensityDecayTransfer.DecayTransfer

/-!
# Density-decay transfer -- SummaryExport

The weighted `L² ⇒ L¹` conversion and the principal export of the density-decay transfer.

* **`L² ⇒ L¹` per mode** (`eq:L2-L1-mode-alpha0`, i.e. `lem:L2-to-L1` at `α = 0`, `σ > 1/2`):
  Cauchy--Schwarz against the **exactly evaluated** bracket integral, with the mode-free
  constant `c_σ` and the honest modal gain `|k|^{-1/2}`.
* **the `X`-norm** `‖f‖_X² = ∑_{k≠0} |k|·‖A(·,k)·|f̂(·,k)|‖_{L²(0,∞)}²` and the four parts of
  `thm:summary`: the `L²_t` transfer with its thin `ℓ²_k` summation (`eq:summary-L2`), the
  pointwise decay (`eq:summary-pointwise`, proved in `DecayTransfer`), and the two `L¹_t` routes
  (`eq:summary-L1-pointwise` in `DecayTransfer`, `eq:summary-L1-fromL2` here).

## What is *not* formalized here

The packaging lemma `lem:density-conversion-63` is a **restatement** of these parts (route (a):
pointwise transfer + `L¹`-from-pointwise; route (b): `L² ⇒ L¹` + the `L²` transfer), not a new
estimate. It is recorded as this documentation block and as `alignment:` rows against its
components rather than as a separate theorem: whether to formalize the packaged lemma at all, or
only `thm:summary` plus the component lemmas, is a representation choice, and the components
already carry every estimate. Its `ℓ²_k`-of-`L¹_t` aggregation (`eq:lemma63-l2k-L1t`) with
general mode weights `m(k)`, `M(k)` has no Lean counterpart at all.

## Migration notes -- the velocity-frequency type

As in the five modules before it, every bracket carries its velocity-frequency slot in
`EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)` rather than the source's sup-normed
`PDEGeometry.X d = Fin d → ℝ`: the source's `latticeVecToX k` is
`CylinderFourier.latticeToEuclidean k`, its `sgWeight_def` is `sobolevGevreyWeight_apply`, its
`latticeFreqSq k` is `CylinderFourier.latticeNorm k ^ 2` (`latticeNorm_sq`) -- so the source's
`Real.sqrt (latticeFreqSq k)`, the modal magnitude `|k|` carrying both the `X`-norm weight and
the `|k|^{-1/2}` Cauchy--Schwarz gain, is spelled `latticeNorm k` -- and its
`WeightedFourierSpaces.japaneseBracket k` is `CylinderFourier.latticeBracket k`, with
`one_le_japaneseBracket k` replaced by `one_le_mixedBracket k 0` (`latticeBracket` *is*
`mixedBracket` at velocity dimension `0`). Statements are verbatim modulo that re-typing, which
changes no real number.

Two proof-body differences, neither touching a statement:

* `memLp_mixedBracket_neg_rpow`'s continuity step is `CylinderFourier.continuous_mixedBracket`
  composed with `t ↦ t • latticeToEuclidean k`, instead of the source's rewrite of the on-line
  bracket to `Real.sqrt (1 + (1+t²)·latticeFreqSq k)` followed by `Real.continuous_sqrt` -- that
  rewrite existed only to expose a `√` the base already supplies (the same substitution
  `VolterraOperator`'s `continuous_A` made);
* `exp_mul_volterraSolution_setIntegral_le`'s `1 ≤ ⟨k⟩` step is `one_le_mixedBracket k 0`
  rather than a `japaneseBracket`-specific lemma.

The adapter `OneDimIntegralEstimates.integral_mixedBracket_onLine_rpow_eq` -- the exact
evaluation of `∫_{t>0} ⟨k,kt⟩^{-2p} dt` this module's Cauchy--Schwarz step spends -- lives in
`LandauDamping/Base/OneDimBracketIntegral.lean` as a D1 promotion candidate for
`AnalysisBase.FunctionSpaces.OneDimIntegralEstimates`, under that base module's own namespace,
so the call site reads exactly as in the source.

## Provenance

Migrated from `PDE/HarmonicAnalysis/Volterra/DensityDecayTransfer/SummaryExport.lean` at
TestProject tag `phase4-volterra-split` (`adf5841`), itself the byte-exact sixth slice of the
2,269-line `DensityDecayTransfer.lean`. All 14 declarations carried over under their own names;
nothing restated, reordered or reproved.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped ENNReal BigOperators

namespace Volterra

variable {d : Nat}

/-! ## Weighted `L²` ⇒ `L¹` (`eq:L2-L1-mode-alpha0`: `lem:L2-to-L1` at `α = 0`, `σ > 1/2`)

Cauchy--Schwarz against the **exactly evaluated** bracket integral
(`OneDimIntegralEstimates.integral_mixedBracket_onLine_rpow_eq`), with NO use of the **false**
reverse comparison `⟨k,kt⟩ ≳ ⟨k⟩·⟨kt⟩` (`rmk:comparison`, which fails for large `|k|`). Factor
`exp(λ⟨k,kt⟩^s)·|ρ̂| = (A·|ρ̂|)·⟨k,kt⟩^{-σ}` (since `A = ⟨k,kt⟩^σ·exp(λ⟨k,kt⟩^s)`), apply
Cauchy--Schwarz at `p = q = 2`, then evaluate the second factor
`∫ ⟨k,kt⟩^{-2σ} = |k|⁻¹·⟨k⟩^{1-2σ}·∫(1+w²)^{-σ}` exactly and bound `⟨k⟩^{1-2σ} ≤ 1` (needs
`σ > 1/2`: `1-2σ < 0`, `⟨k⟩ ≥ 1`). The modal gain is the honest `|k|^{-1/2}` with the `k`-free
constant `c_σ := (∫(1+w²)^{-σ} dw)^{1/2}` (finite iff `σ > 1/2`). -/

/-- **Mode-free `L²`→`L¹` Cauchy--Schwarz constant** `c_σ := (∫_{Ioi 0} (1+w²)^{-σ} dw)^{1/2}`.

Regime: the definition is unconditional, but the value is finite/positive only for `σ > 1/2`; it
is `k`-free, so the only modal dependence in the resulting `L¹_t` bound is the explicit
`|k|^{-1/2}`. -/
noncomputable def cSigma (σ : ℝ) : ℝ :=
  Real.sqrt (∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-σ))

theorem cSigma_def (σ : ℝ) :
    cSigma σ = Real.sqrt (∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-σ)) := rfl

/-- `c_σ > 0` for `σ > 1/2`, from positivity of the `(1+w²)^{-σ}` integral at `β = 2σ`.

Regime: `1/2 < σ` is exactly the convergence threshold `2σ > 1` of the defining integral. -/
theorem cSigma_pos {σ : ℝ} (hσ : 1 / 2 < σ) : 0 < cSigma σ := by
  rw [cSigma_def]
  refine Real.sqrt_pos.mpr ?_
  have h := OneDimIntegralEstimates.zero_lt_integral_one_add_sq_rpow (β := 2 * σ) (by linarith)
  simpa only [show (-(2 * σ) / 2 : ℝ) = -σ by ring] using h

/-- **The bracket profile is in `L²`**: for `σ > 1/2` and `k ≠ 0`,
`t ↦ ⟨k,kt⟩^{-σ} ∈ L²(Ioi 0)`. Its square `⟨k,kt⟩^{-2σ} = (⟨k,kt⟩²)^{-σ}` is dominated by
`(|k|²)^{-σ}·(1+t²)^{-σ}` (using `⟨k,kt⟩² = 1+(1+t²)·|k|² ≥ |k|²·(1+t²)`), and `(1+t²)^{-σ}` is
integrable on `Ioi 0` exactly for `σ > 1/2`.

Regime: the half-line `(0, ∞)` at exponent `2`, a **fixed** mode `k ≠ 0` (`k ≠ 0` is what makes
`|k|² > 0`, hence the dominating constant `(|k|²)^{-σ}` finite); `1/2 < σ` is the integrability
threshold at `β = 2σ` and cannot be relaxed. -/
theorem memLp_mixedBracket_neg_rpow {σ : ℝ} (hσ : 1 / 2 < σ) {k : LatticeVec d} (hk : k ≠ 0) :
    MemLp (fun t => mixedBracket k (t • latticeToEuclidean k) ^ (-σ)) 2
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hLpos : (0 : ℝ) < latticeNorm k ^ 2 :=
    lt_of_lt_of_le one_pos (one_le_latticeNorm_sq hk)
  -- continuity ⇒ strong measurability of `g` and `g²`
  have hmb : Continuous fun t : ℝ => mixedBracket k (t • latticeToEuclidean k) :=
    (continuous_mixedBracket k).comp (continuous_id.smul continuous_const)
  have hgcont : Continuous fun t : ℝ => mixedBracket k (t • latticeToEuclidean k) ^ (-σ) :=
    hmb.rpow_const (fun t => Or.inl
      (lt_of_lt_of_le one_pos (one_le_mixedBracket_onLine t k)).ne')
  -- pointwise domination `(⟨k,kt⟩^{-σ})² ≤ (|k|²)^{-σ}·(1+t²)^{-σ}`
  have hpt : ∀ t : ℝ, (mixedBracket k (t • latticeToEuclidean k) ^ (-σ)) ^ 2
      ≤ (latticeNorm k ^ 2) ^ (-σ) * (1 + t ^ 2) ^ (-σ) := by
    intro t
    set b := mixedBracket k (t • latticeToEuclidean k) with hbdef
    have hb1 : (1 : ℝ) ≤ b := one_le_mixedBracket_onLine t k
    have hbpos : (0 : ℝ) < b := lt_of_lt_of_le one_pos hb1
    have hb2 : b ^ 2 = 1 + (1 + t ^ 2) * latticeNorm k ^ 2 := mixedBracket_onLine_sq t k
    have hkey : (b ^ (-σ)) ^ 2 = (b ^ 2) ^ (-σ) := by
      rw [← Real.rpow_natCast (b ^ (-σ)) 2, ← Real.rpow_natCast b 2,
        ← Real.rpow_mul hbpos.le, ← Real.rpow_mul hbpos.le]
      congr 1; ring
    have hge : latticeNorm k ^ 2 * (1 + t ^ 2) ≤ b ^ 2 := by
      rw [hb2, show (1 + t ^ 2) * latticeNorm k ^ 2 = latticeNorm k ^ 2 * (1 + t ^ 2) from by ring]
      linarith
    have hpos2 : 0 < latticeNorm k ^ 2 * (1 + t ^ 2) := mul_pos hLpos (by positivity)
    rw [hkey]
    calc (b ^ 2) ^ (-σ)
        ≤ (latticeNorm k ^ 2 * (1 + t ^ 2)) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos hpos2 hge (by linarith)
      _ = (latticeNorm k ^ 2) ^ (-σ) * (1 + t ^ 2) ^ (-σ) :=
          Real.mul_rpow hLpos.le (by positivity)
  -- the dominating profile is integrable on `Ioi 0` (at `β = 2σ`)
  have hdom : IntegrableOn
      (fun t => (latticeNorm k ^ 2) ^ (-σ) * (1 + t ^ 2) ^ (-σ)) (Set.Ioi 0) := by
    have hb : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-σ)) (Set.Ioi 0) := by
      have h := OneDimIntegralEstimates.integrableOn_one_add_sq_rpow (β := 2 * σ) (by linarith)
      simpa only [show (-(2 * σ) / 2 : ℝ) = -σ by ring] using h
    exact hb.const_mul _
  refine (memLp_two_iff_integrable_sq hgcont.aestronglyMeasurable).mpr ?_
  refine Integrable.mono' hdom (hgcont.pow 2).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t _ => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hpt t

/-- **`eq:L2-L1-mode-alpha0`** (`lem:L2-to-L1` at `α = 0`, `σ > 1/2`) -- weighted `L²` ⇒ `L¹`
per mode `k ≠ 0`:
`∫_{Ioi 0} exp(λ⟨k,kt⟩^s)·‖ρ(t)‖ dt ≤ c_σ·|k|^{-1/2}·(∫_{Ioi 0} A(t,k)²·‖ρ(t)‖² dt)^{1/2}`,
with `c_σ = (∫(1+w²)^{-σ})^{1/2}` and `|k| = latticeNorm k` (so `|k|^{-1/2} = √(|k|⁻¹)` and
`(∫A²‖ρ‖²)^{1/2} = √(∫(A·‖ρ‖)²)`). Cauchy--Schwarz against the exactly-evaluated bracket
integral: the honest modal gain `|k|^{-1/2}` comes from
`∫⟨k,kt⟩^{-2σ} = |k|⁻¹·⟨k⟩^{1-2σ}·∫(1+w²)^{-σ} ≤ |k|⁻¹·∫(1+w²)^{-σ}` (`⟨k⟩^{1-2σ} ≤ 1` for
`σ > 1/2`). No reverse bracket comparison is used (`rmk:comparison`).

Regime: the half-line `(0, ∞)` and a **fixed** mode `k ≠ 0`; `1/2 < σ` is used twice and is
essential -- once for the finiteness of `c_σ`, once for `⟨k⟩^{1-2σ} ≤ 1`. No Volterra equation,
no kernel bound and no smallness enter: this is a pure weighted-norm conversion, valid for any
`ρ` whose weighted profile is in `L²`. -/
theorem exp_mul_volterraSolution_setIntegral_le {σ lam s : ℝ}
    (hσ : 1 / 2 < σ) {k : LatticeVec d} (hk : k ≠ 0) {ρ : ℝ → ℂ}
    (hρ : MemLp (fun t => A σ lam s k t * ‖ρ t‖) 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    ∫ t in Set.Ioi 0,
        Real.exp (lam * mixedBracket k (t • latticeToEuclidean k) ^ s) * ‖ρ t‖
      ≤ cSigma σ * Real.sqrt (latticeNorm k)⁻¹
        * Real.sqrt (∫ t in Set.Ioi 0, (A σ lam s k t * ‖ρ t‖) ^ 2) := by
  have hnkpos : (0 : ℝ) < latticeNorm k := lt_of_lt_of_le one_pos (one_le_latticeNorm hk)
  -- Cauchy--Schwarz factors: nonnegativity and `MemLp` at exponent `ENNReal.ofReal 2 = 2`
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hf_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t => A σ lam s k t * ‖ρ t‖ :=
    ae_of_all _ (fun t => mul_nonneg (A_nonneg σ lam s k t) (norm_nonneg _))
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t => mixedBracket k (t • latticeToEuclidean k) ^ (-σ) :=
    ae_of_all _ (fun t => Real.rpow_nonneg (mixedBracket_nonneg _ _) _)
  have hfM : MemLp (fun t => A σ lam s k t * ‖ρ t‖) (ENNReal.ofReal 2)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by rw [h2]; exact hρ
  have hgM : MemLp (fun t => mixedBracket k (t • latticeToEuclidean k) ^ (-σ)) (ENNReal.ofReal 2)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    rw [h2]; exact memLp_mixedBracket_neg_rpow hσ hk
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    hf_nonneg hg_nonneg hfM hgM
  -- factor the LHS integrand `exp(λ⟨k,kt⟩^s)·‖ρ‖ = (A·‖ρ‖)·⟨k,kt⟩^{-σ}`
  have hint : ∀ t : ℝ,
      Real.exp (lam * mixedBracket k (t • latticeToEuclidean k) ^ s) * ‖ρ t‖
        = (A σ lam s k t * ‖ρ t‖) * mixedBracket k (t • latticeToEuclidean k) ^ (-σ) := by
    intro t
    have hbpos : 0 < mixedBracket k (t • latticeToEuclidean k) :=
      lt_of_lt_of_le one_pos (one_le_mixedBracket_onLine t k)
    have hA : A σ lam s k t * mixedBracket k (t • latticeToEuclidean k) ^ (-σ)
        = Real.exp (lam * mixedBracket k (t • latticeToEuclidean k) ^ s) := by
      rw [A_def, sobolevGevreyWeight_apply, mul_right_comm, ← Real.rpow_add hbpos,
        add_neg_cancel, Real.rpow_zero, one_mul]
    rw [mul_right_comm, hA]
  have hLHS_eq : ∫ t in Set.Ioi 0,
        Real.exp (lam * mixedBracket k (t • latticeToEuclidean k) ^ s) * ‖ρ t‖
      = ∫ t in Set.Ioi 0,
        (A σ lam s k t * ‖ρ t‖) * mixedBracket k (t • latticeToEuclidean k) ^ (-σ) :=
    setIntegral_congr_fun measurableSet_Ioi (fun t _ => hint t)
  -- the bracket-power `L²` factor: `(∫⟨k,kt⟩^{-2σ})^{1/2} ≤ |k|^{-1/2}·c_σ`
  have hGfac :
      Real.sqrt (∫ (t : ℝ) in Set.Ioi 0, mixedBracket k (t • latticeToEuclidean k) ^ (-2 * σ))
        ≤ Real.sqrt (latticeNorm k)⁻¹ * cSigma σ := by
    have hInt_nonneg : 0 ≤ ∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-σ) :=
      setIntegral_nonneg measurableSet_Ioi
        (fun w _ => Real.rpow_nonneg (by positivity) _)
    have hjb : latticeBracket k ^ (1 - 2 * σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_mixedBracket k 0) (by linarith)
    rw [OneDimIntegralEstimates.integral_mixedBracket_onLine_rpow_eq hσ hk]
    have hbound : (latticeNorm k)⁻¹ * latticeBracket k ^ (1 - 2 * σ)
          * ∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-σ)
        ≤ (latticeNorm k)⁻¹ * ∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-σ) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc latticeBracket k ^ (1 - 2 * σ) * ∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-σ)
          ≤ 1 * ∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-σ) :=
            mul_le_mul_of_nonneg_right hjb hInt_nonneg
        _ = ∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-σ) := one_mul _
    calc Real.sqrt ((latticeNorm k)⁻¹ * latticeBracket k ^ (1 - 2 * σ)
            * ∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-σ))
        ≤ Real.sqrt ((latticeNorm k)⁻¹
            * ∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-σ)) := Real.sqrt_le_sqrt hbound
      _ = Real.sqrt (latticeNorm k)⁻¹ * cSigma σ := by
          rw [cSigma_def, Real.sqrt_mul (by positivity)]
  -- convert the two Hölder factors to `Real.sqrt` of the nat-power / `-2σ` integrands
  have hF2eq : ∀ t : ℝ, (A σ lam s k t * ‖ρ t‖) ^ (2 : ℝ) = (A σ lam s k t * ‖ρ t‖) ^ 2 := by
    intro t
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hF2int : (∫ t in Set.Ioi 0, (A σ lam s k t * ‖ρ t‖) ^ (2 : ℝ))
      = ∫ t in Set.Ioi 0, (A σ lam s k t * ‖ρ t‖) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi (fun t _ => hF2eq t)
  have hG2eq : ∀ t : ℝ,
      (mixedBracket k (t • latticeToEuclidean k) ^ (-σ)) ^ (2 : ℝ)
        = mixedBracket k (t • latticeToEuclidean k) ^ (-2 * σ) := by
    intro t
    have hbpos : 0 < mixedBracket k (t • latticeToEuclidean k) :=
      lt_of_lt_of_le one_pos (one_le_mixedBracket_onLine t k)
    rw [← Real.rpow_mul hbpos.le]
    congr 1; ring
  have hG2int :
      (∫ (t : ℝ) in Set.Ioi 0, (mixedBracket k (t • latticeToEuclidean k) ^ (-σ)) ^ (2 : ℝ))
        = ∫ (t : ℝ) in Set.Ioi 0, mixedBracket k (t • latticeToEuclidean k) ^ (-2 * σ) :=
    setIntegral_congr_fun measurableSet_Ioi (fun t _ => hG2eq t)
  -- assemble Cauchy--Schwarz with the evaluated bracket factor
  calc ∫ t in Set.Ioi 0,
          Real.exp (lam * mixedBracket k (t • latticeToEuclidean k) ^ s) * ‖ρ t‖
      = ∫ t in Set.Ioi 0,
          (A σ lam s k t * ‖ρ t‖) * mixedBracket k (t • latticeToEuclidean k) ^ (-σ) := hLHS_eq
    _ ≤ (∫ t in Set.Ioi 0, (A σ lam s k t * ‖ρ t‖) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
          * (∫ (t : ℝ) in Set.Ioi 0,
              (mixedBracket k (t • latticeToEuclidean k) ^ (-σ)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := hCS
    _ = Real.sqrt (∫ t in Set.Ioi 0, (A σ lam s k t * ‖ρ t‖) ^ 2)
          * Real.sqrt (∫ (t : ℝ) in Set.Ioi 0,
              mixedBracket k (t • latticeToEuclidean k) ^ (-2 * σ)) := by
        rw [hF2int, hG2int, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    _ ≤ Real.sqrt (∫ t in Set.Ioi 0, (A σ lam s k t * ‖ρ t‖) ^ 2)
          * (Real.sqrt (latticeNorm k)⁻¹ * cSigma σ) :=
        mul_le_mul_of_nonneg_left hGfac (Real.sqrt_nonneg _)
    _ = cSigma σ * Real.sqrt (latticeNorm k)⁻¹
          * Real.sqrt (∫ t in Set.Ioi 0, (A σ lam s k t * ‖ρ t‖) ^ 2) := by ring

/-! ## The principal export `thm:summary`, and the `X`-norm

The per-mode transfer milestones assembled into `thm:summary`, with all transfer constants
explicit, `k`-free and `H`-free:

* **(a) `L²_t` transfer** (`eq:summary-L2`) -- per mode `sqrt_integral_sq_volterraSolution_le`
  (`(∫A²|ρ̂|²)^{1/2} ≤ (1−ε₀)⁻¹·(∫A²|H|²)^{1/2}`, the real form of `DecayTransfer`'s
  `eLpNorm_A_volterraSolution_le`), plus the **thin `ℓ²_k` summation**
  `Xnorm_volterraSolution_le` giving `‖ρ‖_X ≤ (1−ε₀)⁻¹·‖H‖_X` in the mixed norm.
* **(b) pointwise decay transfer** (`eq:summary-pointwise`) -- `DecayTransfer`'s
  `A_mul_volterraSolution_decay`: `A·|ρ̂| ≤ (B_k/(1−CpBeta·ε_β))·⟨kt⟩^{-β}`.
* **(c1) `L¹_t` from pointwise decay** (`eq:summary-L1-pointwise`) -- `DecayTransfer`'s
  `A_mul_volterraSolution_setIntegral_le`: `∫₀^∞ A·|ρ̂| ≤ (c_β/(1−CpBeta·ε_β))·|k|⁻¹·B_k`.
* **(c2) `L¹_t` from the `L²_t` transfer** (`eq:summary-L1-fromL2`) --
  `exp_mul_volterraSolution_source_setIntegral_le`:
  `∫₀^∞ exp(λ⟨k,kt⟩^s)·|ρ̂| ≤ (c_σ/(1−ε₀))·|k|^{-1/2}·(∫A²|H|²)^{1/2}`. -/

/-- **`L²` `eLpNorm` ↔ `√∫·²` bridge**: for a nonnegative real profile `g` in `L²(μ)`,
`(‖g‖_{L²(μ)}).toReal = √(∫ g²)`. The standard identification of the `p = 2` Lebesgue seminorm
with the Bochner `L²` norm, specialised to a real nonnegative integrand so the weighted-`L²`
milestones (`eLpNorm` form) chain with the real `√∫·²` integrals of the `L¹` conversions.

Regime: **any** measure `μ` on `ℝ` and any nonnegative `g ∈ L²(μ)` -- no interval, no weight,
nothing Landau-damping-specific. Both hypotheses are needed: `hg0` to drop the `‖·‖`, `hg` to
make the `toReal` lossless. -/
theorem eLpNorm_two_toReal_eq_sqrt_integral_sq {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg0 : 0 ≤ᵐ[μ] g) (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ).toReal = Real.sqrt (∫ t, g t ^ 2 ∂μ) := by
  have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
  have hintnn : (0 : ℝ) ≤ ∫ t, g t ^ 2 ∂μ := integral_nonneg (fun t => by positivity)
  have hae : (∫ a, ‖g a‖ ^ (2 : ℝ) ∂μ) = ∫ t, g t ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hg0] with t ht
    rw [Real.norm_of_nonneg ht, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), h2, hae,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hintnn _), Real.sqrt_eq_rpow, one_div]

/-- **`eq:summary-L2`, per mode (real form)** -- the `L²_t` transfer phrased as the paper's
`(∫A²|ρ̂|²)^{1/2} ≤ (1−ε₀)⁻¹·(∫A²|H|²)^{1/2}` (the `√∫·²` form of
`eLpNorm_A_volterraSolution_le`, via the `eLpNorm` ↔ `√∫·²` bridge). The transfer constant
`(1−ε₀)⁻¹` (here `(1−ε₀).toReal⁻¹`) is explicit, `k`-free and `H`-free. Reused inside (c2).

Regime: the half-line `(0, ∞)` at exponent `2` and a **fixed** mode `k ≠ 0`; parameters
`0 ≤ σ`, `0 ≤ λ`, `0 ≤ s < 1`, and `ε₀ < 1`. The Volterra identity is needed only a.e. As in
`eLpNorm_A_volterraSolution_le`, the profile finiteness `hρ` is an *added* hypothesis relative
to the paper, which derives it from the Neumann representation. -/
theorem sqrt_integral_sq_volterraSolution_le {σ lam s : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k)
    (heps : eps0 σ lam s K < 1)
    {ρ H : ℝ → ℂ} (hρmeas : Measurable ρ)
    (hρ : MemLp (fun t => A σ lam s k t * ‖ρ t‖) 2 (volume.restrict (Set.Ioi 0)))
    (hH : MemLp (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0)))
    (hvolt : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0:ℝ))), ρ t = H t + volterraOp K k ρ t) :
    Real.sqrt (∫ t in Set.Ioi 0, (A σ lam s k t * ‖ρ t‖) ^ 2)
      ≤ (1 - eps0 σ lam s K).toReal⁻¹
        * Real.sqrt (∫ t in Set.Ioi 0, (A σ lam s k t * ‖H t‖) ^ 2) := by
  have hbρ : (eLpNorm (fun t => A σ lam s k t * ‖ρ t‖) 2 (volume.restrict (Set.Ioi 0))).toReal
      = Real.sqrt (∫ t in Set.Ioi 0, (A σ lam s k t * ‖ρ t‖) ^ 2) :=
    eLpNorm_two_toReal_eq_sqrt_integral_sq
      (ae_of_all _ fun t => mul_nonneg (A_nonneg σ lam s k t) (norm_nonneg _)) hρ
  have hbH : (eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0))).toReal
      = Real.sqrt (∫ t in Set.Ioi 0, (A σ lam s k t * ‖H t‖) ^ 2) :=
    eLpNorm_two_toReal_eq_sqrt_integral_sq
      (ae_of_all _ fun t => mul_nonneg (A_nonneg σ lam s k t) (norm_nonneg _)) hH
  rw [← hbρ, ← hbH]
  have hM := eLpNorm_A_volterraSolution_le hσ hlam hs0 hs1 hKb hk hKmeas heps hρmeas hρ hH hvolt
  have h1ne : (1 : ℝ≥0∞) - eps0 σ lam s K ≠ 0 := by
    rw [Ne, tsub_eq_zero_iff_le, not_le]; exact heps
  have hRHSne : (1 - eps0 σ lam s K)⁻¹
      * eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr h1ne) hH.2.ne
  calc (eLpNorm (fun t => A σ lam s k t * ‖ρ t‖) 2 (volume.restrict (Set.Ioi 0))).toReal
      ≤ ((1 - eps0 σ lam s K)⁻¹
          * eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0))).toReal :=
        ENNReal.toReal_mono hRHSne hM
    _ = (1 - eps0 σ lam s K).toReal⁻¹
          * (eLpNorm (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0))).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- **Squared mixed `ℓ²_k` `X`-norm** `‖f‖_X² = ∑_{k≠0} |k|·‖A(·,k)·|f̂(·,k)|‖_{L²(0,∞)}²`
(`def:XnormSq-shadow`), with `|k| = latticeNorm k` and per-mode `L²` seminorm in `ℝ≥0∞`. The `f`
argument is the full Fourier family `f̂ : LatticeVec d → ℝ → ℂ`.

Regime: the sum runs over the **nonzero** modes only (the zero mode is excluded throughout Part
A) and every per-mode integral is over `(0, ∞)`; the value lives in `ℝ≥0∞`, so no summability
hypothesis is needed. -/
noncomputable def XnormSq (σ lam s : ℝ) (f : LatticeVec d → ℝ → ℂ) : ℝ≥0∞ :=
  ∑' k : {k : LatticeVec d // k ≠ 0},
    ENNReal.ofReal (latticeNorm k.1)
      * eLpNorm (fun t => A σ lam s k.1 t * ‖f k.1 t‖) 2 (volume.restrict (Set.Ioi 0)) ^ 2

theorem XnormSq_def (σ lam s : ℝ) (f : LatticeVec d → ℝ → ℂ) :
    XnormSq σ lam s f
      = ∑' k : {k : LatticeVec d // k ≠ 0},
          ENNReal.ofReal (latticeNorm k.1)
            * eLpNorm (fun t => A σ lam s k.1 t * ‖f k.1 t‖) 2
                (volume.restrict (Set.Ioi 0)) ^ 2 := rfl

/-- **Mixed `ℓ²_k` `X`-norm** `‖f‖_X = (‖f‖_X²)^{1/2}`.

Regime: as `XnormSq`; the `ℝ≥0∞` `rpow` at `1/2` is total, so again no finiteness hypothesis. -/
noncomputable def Xnorm (σ lam s : ℝ) (f : LatticeVec d → ℝ → ℂ) : ℝ≥0∞ :=
  XnormSq σ lam s f ^ (1 / 2 : ℝ)

theorem Xnorm_def (σ lam s : ℝ) (f : LatticeVec d → ℝ → ℂ) :
    Xnorm σ lam s f = XnormSq σ lam s f ^ (1 / 2 : ℝ) := rfl

/-- **`eq:summary-L2`, the thin `ℓ²_k` summation (squared form)** -- summing the per-mode `L²`
transfer weighted by `|k|` over `k ≠ 0` gives `‖ρ‖_X² ≤ (1−ε₀)⁻²·‖H‖_X²`. The constant
`(1−ε₀)⁻²` is `k`-free and `H`-free, which is what lets it be pulled out of the sum.

Regime: all nonzero modes at once, on `(0, ∞)`, at exponent `2`; parameters `0 ≤ σ`, `0 ≤ λ`,
`0 ≤ s < 1`, `ε₀ < 1`. The per-mode hypotheses (`hKmeas`/`hρmeas`/`hρ`/`hH`/`hvolt`) are
quantified over every mode -- in particular the added a-priori profile finiteness `hρ` is now
assumed **at every** `k ≠ 0`. -/
theorem XnormSq_volterraSolution_le {σ lam s : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    (hKmeas : ∀ k : LatticeVec d, Measurable fun r => K r k)
    (heps : eps0 σ lam s K < 1)
    {ρ H : LatticeVec d → ℝ → ℂ} (hρmeas : ∀ k : LatticeVec d, Measurable (ρ k))
    (hρ : ∀ k : LatticeVec d, k ≠ 0 →
      MemLp (fun t => A σ lam s k t * ‖ρ k t‖) 2 (volume.restrict (Set.Ioi 0)))
    (hH : ∀ k : LatticeVec d, k ≠ 0 →
      MemLp (fun t => A σ lam s k t * ‖H k t‖) 2 (volume.restrict (Set.Ioi 0)))
    (hvolt : ∀ k : LatticeVec d, k ≠ 0 →
      ∀ᵐ t ∂(volume.restrict (Set.Ioi (0:ℝ))), ρ k t = H k t + volterraOp K k (ρ k) t) :
    XnormSq σ lam s ρ ≤ (1 - eps0 σ lam s K)⁻¹ ^ 2 * XnormSq σ lam s H := by
  simp only [XnormSq_def]
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun k => ?_)
  have hpm := eLpNorm_A_volterraSolution_le hσ hlam hs0 hs1 hKb k.2 (hKmeas k.1) heps
    (hρmeas k.1) (hρ k.1 k.2) (hH k.1 k.2) (hvolt k.1 k.2)
  calc ENNReal.ofReal (latticeNorm k.1)
          * eLpNorm (fun t => A σ lam s k.1 t * ‖ρ k.1 t‖) 2 (volume.restrict (Set.Ioi 0)) ^ 2
      ≤ ENNReal.ofReal (latticeNorm k.1)
          * ((1 - eps0 σ lam s K)⁻¹
              * eLpNorm (fun t => A σ lam s k.1 t * ‖H k.1 t‖) 2
                  (volume.restrict (Set.Ioi 0))) ^ 2 := by gcongr
    _ = (1 - eps0 σ lam s K)⁻¹ ^ 2
          * (ENNReal.ofReal (latticeNorm k.1)
              * eLpNorm (fun t => A σ lam s k.1 t * ‖H k.1 t‖) 2
                  (volume.restrict (Set.Ioi 0)) ^ 2) := by rw [mul_pow]; ring

/-- **`eq:summary-L2`, the thin `ℓ²_k` summation (`X`-norm form)** -- `‖ρ‖_X ≤ (1−ε₀)⁻¹·‖H‖_X`
in the mixed norm, from `XnormSq_volterraSolution_le` by taking square roots.

Regime: as `XnormSq_volterraSolution_le` -- all nonzero modes, `(0, ∞)`, exponent `2`,
`0 ≤ σ`, `0 ≤ λ`, `0 ≤ s < 1`, `ε₀ < 1`, with the added per-mode a-priori profile finiteness
`hρ`. -/
theorem Xnorm_volterraSolution_le {σ lam s : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    (hKmeas : ∀ k : LatticeVec d, Measurable fun r => K r k)
    (heps : eps0 σ lam s K < 1)
    {ρ H : LatticeVec d → ℝ → ℂ} (hρmeas : ∀ k : LatticeVec d, Measurable (ρ k))
    (hρ : ∀ k : LatticeVec d, k ≠ 0 →
      MemLp (fun t => A σ lam s k t * ‖ρ k t‖) 2 (volume.restrict (Set.Ioi 0)))
    (hH : ∀ k : LatticeVec d, k ≠ 0 →
      MemLp (fun t => A σ lam s k t * ‖H k t‖) 2 (volume.restrict (Set.Ioi 0)))
    (hvolt : ∀ k : LatticeVec d, k ≠ 0 →
      ∀ᵐ t ∂(volume.restrict (Set.Ioi (0:ℝ))), ρ k t = H k t + volterraOp K k (ρ k) t) :
    Xnorm σ lam s ρ ≤ (1 - eps0 σ lam s K)⁻¹ * Xnorm σ lam s H := by
  simp only [Xnorm_def]
  have h := XnormSq_volterraSolution_le hσ hlam hs0 hs1 hKb hKmeas heps hρmeas hρ hH hvolt
  calc XnormSq σ lam s ρ ^ (1 / 2 : ℝ)
      ≤ ((1 - eps0 σ lam s K)⁻¹ ^ 2 * XnormSq σ lam s H) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = (1 - eps0 σ lam s K)⁻¹ * XnormSq σ lam s H ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        congr 1
        rw [← ENNReal.rpow_natCast ((1 - eps0 σ lam s K)⁻¹) 2, ← ENNReal.rpow_mul,
          show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]

/-- **`eq:summary-L1-fromL2`** -- the weighted `L²_t ⇒ L¹_t` density estimate with the *source*
`H` on the right (the `L² ⇒ L¹` conversion chained with the `L²` transfer): for `σ > 1/2` and
`ε₀ < 1`, `∫₀^∞ exp(λ⟨k,kt⟩^s)·|ρ̂| ≤ (c_σ/(1−ε₀))·|k|^{-1/2}·(∫A²|H|²)^{1/2}`. The transfer
constant `c_σ/(1−ε₀)` is explicit, `k`-free and `H`-free; `|k|^{-1/2}` is the honest modal gain
(`rmk:comparison` avoided).

Regime: the half-line `(0, ∞)` and a **fixed** mode `k ≠ 0`; `1/2 < σ` (needed by the `L² ⇒ L¹`
conversion, and strictly stronger than the `0 ≤ σ` the `L²` transfer needs), `0 ≤ λ`,
`0 ≤ s < 1`, `ε₀ < 1`. The Volterra identity is needed only a.e.; the profile finiteness `hρ`
is the same added a-priori hypothesis as in the `L²` transfer. -/
theorem exp_mul_volterraSolution_source_setIntegral_le {σ lam s : ℝ}
    (hσ12 : 1 / 2 < σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k)
    (heps : eps0 σ lam s K < 1)
    {ρ H : ℝ → ℂ} (hρmeas : Measurable ρ)
    (hρ : MemLp (fun t => A σ lam s k t * ‖ρ t‖) 2 (volume.restrict (Set.Ioi 0)))
    (hH : MemLp (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0)))
    (hvolt : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0:ℝ))), ρ t = H t + volterraOp K k ρ t) :
    ∫ t in Set.Ioi 0,
        Real.exp (lam * mixedBracket k (t • latticeToEuclidean k) ^ s) * ‖ρ t‖
      ≤ cSigma σ / (1 - eps0 σ lam s K).toReal * Real.sqrt (latticeNorm k)⁻¹
        * Real.sqrt (∫ t in Set.Ioi 0, (A σ lam s k t * ‖H t‖) ^ 2) := by
  have hσ : (0 : ℝ) ≤ σ := by linarith
  have hM8 := exp_mul_volterraSolution_setIntegral_le hσ12 hk hρ
  have hM5 := sqrt_integral_sq_volterraSolution_le hσ hlam hs0 hs1 hKb hk hKmeas heps hρmeas
    hρ hH hvolt
  have hcσ : 0 ≤ cSigma σ := le_of_lt (cSigma_pos hσ12)
  calc ∫ t in Set.Ioi 0,
          Real.exp (lam * mixedBracket k (t • latticeToEuclidean k) ^ s) * ‖ρ t‖
      ≤ cSigma σ * Real.sqrt (latticeNorm k)⁻¹
          * Real.sqrt (∫ t in Set.Ioi 0, (A σ lam s k t * ‖ρ t‖) ^ 2) := hM8
    _ ≤ cSigma σ * Real.sqrt (latticeNorm k)⁻¹
          * ((1 - eps0 σ lam s K).toReal⁻¹
              * Real.sqrt (∫ t in Set.Ioi 0, (A σ lam s k t * ‖H t‖) ^ 2)) :=
        mul_le_mul_of_nonneg_left hM5 (mul_nonneg hcσ (Real.sqrt_nonneg _))
    _ = cSigma σ / (1 - eps0 σ lam s K).toReal * Real.sqrt (latticeNorm k)⁻¹
          * Real.sqrt (∫ t in Set.Ioi 0, (A σ lam s k t * ‖H t‖) ^ 2) := by ring

end Volterra
