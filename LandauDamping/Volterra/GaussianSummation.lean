import LandauDamping.Volterra.GaussianMain

/-!
# Gaussian kernel -- the `ℓ²_k`-weighted `L¹`-in-time summation

The last module of Stage 3, and the one Part B actually consumes. Sums the per-mode
`L¹`-in-time bounds against a lattice weight `|k|^{2a}`, giving
`(∑_{k≠0} |k|^{2a}·(∫₀^∞ e^{λ⟨k,kt⟩^s}|ρ̂|)²)^{1/2} ≤ c_σ·‖ρ‖_X` (`prop:L1-summation`), then
discharges its hypothesis from Part A (`cor:L1-from-X`) and finally instantiates at the
constructed Neumann density for the model VP kernel.

The chain of four statements is: a power-weight comparison, an unconditional `L²` bridge, the
per-mode summand bound, and the summation itself -- after which two corollaries remove
hypotheses rather than adding content.

## Why everything is stated in `ℝ≥0∞`

`l1_summation` and both corollaries are **total**: no summability or finiteness side
conditions. When `ρ ∉ X` the right-hand side is `⊤` and the bound holds degenerately. That is
what lets `ofReal_setIntegral_sq_le_eLpNorm_sq` be stated with no integrability hypothesis at
all -- if `g ∉ L²(μ)` its right-hand side is `⊤`. The alternative (carrying `MemLp` premises
through the summation) would force every consumer to establish per-mode membership before it
could even state the bound.

## The admissible weight range

`a ≤ 1` is exactly what `lem:power-weight-comparison` needs, and it is sharp for the method:
the weight collapse is `|k|^{2a}·|k|⁻¹ = |k|^{2a-1} ≤ |k|`, which needs `2a-1 ≤ 1`. The `|k|⁻¹`
being cancelled is the Cauchy--Schwarz gain from Part A's `eq:L2-L1-mode-alpha0`, so the
admissible weight range is inherited from that conversion rather than chosen here. Paper A's
`lem:density-conversion-63`(b) records the same range as `m(k) = |k|^a`, `M(k) = 1` for `a ≤ 1`.

## Migration notes -- the velocity-frequency type

As in the modules before it: `Real.sqrt (latticeFreqSq k)` is `latticeNorm k`
(`latticeNorm_sq`) and `latticeVecToX k` is `latticeToEuclidean k`. Two places where this
matters more than cosmetically:

* the source's doubly-nested `Real.sqrt (Real.sqrt (latticeFreqSq k))⁻¹` becomes the single
  `Real.sqrt (latticeNorm k)⁻¹`, which is **exactly** the right-hand side shape of this repo's
  `exp_mul_volterraSolution_setIntegral_le`, so `l1_summation_cSigma` discharges `hper` by
  direct application with no bridging rewrite;
* the weight `ENNReal.ofReal (latticeNorm k)` appearing after the collapse is literally the
  weight this repo's `XnormSq` carries, so `XnormSq_def` composes with `ENNReal.tsum_le_tsum`
  with no intermediate step.

The folded `lem:freq-ge-one` (`1 ≤ |k|`) is `CylinderFourier.one_le_latticeNorm`, from the
base -- again cashing in one of the four declarations the `GaussianKernel` collapse dropped.

## Provenance

Migrated from `PDE/HarmonicAnalysis/Volterra/GaussianSummation.lean` at TestProject tag
`phase4-volterra-split` (`adf5841`). All 6 declarations carried over under their own names;
statements verbatim modulo the re-typing above.

`l1_summand_le`'s `hC : 0 ≤ C_σ` binder is **unused** in the proof (the two places
nonnegativity is needed use `sq_nonneg C_σ` instead). It is retained verbatim per the
migration rule rather than dropped, so the source and the port have the same signature; this
is the one `linter.unusedVariables` warning this module raises, and it is deliberate.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped ENNReal BigOperators

namespace Volterra

variable {d : Nat}

/-! ## Power-weight comparison (`lem:power-weight-comparison`) -/

/-- **`lem:power-weight-comparison`**: for an exponent `a ≤ 1` and a nonzero lattice mode `k`,
the `rpow` power `|k|^(2a-1)` of the separation magnitude is bounded by the magnitude itself.

The base satisfies `|k| ≥ 1` (`CylinderFourier.one_le_latticeNorm`, the folded
`lem:freq-ge-one`) and the exponent satisfies `2a-1 ≤ 1`, so `rpow` exponent-monotonicity
applies; `Real.rpow_one` rewrites the right-hand side.

Regime: `a ≤ 1` and `k ≠ 0`. **Both directions of the hypothesis are essential**: with a base
`< 1` the exponent monotonicity reverses, and `k ≠ 0` is what supplies `1 ≤ |k|`. This is the
step that fixes the admissible weight range of the whole summation. -/
theorem norm_rpow_two_a_sub_one_le {a : ℝ} (ha : a ≤ 1) {k : LatticeVec d} (hk : k ≠ 0) :
    latticeNorm k ^ (2 * a - 1) ≤ latticeNorm k := by
  have hbase : (1 : ℝ) ≤ latticeNorm k := one_le_latticeNorm hk
  have hexp : 2 * a - 1 ≤ 1 := by linarith
  calc latticeNorm k ^ (2 * a - 1)
      ≤ latticeNorm k ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase hexp
    _ = latticeNorm k := Real.rpow_one _

/-! ## An unconditional `L²` bridge -/

/-- **Unconditional `L²` bridge**: for any real `g`, `ENNReal.ofReal (∫ g²) ≤ ‖g‖_{L²(μ)}²`.

No integrability or measurability hypothesis is needed. When `g ∉ L²(μ)` the right-hand side
is `⊤` and the bound is trivial; otherwise it is the standard identification of `∫⁻ ‖g‖ₑ²`
with `‖g‖_{L²}²` together with the unconditional Bochner-vs-lower-Lebesgue estimate
`‖∫ g²‖ₑ ≤ ∫⁻ ‖g²‖ₑ`.

Regime: **any** measurable space, **any** measure, **any** real `g` -- nothing here is
Landau-damping-specific or even interval-specific, and it is stated that way deliberately so
the summation can avoid per-mode `MemLp` premises. Reusable. -/
theorem ofReal_setIntegral_sq_le_eLpNorm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (g : α → ℝ) :
    ENNReal.ofReal (∫ t, g t ^ 2 ∂μ) ≤ eLpNorm g 2 μ ^ 2 := by
  have hnn : (0 : ℝ) ≤ ∫ t, g t ^ 2 ∂μ := integral_nonneg (fun t => sq_nonneg _)
  -- pointwise: `‖g t ^ 2‖ₑ = ‖g t‖ₑ ^ 2`
  have hpt : ∀ t, ‖g t ^ 2‖ₑ = ‖g t‖ₑ ^ 2 := by
    intro t
    rw [Real.enorm_eq_ofReal (sq_nonneg (g t)), Real.enorm_eq_ofReal_abs (g t),
      ← ENNReal.ofReal_pow (abs_nonneg (g t)) 2, sq_abs]
  -- `‖g‖_{L²}² = ∫⁻ ‖g‖ₑ²`
  have npow_eq : ∀ x : ℝ≥0∞, x ^ (2 : ℕ) = x ^ (2 : ℝ) := by
    intro x; rw [← ENNReal.rpow_natCast x 2, Nat.cast_ofNat]
  have key : eLpNorm g 2 μ ^ 2 = ∫⁻ t, ‖g t‖ₑ ^ 2 ∂μ := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := g) (p := (2 : NNReal)) (by norm_num)
    simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at h
    rw [npow_eq, h]
    exact lintegral_congr (fun t => (npow_eq (‖g t‖ₑ)).symm)
  rw [key, ← Real.enorm_eq_ofReal hnn]
  calc ‖∫ t, g t ^ 2 ∂μ‖ₑ
      ≤ ∫⁻ t, ‖g t ^ 2‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ t, ‖g t‖ₑ ^ 2 ∂μ := lintegral_congr hpt

/-! ## The per-mode summand bound (core of `prop:L1-summation`) -/

/-- **Per-mode summand bound**, the core inequality of `prop:L1-summation`. Given the per-mode
`L¹_t → L²_t` conversion `hper`
`∫ e^{λ⟨k,kt⟩^s}|ρ̂| ≤ c_σ·|k|^{-1/2}·(∫ A²|ρ̂|²)^{1/2}`,
the `|k|^{2a}`-weighted squared on-line integral is bounded in `ℝ≥0∞` by
`c_σ²·|k|·‖A·|ρ̂|‖_{L²(0,∞)}²` -- i.e. exactly `c_σ²` times the `XnormSq` summand at `k`.

Square `hper`, which turns `|k|^{-1/2}` into `|k|⁻¹`; collapse the weights via
`|k|^{2a}·|k|⁻¹ = |k|^{2a-1} ≤ |k|` (`norm_rpow_two_a_sub_one_le`); then push through
`ENNReal.ofReal` and replace the real `∫ (A·‖ρ‖)²` by the `eLpNorm` square using the
unconditional bridge.

Regime: a **fixed** nonzero mode `k`, `a ≤ 1`, `0 ≤ c_σ`, and no finiteness hypothesis on `ρ`
at all -- the bridge absorbs the `L²` step, which is what keeps the summation total. -/
theorem l1_summand_le {σ lam s : ℝ} {C_σ : ℝ} (hC : 0 ≤ C_σ)
    {ρ : LatticeVec d → ℝ → ℂ} {a : ℝ} (ha : a ≤ 1) {k : LatticeVec d} (hk : k ≠ 0)
    (hper : ∫ t in Set.Ioi 0,
        Real.exp (lam * mixedBracket k (t • latticeToEuclidean k) ^ s) * ‖ρ k t‖
      ≤ C_σ * Real.sqrt (latticeNorm k)⁻¹
        * Real.sqrt (∫ t in Set.Ioi 0, (A σ lam s k t * ‖ρ k t‖) ^ 2)) :
    ENNReal.ofReal (latticeNorm k ^ (2 * a)
        * (∫ t in Set.Ioi 0,
            Real.exp (lam * mixedBracket k (t • latticeToEuclidean k) ^ s) * ‖ρ k t‖) ^ 2)
      ≤ ENNReal.ofReal (C_σ ^ 2)
        * (ENNReal.ofReal (latticeNorm k)
          * eLpNorm (fun t => A σ lam s k t * ‖ρ k t‖) 2 (volume.restrict (Set.Ioi 0)) ^ 2) := by
  have hI : (0 : ℝ) ≤ ∫ t in Set.Ioi 0,
      Real.exp (lam * mixedBracket k (t • latticeToEuclidean k) ^ s) * ‖ρ k t‖ :=
    integral_nonneg (fun t => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have hJ : (0 : ℝ) ≤ ∫ t in Set.Ioi 0, (A σ lam s k t * ‖ρ k t‖) ^ 2 :=
    integral_nonneg (fun t => sq_nonneg _)
  have hLpos : (0 : ℝ) < latticeNorm k :=
    lt_of_lt_of_le zero_lt_one (one_le_latticeNorm hk)
  have hM : latticeNorm k ^ (2 * a - 1) ≤ latticeNorm k :=
    norm_rpow_two_a_sub_one_le ha hk
  set L := latticeNorm k with hLdef
  set Ient := ∫ t in Set.Ioi 0,
    Real.exp (lam * mixedBracket k (t • latticeToEuclidean k) ^ s) * ‖ρ k t‖ with hIdef
  set Jint := ∫ t in Set.Ioi 0, (A σ lam s k t * ‖ρ k t‖) ^ 2 with hJdef
  -- collapse the power weights: `L^{2a}·L⁻¹ = L^{2a-1}`
  have collapse : L ^ (2 * a) * L⁻¹ = L ^ (2 * a - 1) := by
    rw [Real.rpow_sub hLpos, Real.rpow_one, div_eq_mul_inv]
  -- real inequality, then push through `ENNReal.ofReal`
  have hreal : L ^ (2 * a) * Ient ^ 2 ≤ C_σ ^ 2 * L * Jint := by
    have hsq : Ient ^ 2 ≤ (C_σ * Real.sqrt L⁻¹ * Real.sqrt Jint) ^ 2 :=
      pow_le_pow_left₀ hI hper 2
    have hexp : (C_σ * Real.sqrt L⁻¹ * Real.sqrt Jint) ^ 2 = C_σ ^ 2 * L⁻¹ * Jint := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hLpos.le), Real.sq_sqrt hJ]
    rw [hexp] at hsq
    calc L ^ (2 * a) * Ient ^ 2
        ≤ L ^ (2 * a) * (C_σ ^ 2 * L⁻¹ * Jint) :=
          mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hLpos.le _)
      _ = C_σ ^ 2 * (L ^ (2 * a) * L⁻¹) * Jint := by ring
      _ = C_σ ^ 2 * L ^ (2 * a - 1) * Jint := by rw [collapse]
      _ ≤ C_σ ^ 2 * L * Jint :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (sq_nonneg C_σ)) hJ
  calc ENNReal.ofReal (L ^ (2 * a) * Ient ^ 2)
      ≤ ENNReal.ofReal (C_σ ^ 2 * L * Jint) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (C_σ ^ 2) * (ENNReal.ofReal L * ENNReal.ofReal Jint) := by
        rw [show C_σ ^ 2 * L * Jint = C_σ ^ 2 * (L * Jint) from by ring,
          ENNReal.ofReal_mul (sq_nonneg C_σ), ENNReal.ofReal_mul hLpos.le]
    _ ≤ ENNReal.ofReal (C_σ ^ 2)
          * (ENNReal.ofReal L
            * eLpNorm (fun t => A σ lam s k t * ‖ρ k t‖) 2 (volume.restrict (Set.Ioi 0)) ^ 2) := by
        gcongr
        rw [hJdef]
        exact ofReal_setIntegral_sq_le_eLpNorm_sq (fun t => A σ lam s k t * ‖ρ k t‖)

/-! ## The summation itself (`prop:L1-summation`) -/

/-- **`prop:L1-summation`** (conditional form) -- the headline summation estimate. Given the
per-mode `L¹_t → L²_t` conversion at every nonzero mode with a `k`-free constant `c_σ ≥ 0`,
`(∑_{k≠0} |k|^{2a}·(∫₀^∞ e^{λ⟨k,kt⟩^s}|ρ̂|)²)^{1/2} ≤ c_σ·‖ρ‖_X`.

Bound each summand by `c_σ²` times the `XnormSq` summand (`l1_summand_le`), sum with
`ENNReal.tsum_le_tsum`, pull the `k`-free constant out (`ENNReal.tsum_mul_left`), then take
the monotone `(·)^{1/2}` and split the product.

Regime: all nonzero modes at once, `a ≤ 1`, `0 ≤ c_σ`. Stated in `ℝ≥0∞` and therefore
**total** -- no summability or finiteness hypotheses. The per-mode conversion is kept as an
explicit hypothesis here, matching the self-contained source statement; the corollaries below
discharge it. That the constant survives the summation unchanged is exactly because it is
`k`-free. -/
theorem l1_summation {σ lam s : ℝ} {C_σ : ℝ} (hC : 0 ≤ C_σ)
    {ρ : LatticeVec d → ℝ → ℂ}
    (hper : ∀ k : LatticeVec d, k ≠ 0 →
      ∫ t in Set.Ioi 0,
          Real.exp (lam * mixedBracket k (t • latticeToEuclidean k) ^ s) * ‖ρ k t‖
        ≤ C_σ * Real.sqrt (latticeNorm k)⁻¹
          * Real.sqrt (∫ t in Set.Ioi 0, (A σ lam s k t * ‖ρ k t‖) ^ 2))
    {a : ℝ} (ha : a ≤ 1) :
    (∑' k : {k : LatticeVec d // k ≠ 0},
        ENNReal.ofReal (latticeNorm k.1 ^ (2 * a)
          * (∫ t in Set.Ioi 0,
              Real.exp (lam * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ s)
                * ‖ρ k.1 t‖) ^ 2)) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal C_σ * Xnorm σ lam s ρ := by
  -- Step 1: the constant-pulled summation bound `∑ ≤ ofReal c_σ² · ‖ρ‖_X²`.
  have hsum :
      (∑' k : {k : LatticeVec d // k ≠ 0},
          ENNReal.ofReal (latticeNorm k.1 ^ (2 * a)
            * (∫ t in Set.Ioi 0,
                Real.exp (lam * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ s)
                  * ‖ρ k.1 t‖) ^ 2))
        ≤ ENNReal.ofReal (C_σ ^ 2) * XnormSq σ lam s ρ := by
    rw [XnormSq_def, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (fun k => l1_summand_le hC ha k.2 (hper k.1 k.2))
  -- Step 2: `ofReal c_σ² ^ (1/2) = ofReal c_σ` since `c_σ ≥ 0`.
  have hC2real : (C_σ ^ 2 : ℝ) ^ (1 / 2 : ℝ) = C_σ := by
    have h21 : ((2 : ℕ) : ℝ) * (1 / 2) = 1 := by norm_num
    rw [← Real.rpow_natCast C_σ 2, ← Real.rpow_mul hC, h21, Real.rpow_one]
  have hC2 : ENNReal.ofReal (C_σ ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal C_σ := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg C_σ) (by norm_num : (0 : ℝ) ≤ 1 / 2), hC2real]
  -- Step 3: take `(·)^{1/2}`, split the product, and rewrite the `X`-norm.
  calc (∑' k : {k : LatticeVec d // k ≠ 0},
            ENNReal.ofReal (latticeNorm k.1 ^ (2 * a)
              * (∫ t in Set.Ioi 0,
                  Real.exp (lam * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ s)
                    * ‖ρ k.1 t‖) ^ 2)) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (C_σ ^ 2) * XnormSq σ lam s ρ) ^ (1 / 2 : ℝ) := by gcongr
      _ = ENNReal.ofReal (C_σ ^ 2) ^ (1 / 2 : ℝ) * XnormSq σ lam s ρ ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal C_σ * Xnorm σ lam s ρ := by rw [hC2, ← Xnorm_def]

/-! ## Discharging the per-mode hypothesis from Part A (`cor:L1-from-X`) -/

/-- **`cor:L1-from-X`** -- the unconditional summation corollary. Instantiating `l1_summation`
with the Part A constant `c_σ := cSigma σ` removes `hper` as a hypothesis: for `σ > 1/2` and a
measurable family `ρ` of finite `X`-norm,
`(∑_{k≠0} |k|^{2a}·(∫ e^{λ⟨k,kt⟩^s}|ρ̂|)²)^{1/2} ≤ c_σ·‖ρ‖_X`.

`hper` is discharged by Part A's `exp_mul_volterraSolution_setIntegral_le`
(`eq:L2-L1-mode-alpha0`), whose right-hand side has exactly this shape with constant
`cSigma σ`; its `MemLp` premise comes from `memLp_A_H_of_Xnorm_lt_top` at the fixed mode, i.e.
from `hX`. `cSigma_pos` supplies `0 ≤ cSigma σ`.

Regime: `1/2 < σ` (inherited from the Part A conversion, and strictly stronger than the
`0 ≤ σ` the summation alone needs), `0 ≤ s`, `a ≤ 1`, per-mode measurable `ρ`, and
`‖ρ‖_X < ⊤` -- the last is what turns the global norm into the per-mode `MemLp` packages. -/
theorem l1_summation_cSigma {σ lam s : ℝ} (hσ : 1 / 2 < σ) (hs0 : 0 ≤ s)
    {ρ : LatticeVec d → ℝ → ℂ} (hρmeas : ∀ k, Measurable (ρ k))
    (hX : Xnorm σ lam s ρ < ⊤) {a : ℝ} (ha : a ≤ 1) :
    (∑' k : {k : LatticeVec d // k ≠ 0},
        ENNReal.ofReal (latticeNorm k.1 ^ (2 * a)
          * (∫ t in Set.Ioi 0,
              Real.exp (lam * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ s)
                * ‖ρ k.1 t‖) ^ 2)) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (cSigma σ) * Xnorm σ lam s ρ := by
  refine l1_summation (cSigma_pos hσ).le ?_ ha
  intro k hk
  exact exp_mul_volterraSolution_setIntegral_le hσ hk
    (memLp_A_H_of_Xnorm_lt_top (by linarith : (0 : ℝ) ≤ σ) hs0 hX hρmeas hk)

/-! ## The fully discharged form for the Neumann density (`cor:L1-from-X`, `K_VP` form) -/

/-- **`cor:L1-from-X` at the model VP kernel** -- the end of the Stage-3 chain, with every
hypothesis about the solution discharged. Chaining `l1_summation_cSigma` at
`ρ := fun k => ρ_N(K_VP α θ δ, k, H k)` with `K_VP_rhoNeumann_Xnorm_bound`
(`‖ρ_N‖_X ≤ 2·‖H‖_X`) gives, in terms of the **original input family** `H`,
`(∑_{k≠0} |k|^{2a}·(∫ e^{λ⟨k,kt⟩^s}|ρ̂_N|)²)^{1/2} ≤ c_σ·(2·‖H‖_X)`.

The two inputs about `ρ_N` are supplied rather than assumed:
* per-mode measurability from `measurable_rhoNeumann` fed `measurable_K_VP_slice` and `hHmeas`;
* `‖ρ_N‖_X < ⊤` from `K_VP_rhoNeumann_Xnorm_bound` plus `ENNReal.mul_lt_top`.

Regime: the smallness window `δ ≤ deltaBeta σ lam s 0 |α| (θ/2)` with `0 ≤ δ`, `α ≠ 0`,
`0 < θ`, `1/2 < σ`, `0 ≤ λ`, `0 ≤ s < 1`, `a ≤ 1`, and `‖H‖_X < ⊤` with per-mode measurable
`H`. Every constant is explicit and mode-free. As with the `X`-norm capstone, this is a bound
on the **constructed** Neumann density, not on an arbitrary Volterra solution. -/
theorem l1_summation_K_VP {α θ δ σ lam s : ℝ}
    (halpha : α ≠ 0) (htheta : 0 < θ) (hdelta0 : 0 ≤ δ) (hσ : 1 / 2 < σ)
    (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hdelta : δ ≤ deltaBeta σ lam s 0 |α| (θ / 2))
    {H : LatticeVec d → ℝ → ℂ} (hHmeas : ∀ k, Measurable (H k))
    (hX : Xnorm σ lam s H < ⊤) {a : ℝ} (ha : a ≤ 1) :
    (∑' k : {k : LatticeVec d // k ≠ 0},
        ENNReal.ofReal (latticeNorm k.1 ^ (2 * a)
          * (∫ t in Set.Ioi 0,
              Real.exp (lam * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ s)
                * ‖(fun k => rhoNeumann (K_VP α θ δ) k (H k)) k.1 t‖) ^ 2)) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (cSigma σ) * (2 * Xnorm σ lam s H) := by
  -- per-mode measurability of `ρ := fun k => ρ_N(K_VP α θ δ, k, H k)`
  have hρmeas : ∀ k, Measurable ((fun k => rhoNeumann (K_VP α θ δ) k (H k)) k) :=
    fun k => measurable_rhoNeumann (measurable_K_VP_slice α θ δ) (hHmeas k) k
  -- the `X`-norm bound `‖ρ_N‖_X ≤ 2·‖H‖_X`
  have hXbound : Xnorm σ lam s (fun k => rhoNeumann (K_VP α θ δ) k (H k))
      ≤ 2 * Xnorm σ lam s H :=
    K_VP_rhoNeumann_Xnorm_bound halpha htheta hdelta0 (by linarith : (0 : ℝ) ≤ σ)
      hlam hs0 hs1 hdelta hHmeas hX
  -- hence `‖ρ_N‖_X < ⊤`
  have hXrho : Xnorm σ lam s (fun k => rhoNeumann (K_VP α θ δ) k (H k)) < ⊤ :=
    lt_of_le_of_lt hXbound (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hX)
  -- apply the corollary at `ρ`, then chain the `X`-norm bound on the right factor
  calc (∑' k : {k : LatticeVec d // k ≠ 0},
            ENNReal.ofReal (latticeNorm k.1 ^ (2 * a)
              * (∫ t in Set.Ioi 0,
                  Real.exp (lam * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ s)
                    * ‖(fun k => rhoNeumann (K_VP α θ δ) k (H k)) k.1 t‖) ^ 2)) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (cSigma σ)
            * Xnorm σ lam s (fun k => rhoNeumann (K_VP α θ δ) k (H k)) :=
          l1_summation_cSigma hσ hs0 hρmeas hXrho ha
      _ ≤ ENNReal.ofReal (cSigma σ) * (2 * Xnorm σ lam s H) := by gcongr

end Volterra
