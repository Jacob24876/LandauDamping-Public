import Mathlib

/-!
# Countable `L²` Minkowski: the `eLpNorm` of a pointwise `tsum`

The countable triangle inequality for `eLpNorm` at exponent `2`,

`eLpNorm (fun x => ∑' n, f n x) 2 μ ≤ ∑' n, eLpNorm (f n) 2 μ`

(`eLpNorm_two_tsum_le`), for an arbitrary measure space and an arbitrary
`NormedAddCommGroup`-valued family, together with the three partial-sum abbreviations and the
two `lintegral` lemmas it is assembled from.

The proof is the standard truncate-and-pass-to-the-limit argument in three steps: squaring
commutes with a monotone `⨆` in `ℝ≥0∞` (`ENNReal.sq_iSup_of_monotone`); each squared
partial-sum integral is bounded by the squared `tsum` of `eLpNorm`s
(`lintegral_sqEnormPartial_le` — finite Minkowski via `eLpNorm_sum_le`, then
`ENNReal.sum_le_tsum`); and monotone convergence (`lintegral_iSup'`) passes to the limit
(`lintegral_sq_tsum_enorm_le`). The three partial sums `enormPartial` / `sqEnormPartial` /
`normPartial` are deliberately opaque `def`s rather than inlined `Finset.sum`s: that is what
keeps the `lintegral_iSup'` unification first-order and avoids `whnf` blowup on the sum.

## Why this lives under `Base/`

Nothing here mentions a Landau-damping object -- no parameters, no echo kernel, no
Vlasov-Poisson field, no Volterra kernel. Every statement is quantified over an arbitrary
`MeasurableSpace α`, an arbitrary `MeasureTheory.Measure α` and an arbitrary
`NormedAddCommGroup E`. It is therefore a **promotion candidate for `AnalysisBase`** under
Phase 4 decision D1 (quarantine locally, promote in batches) -- a `FunctionSpaces`- or
`Measure`-layer file there. The namespaces are chosen so that promotion is a **file move with
zero renaming**: the six measure-theoretic declarations sit in `namespace MeasureTheory`
alongside the `eLpNorm` API they extend, and the one purely order-theoretic `ℝ≥0∞` fact sits
in `namespace ENNReal`, where it belongs -- it says nothing about measures.
**Do not add anything Landau-damping-specific to this module**; that would forfeit the
promotion.

## `eLpNorm_two_tsum_le` fills a real gap in Mathlib's `eLpNorm` API

Verified against the pinned Mathlib (`v4.29.1`), not assumed:

* Mathlib has the **binary** triangle inequality `MeasureTheory.eLpNorm_add_le` and its finite
  `Finset` form `MeasureTheory.eLpNorm_sum_le` (which this file consumes);
* the only countable variant present is `eLpNorm'_sum_norm_sub_le_tsum_of_cauchy_eLpNorm'`,
  which is **`private`** and is moreover specialised to a Cauchy-sequence hypothesis on
  consecutive differences -- it is machinery internal to the `Lp`-completeness proof, not a
  usable countable Minkowski inequality;
* there is no public `eLpNorm (fun x => ∑' n, f n x) p μ ≤ ∑' n, eLpNorm (f n) p μ`.

So this is genuinely new content rather than a re-derivation of something reachable by
`exact?`. It is stated only at `p = 2` because the proof squares; the general `p` version
would need a different argument and is not needed by any consumer here.

## Provenance

Split out of `LandauDamping/Volterra/DensityDecayTransfer/NeumannSeries.lean`, which is
itself the migration of
`PDE/HarmonicAnalysis/Volterra/DensityDecayTransfer/NeumannSeries.lean` at TestProject tag
`phase4-volterra-split` (`adf5841`). **Statements and proofs verbatim**: only the enclosing
namespace and this header differ. In the source these seven declarations sat in
`namespace Volterra`, where they were unreachable for any other consumer -- the move is what
makes them findable and promotable, and the Volterra chain's call sites are unchanged because
`NeumannSeries` already `open MeasureTheory`.
-/

open scoped ENNReal BigOperators

namespace ENNReal

/-- Squaring commutes with a monotone `⨆` over `ℕ` in `ℝ≥0∞`. -/
theorem sq_iSup_of_monotone {a : ℕ → ℝ≥0∞} (ha : Monotone a) :
    (⨆ n, a n) ^ 2 = ⨆ n, (a n) ^ 2 := by
  rw [pow_two, ENNReal.iSup_mul]
  simp_rw [ENNReal.mul_iSup]
  apply le_antisymm
  · refine iSup_le (fun n => iSup_le (fun m => le_iSup_of_le (max n m) ?_))
    rw [pow_two]
    exact mul_le_mul' (ha (le_max_left n m)) (ha (le_max_right n m))
  · refine iSup_le (fun k => ?_)
    rw [pow_two]
    exact le_iSup_of_le k (le_iSup_of_le k le_rfl)

end ENNReal

namespace MeasureTheory

/-- Opaque `ℝ≥0∞`-valued partial sum of enorms (kept opaque to avoid `whnf` blowup). -/
noncomputable def enormPartial {α E : Type*} [NormedAddCommGroup E]
    (f : ℕ → α → E) (N : ℕ) (x : α) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range N, ‖f n x‖ₑ

/-- Opaque squared partial sum (keeps `lintegral_iSup'` unification first-order). -/
noncomputable def sqEnormPartial {α E : Type*} [NormedAddCommGroup E]
    (f : ℕ → α → E) (N : ℕ) (x : α) : ℝ≥0∞ :=
  (enormPartial f N x) ^ 2

/-- Opaque real-valued partial sum of norms. -/
def normPartial {α E : Type*} [NormedAddCommGroup E]
    (f : ℕ → α → E) (N : ℕ) (x : α) : ℝ :=
  ∑ n ∈ Finset.range N, ‖f n x‖

set_option maxHeartbeats 1000000 in
-- The `enorm`/`ofReal`/`rpow`-vs-`pow` bridging between `∫⁻ ‖·‖ₑ ^ (2:ℝ)`, `eLpNorm'` and
-- `eLpNorm` is several `ENNReal.rpow_natCast` rewrites deep, each re-elaborating the
-- `Finset.sum` partial sum; the default budget is not enough for the assembled `calc`.
/-- Each squared partial-sum integral is bounded by the squared `tsum` of `eLpNorm`s.

Regime: an arbitrary measure space, every truncation index `N`, exponent `2`; only
`AEStronglyMeasurable` of each `f n` is needed (no finiteness). -/
theorem lintegral_sqEnormPartial_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → α → E} (hf : ∀ n, AEStronglyMeasurable (f n) μ) (N : ℕ) :
    ∫⁻ x, sqEnormPartial f N x ∂μ ≤ (∑' n, eLpNorm (f n) 2 μ) ^ 2 := by
  simp only [sqEnormPartial]
  have hSenorm : ∀ x, enormPartial f N x = ‖normPartial f N x‖ₑ := by
    intro x
    have hnn : (0:ℝ) ≤ normPartial f N x := Finset.sum_nonneg (fun n _ => norm_nonneg _)
    rw [Real.enorm_of_nonneg hnn, normPartial,
      ENNReal.ofReal_sum_of_nonneg (fun n _ => norm_nonneg _)]
    simp_rw [ofReal_norm_eq_enorm]
    rfl
  have hgNmeas : ∀ n, AEStronglyMeasurable (fun x => ‖f n x‖) μ := fun n => (hf n).norm
  have hlint : ∫⁻ x, (enormPartial f N x) ^ 2 ∂μ = (eLpNorm (normPartial f N) 2 μ) ^ 2 := by
    have h1 : ∫⁻ x, ‖normPartial f N x‖ₑ ^ (2:ℝ) ∂μ
        = (eLpNorm' (normPartial f N) 2 μ) ^ (2:ℝ) :=
      lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num)
    have h2 : eLpNorm (normPartial f N) 2 μ = eLpNorm' (normPartial f N) 2 μ := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
    calc ∫⁻ x, (enormPartial f N x) ^ 2 ∂μ
        = ∫⁻ x, ‖normPartial f N x‖ₑ ^ (2:ℝ) ∂μ := by
          refine lintegral_congr (fun x => ?_)
          rw [hSenorm x, ← ENNReal.rpow_natCast (‖normPartial f N x‖ₑ) 2]; norm_num
      _ = (eLpNorm' (normPartial f N) 2 μ) ^ (2:ℝ) := h1
      _ = (eLpNorm (normPartial f N) 2 μ) ^ 2 := by
          rw [h2, ← ENNReal.rpow_natCast (eLpNorm' (normPartial f N) 2 μ) 2]; norm_num
  rw [hlint]
  have hmink : eLpNorm (normPartial f N) 2 μ ≤ ∑ n ∈ Finset.range N, eLpNorm (f n) 2 μ := by
    have heqfun : normPartial f N = ∑ n ∈ Finset.range N, fun x => ‖f n x‖ := by
      funext x; simp [normPartial, Finset.sum_apply]
    rw [heqfun]
    refine le_trans (eLpNorm_sum_le (fun n _ => hgNmeas n) (by norm_num)) (le_of_eq ?_)
    exact Finset.sum_congr rfl (fun n _ => eLpNorm_norm (f n))
  have hle : eLpNorm (normPartial f N) 2 μ ≤ ∑' n, eLpNorm (f n) 2 μ :=
    le_trans hmink (ENNReal.sum_le_tsum _)
  exact pow_le_pow_left' hle 2

set_option maxHeartbeats 1000000 in
-- `lintegral_iSup'` must unify against `⨆ N, sqEnormPartial f N x` under a `Monotone`
-- side goal; the unification plus the four `AEMeasurable` sub-derivations exceed the
-- default budget.
/-- Monotone-convergence bound: the integral of the squared `tsum` of enorms is bounded.

Regime: an arbitrary measure space, exponent `2`; the `⨆` over truncations is taken pointwise,
so no uniform integrability is needed -- only `AEStronglyMeasurable` of each `f n`. -/
theorem lintegral_sq_tsum_enorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → α → E} (hf : ∀ n, AEStronglyMeasurable (f n) μ) :
    ∫⁻ x, (∑' n, ‖f n x‖ₑ) ^ 2 ∂μ ≤ (∑' n, eLpNorm (f n) 2 μ) ^ 2 := by
  have hfe : ∀ n, AEMeasurable (fun x => ‖f n x‖ₑ) μ := fun n => (hf n).enorm
  have hSmono : ∀ x, Monotone (fun N => enormPartial f N x) := by
    intro x m n hmn
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hmn)
  have hgsup : ∀ x, (∑' n, ‖f n x‖ₑ) = ⨆ N, enormPartial f N x :=
    fun x => ENNReal.tsum_eq_iSup_nat
  have hSmeas : ∀ N, AEMeasurable (enormPartial f N) μ := by
    intro N
    have h := Finset.aemeasurable_sum (Finset.range N) (fun n _ => hfe n)
    refine h.congr (ae_of_all _ (fun x => ?_))
    simp [enormPartial, Finset.sum_apply]
  have hS2meas : ∀ N, AEMeasurable (sqEnormPartial f N) μ :=
    fun N => (hSmeas N).pow_const 2
  have hS2mono : ∀ᵐ x ∂μ, Monotone (fun N => sqEnormPartial f N x) :=
    ae_of_all _ (fun x m n hmn => pow_le_pow_left' (hSmono x hmn) 2)
  have hcongr : ∫⁻ x, (∑' n, ‖f n x‖ₑ) ^ 2 ∂μ = ∫⁻ x, ⨆ N, sqEnormPartial f N x ∂μ := by
    refine lintegral_congr (fun x => ?_)
    rw [hgsup x, ENNReal.sq_iSup_of_monotone (hSmono x)]
    rfl
  rw [hcongr, lintegral_iSup' hS2meas hS2mono]
  exact iSup_le (fun N => lintegral_sqEnormPartial_le hf N)

set_option maxHeartbeats 1000000 in
-- The real-exponent `ℝ≥0∞` bookkeeping (`rpow` 2 then 1/2, via `ENNReal.rpow_natCast`
-- and `ENNReal.rpow_mul`) is elaborated three times over the same `tsum`-valued
-- integrand; the default budget is not enough.
/-- **Countable `L²` triangle inequality** (Minkowski for a `tsum`): the `eLpNorm` of a
pointwise `tsum` is bounded by the `tsum` of the `eLpNorm`s.

Regime: an arbitrary measure space and an arbitrary `NormedAddCommGroup` target, at the
**fixed** exponent `2` (the proof squares, so it does not generalise to `p ≠ 2` as written);
`AEStronglyMeasurable` of each summand, and nothing else -- the bound is trivially true when
the right-hand side is `∞`. -/
theorem eLpNorm_two_tsum_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → α → E} (hf : ∀ n, AEStronglyMeasurable (f n) μ) :
    eLpNorm (fun x => ∑' n, f n x) 2 μ ≤ ∑' n, eLpNorm (f n) 2 μ := by
  set T := ∑' n, eLpNorm (f n) 2 μ with hT
  have hfinal : eLpNorm (fun x => ∑' n, f n x) 2 μ
      = (∫⁻ x, ‖∑' n, f n x‖ₑ ^ (2:ℝ) ∂μ) ^ (1/(2:ℝ)) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num), eLpNorm'_eq_lintegral_enorm,
      ENNReal.toReal_ofNat]
  rw [hfinal]
  have hmono : ∫⁻ x, ‖∑' n, f n x‖ₑ ^ (2:ℝ) ∂μ ≤ ∫⁻ x, (∑' n, ‖f n x‖ₑ) ^ (2:ℝ) ∂μ := by
    refine lintegral_mono (fun x => ?_)
    gcongr
    exact enorm_tsum_le_tsum_enorm
  have hinner : ∫⁻ x, ‖∑' n, f n x‖ₑ ^ (2:ℝ) ∂μ ≤ T ^ (2:ℝ) := by
    refine le_trans hmono ?_
    have e2 : T ^ (2:ℝ) = T ^ 2 := by rw [← ENNReal.rpow_natCast T 2]; norm_num
    rw [e2]
    calc ∫⁻ x, (∑' n, ‖f n x‖ₑ) ^ (2:ℝ) ∂μ
        = ∫⁻ x, (∑' n, ‖f n x‖ₑ) ^ 2 ∂μ := by
          refine lintegral_congr (fun x => ?_)
          rw [← ENNReal.rpow_natCast (∑' n, ‖f n x‖ₑ) 2]; norm_num
      _ ≤ T ^ 2 := lintegral_sq_tsum_enorm_le hf
  calc (∫⁻ x, ‖∑' n, f n x‖ₑ ^ (2:ℝ) ∂μ) ^ (1/(2:ℝ))
      ≤ (T ^ (2:ℝ)) ^ (1/(2:ℝ)) := ENNReal.rpow_le_rpow hinner (by norm_num)
    _ = T := by rw [← ENNReal.rpow_mul]; norm_num

end MeasureTheory
