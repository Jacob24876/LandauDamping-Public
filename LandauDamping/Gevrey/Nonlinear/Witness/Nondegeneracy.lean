import Mathlib
import LandauDamping.Gevrey.Nonlinear.Witness.Nonvanishing
import LandauDamping.Gevrey.Nonlinear.Witness.Data

/-!
# P08 Stage C, slice S13b — the datum's objects are nondegenerate

`Witness/Data.lean` writes the datum's forty-five objects down; `Witness/Assemble.lean` and
`Witness.lean` assemble them into a term of `Nonlinear.MainData`.  **None of that rules out the
all-zero datum**, which satisfies `MainData` as well.  This module proves the objects are what
they are supposed to be: nonzero, moved by the two operators that are supposed to move them, and —
the clause that answers the reason the previous witness design was declined — **`B L w_α ≠ L B w_α`,
so the commutator of `eq:P08-decomp` is not structurally forced to zero.**

## The mode `2ℓ₀`, and why it is the right place to look

Every statement about the transport is read at the mode `k = 2ℓ₀`.  `Packet.transport` shifts the
profile's mode set by the field's mode set `{ℓ₀, −ℓ₀}`, and at `k = 2ℓ₀` exactly one of the two
summands survives: `k − ℓ₀ = ℓ₀` is in the profile mode set `{0, ±ℓ₀, ±2ℓ₀}` while
`k + ℓ₀ = 3ℓ₀` is not (`three_notMem_witS`, which needs `ℓ₀ ≠ 0`).  What is left is a single
explicit product, and every factor of it is either nowhere zero (`sepsSymbol`,
`sobolevGevreyWeight`), a nonzero constant (`−i ℓ₀_j`, the descent scalars), an affine function of
the frequency, or the one factor that must be handled on the velocity side — the `v^α` monomial.

## The commutator clause, and its one quantitative step

`B L w_α` and `L B w_α` have the *same* pairing factor and the *same* profile factor at `2ℓ₀`; they
differ only in where the Sobolev–Gevrey weight is evaluated, at `(2ℓ₀, η)` against
`(ℓ₀, η − tℓ₀)`.  Their mixed brackets differ by

`|ℓ₀|²(3 − t²) + 2t⟪η, ℓ₀⟫`,

which is a **nonconstant** affine function of the radial parameter when `t ≠ 0` and equals the
positive constant `3|ℓ₀|²` when `t = 0`; either way it is nonzero along a punctured line, and
`rpow_mul_exp_strictMono` turns "the brackets differ" into "the weights differ".  That step is the
only place `0 < σ + 1` and `0 ≤ lam` are used, and they are hypotheses **of this module**, never of
`witnessMainData`.

## Regime

`0 ≤ s < 2`, `0 < τ`, `ℓ₀ ≠ 0`, and **arbitrary real `t` of either sign** (gate G-T(a)).  The
weight clauses add `0 < σ + 1` and `0 ≤ lam`; the `S_ε` clause adds `ε ≠ 0`.  `d` is arbitrary
here — `0 < d` is needed by the *datum*, not by these statements.
-/

open MeasureTheory CylinderFourier FieldTrace
open scoped ComplexConjugate CylinderFourier SchwartzMap

noncomputable section

namespace LandauDamping.Nonlinear.Witness

variable {d : ℕ}

/-! ## Mode-set arithmetic at a nonzero field mode -/

/-- A nonzero lattice mode is not its own negative. -/
theorem ne_neg_self_of_ne_zero {ℓ₀ : Fin d → ℤ} (h : ℓ₀ ≠ 0) : ℓ₀ ≠ -ℓ₀ := by
  obtain ⟨i, hi⟩ : ∃ i, ℓ₀ i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (funext hc)
  intro hcon
  have := congrFun hcon i
  simp only [Pi.neg_apply] at this
  omega

/-- **`3ℓ₀` is off the profile mode set.**  This is what isolates a single summand of the
transport at `k = 2ℓ₀`, and it is exactly where `ℓ₀ ≠ 0` is spent. -/
theorem three_notMem_witS {ℓ₀ : Fin d → ℤ} (h : ℓ₀ ≠ 0) :
    (ℓ₀ + ℓ₀) - -ℓ₀ ∉ witS ℓ₀ := by
  obtain ⟨i, hi⟩ : ∃ i, ℓ₀ i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (funext hc)
  simp only [witS, Finset.mem_insert, Finset.mem_singleton]
  push Not
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro hcon
      have := congrFun hcon i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at this
      omega

/-- The doubled mode, as a Euclidean vector. -/
theorem latticeToEuclidean_two (ℓ₀ : Fin d → ℤ) :
    latticeToEuclidean (ℓ₀ + ℓ₀) = (2 : ℝ) • latticeToEuclidean ℓ₀ := by
  ext i
  simp only [latticeToEuclidean_apply, PiLp.smul_apply, smul_eq_mul, Pi.add_apply]
  push_cast
  ring

/-- The doubled mode has four times the squared lattice norm. -/
theorem latticeNorm_two_sq (ℓ₀ : Fin d → ℤ) :
    latticeNorm (ℓ₀ + ℓ₀) ^ 2 = 4 * latticeNorm ℓ₀ ^ 2 := by
  rw [latticeNorm, latticeNorm, latticeToEuclidean_two, norm_smul]
  simp only [Real.norm_ofNat, mul_pow]
  norm_num

/-! ## The base chain: every profile of the datum is nonzero at the mode `ℓ₀` -/

/-- The regularized base profile is **nowhere** zero: the symbol `σ_ε` is a positive Gaussian and
the base symbol is `1`. -/
theorem toSchwartz_witG_ne_zero {τ : ℝ} (hτ : 0 < τ) (ε : ℝ) (ℓ₀ k : Fin d → ℤ)
    (hk : k ∈ witS ℓ₀) (η : EuclideanSpace ℝ (Fin d)) :
    ((witG τ ε ℓ₀).Φ k).toSchwartz hτ η ≠ 0 := by
  rw [witG, Packet.mulSymbol_Φ, GaussProfile.mulTemperate_toSchwartz_apply,
    toSchwartz_witBase hτ ℓ₀ k hk]
  refine mul_ne_zero ?_ ?_
  · rw [witSepsSym_apply]
    simpa using (sepsSymbol_pos ε k η).ne'
  · simp

theorem toVel_witG_ne_zero {τ : ℝ} (hτ : 0 < τ) (ε : ℝ) (ℓ₀ k : Fin d → ℤ)
    (hk : k ∈ witS ℓ₀) : ((witG τ ε ℓ₀).Φ k).toVel hτ ≠ 0 :=
  GaussProfile.toVel_ne_zero_of_toSchwartz_apply hτ _ (toSchwartz_witG_ne_zero hτ ε ℓ₀ k hk 0)

/-- **`w_γ = v^γ S_ε f` is nonzero at every mode of the profile set.**  Read on the velocity side,
where `v^γ` is a monomial and not a derivative. -/
theorem toVel_witWw_ne_zero {τ : ℝ} (hτ : 0 < τ) (ε : ℝ) (ℓ₀ k : Fin d → ℤ)
    (hk : k ∈ witS ℓ₀) (γ : Fin d → ℕ) : ((witWw τ ε ℓ₀ γ).Φ k).toVel hτ ≠ 0 := by
  rw [witWw, Packet.velMul_Φ]
  exact GaussProfile.toVel_monomialMul_ne_zero hτ γ (toVel_witG_ne_zero hτ ε ℓ₀ k hk)

/-- The frequency-side form: `w_γ`'s profile is nonzero *somewhere*.  It is **not** nonzero at the
origin for `γ ≠ 0`, which is why this is an existence statement. -/
theorem exists_toSchwartz_witWw_ne_zero {τ : ℝ} (hτ : 0 < τ) (ε : ℝ) (ℓ₀ k : Fin d → ℤ)
    (hk : k ∈ witS ℓ₀) (γ : Fin d → ℕ) :
    ∃ η : EuclideanSpace ℝ (Fin d), ((witWw τ ε ℓ₀ γ).Φ k).toSchwartz hτ η ≠ 0 :=
  GaussProfile.exists_toSchwartz_ne_zero hτ _ (toVel_witWw_ne_zero hτ ε ℓ₀ k hk γ)

/-! ## The transport at the isolated mode -/

/-- The frequency at which the transport's pairing factor is `|ℓ₀|²`. -/
def etaStar (t : ℝ) (ℓ₀ : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  t • latticeToEuclidean (ℓ₀ + ℓ₀) + latticeToEuclidean ℓ₀

theorem inner_etaStar (t : ℝ) (ℓ₀ : Fin d → ℤ) :
    (inner ℝ (latticeToEuclidean ℓ₀)
        (etaStar t ℓ₀ - t • latticeToEuclidean (ℓ₀ + ℓ₀)) : ℝ) = latticeNorm ℓ₀ ^ 2 := by
  rw [etaStar, add_sub_cancel_left, real_inner_self_eq_norm_sq, latticeNorm]

/-- **`L g ≠ 0` at the isolated mode.**  The pairing factor is `|ℓ₀|² > 0` at `etaStar`, and the
transported base profile is nowhere zero. -/
theorem toSchwartz_witLg_ne_zero {τ : ℝ} (hτ : 0 < τ) (ε t : ℝ) {ℓ₀ : Fin d → ℤ}
    (hℓ₀ : ℓ₀ ≠ 0) :
    ((witLg hτ ε t ℓ₀).Φ (ℓ₀ + ℓ₀)).toSchwartz (half_pos hτ) (etaStar t ℓ₀) ≠ 0 := by
  rw [witLg, Packet.toSchwartz_transport_isolated hτ _ t (ne_neg_self_of_ne_zero hℓ₀)
    (show (ℓ₀ + ℓ₀) - -ℓ₀ ∉ (witG τ ε ℓ₀).S from three_notMem_witS hℓ₀)]
  refine mul_ne_zero ?_ ?_
  · rw [inner_etaStar]
    simpa using (pow_pos (latticeNorm_pos hℓ₀) 2).ne'
  · exact toSchwartz_witG_ne_zero hτ ε ℓ₀ _ (by simpa using self_mem_witS ℓ₀) _

/-! ## A frequency where the pairing, the weight gap and the profile are all nonzero -/

/-- **The frequency the commutator clause is read at.**

The profile factor is only known to be nonzero *somewhere* — it is a derivative of a Gaussian on
the frequency side — so the two explicit factors are made nonzero by moving along the field mode
`ℓ₀` from a point where the profile is nonzero.  Both explicit factors are affine in the radial
parameter with a nonzero slope, except the weight gap at `t = 0` where it is the positive constant
`3|ℓ₀|²`; `eventually_affine_ne_zero` covers both cases at once.

Regime: `0 < τ`, `0 ≤ s`, `0 < σ + 1`, `0 ≤ lam`, `ℓ₀ ≠ 0`, **arbitrary `t`**. -/
theorem exists_nondegenerate_frequency {τ : ℝ} (hτ : 0 < τ) (ε : ℝ) {σ lam s : ℝ}
    (hσ : 0 < σ + 1) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (t : ℝ) {ℓ₀ : Fin d → ℤ} (hℓ₀ : ℓ₀ ≠ 0)
    (α : Fin d → ℕ) :
    ∃ η : EuclideanSpace ℝ (Fin d),
      (inner ℝ (latticeToEuclidean ℓ₀) (η - t • latticeToEuclidean (ℓ₀ + ℓ₀)) : ℝ) ≠ 0
        ∧ sobolevGevreyWeight (σ + 1) lam s (ℓ₀ + ℓ₀) η
            ≠ sobolevGevreyWeight (σ + 1) lam s ℓ₀ (η - t • latticeToEuclidean ℓ₀)
        ∧ ((witWw τ ε ℓ₀ α).Φ ℓ₀).toSchwartz hτ (η - t • latticeToEuclidean ℓ₀) ≠ 0 := by
  classical
  set L : EuclideanSpace ℝ (Fin d) := latticeToEuclidean ℓ₀ with hL
  set N : ℝ := latticeNorm ℓ₀ with hN
  have hNpos : 0 < N := latticeNorm_pos hℓ₀
  have hLnorm : ‖L‖ = N := rfl
  -- the profile factor, and a point where it is nonzero
  obtain ⟨ζ₀, hζ₀⟩ := exists_toSchwartz_witWw_ne_zero hτ ε ℓ₀ ℓ₀ (self_mem_witS ℓ₀) α
  set η₀ : EuclideanSpace ℝ (Fin d) := ζ₀ + t • L with hη₀
  set u : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun η => ((witWw τ ε ℓ₀ α).Φ ℓ₀).toSchwartz hτ (η - t • L) with hu
  have hucont : Continuous u :=
    (((witWw τ ε ℓ₀ α).Φ ℓ₀).toSchwartz hτ).continuous.comp
      (continuous_id.sub continuous_const)
  have hu0 : u η₀ ≠ 0 := by
    simpa [hu, hη₀] using hζ₀
  -- the two explicit factors, as affine functions of the radial parameter
  have hnormsq : ∀ (x : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      ‖x + c • L‖ ^ 2 = ‖x‖ ^ 2 + 2 * c * (inner ℝ x L : ℝ) + c ^ 2 * N ^ 2 := by
    intro x c
    rw [← real_inner_self_eq_norm_sq, real_inner_add_add_self]
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hLnorm]
    ring
  have hshift : ∀ r : ℝ, (η₀ + r • L) - t • L = η₀ + (r - t) • L := by
    intro r
    rw [sub_smul]
    abel
  have hpair : ∀ r : ℝ,
      (inner ℝ L ((η₀ + r • L) - t • latticeToEuclidean (ℓ₀ + ℓ₀)) : ℝ)
        = (inner ℝ L (η₀ - t • latticeToEuclidean (ℓ₀ + ℓ₀)) : ℝ) + r * N ^ 2 := by
    intro r
    have hre : (η₀ + r • L) - t • latticeToEuclidean (ℓ₀ + ℓ₀)
        = (η₀ - t • latticeToEuclidean (ℓ₀ + ℓ₀)) + r • L := by abel
    rw [hre, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hLnorm]
  have hgap : ∀ r : ℝ,
      (1 + latticeNorm (ℓ₀ + ℓ₀) ^ 2 + ‖η₀ + r • L‖ ^ 2)
          - (1 + latticeNorm ℓ₀ ^ 2 + ‖(η₀ + r • L) - t • L‖ ^ 2)
        = (3 * N ^ 2 + 2 * t * (inner ℝ η₀ L : ℝ) - t ^ 2 * N ^ 2) + r * (2 * t * N ^ 2) := by
    intro r
    rw [hshift r, hnormsq η₀ r, hnormsq η₀ (r - t), latticeNorm_two_sq, ← hN]
    ring
  -- the perturbation
  have hslope : (2 * t * N ^ 2 ≠ 0)
      ∨ (3 * N ^ 2 + 2 * t * (inner ℝ η₀ L : ℝ) - t ^ 2 * N ^ 2 ≠ 0) := by
    have hpos : (0 : ℝ) < N ^ 2 := pow_pos hNpos 2
    rcases eq_or_ne t 0 with ht | ht
    · right
      have hval : 3 * N ^ 2 + 2 * t * (inner ℝ η₀ L : ℝ) - t ^ 2 * N ^ 2 = 3 * N ^ 2 := by
        rw [ht]; ring
      rw [hval]
      exact ne_of_gt (by linarith)
    · left
      exact mul_ne_zero (mul_ne_zero two_ne_zero ht) hpos.ne'
  have hqev : ∀ᶠ r : ℝ in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
      ((inner ℝ L ((η₀ + r • L) - t • latticeToEuclidean (ℓ₀ + ℓ₀)) : ℝ) : ℂ)
        * (((sobolevGevreyWeight (σ + 1) lam s (ℓ₀ + ℓ₀) (η₀ + r • L)
              - sobolevGevreyWeight (σ + 1) lam s ℓ₀ ((η₀ + r • L) - t • L) : ℝ)) : ℂ)
        ≠ 0 := by
    filter_upwards [eventually_affine_ne_zero
        (b := (inner ℝ L (η₀ - t • latticeToEuclidean (ℓ₀ + ℓ₀)) : ℝ)) (m := N ^ 2)
        (Or.inl (pow_pos hNpos 2).ne'),
      eventually_affine_ne_zero
        (b := 3 * N ^ 2 + 2 * t * (inner ℝ η₀ L : ℝ) - t ^ 2 * N ^ 2)
        (m := 2 * t * N ^ 2) hslope] with r h1 h2
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) (Complex.ofReal_ne_zero.mpr ?_)
    · rw [hpair r]
      exact h1
    · have hbr : mixedBracket (ℓ₀ + ℓ₀) (η₀ + r • L)
          ≠ mixedBracket ℓ₀ ((η₀ + r • L) - t • L) := by
        refine mixedBracket_ne_of_sq_ne ?_
        intro hcon
        exact h2 (by rw [← hgap r, hcon]; ring)
      exact sub_ne_zero.mpr (sobolevGevreyWeight_ne_of_mixedBracket_ne
        (σ := σ + 1) (lam := lam) (s := s) hσ hlam hs0 hbr)
  obtain ⟨η, hqη, huη⟩ :=
    exists_ne_zero_of_perturb (q := fun η : EuclideanSpace ℝ (Fin d) =>
      ((inner ℝ L (η - t • latticeToEuclidean (ℓ₀ + ℓ₀)) : ℝ) : ℂ)
        * (((sobolevGevreyWeight (σ + 1) lam s (ℓ₀ + ℓ₀) η
              - sobolevGevreyWeight (σ + 1) lam s ℓ₀ (η - t • L) : ℝ)) : ℂ))
      hucont hu0 L hqev
  exact ⟨η, Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hqη),
    sub_ne_zero.mp (Complex.ofReal_ne_zero.mp (right_ne_zero_of_mul hqη)), huη⟩

/-! ## The two symbols that must not be the identity -/

/-- **The Sobolev–Gevrey weight is `> 1` off the zero mode**, hence `B ≠ id` there.  At `k = 0`,
`η = 0` the weight is `e^{lam}`, which is `1` at `lam = 0`; the mode `ℓ₀ ≠ 0` is what makes the
statement uniform in `lam`.  Regime: `0 < σ + 1`, `0 ≤ lam`, `0 ≤ s`, `ℓ₀ ≠ 0`. -/
theorem one_lt_sobolevGevreyWeight {σ lam s : ℝ} (hσ : 0 < σ + 1) (hlam : 0 ≤ lam)
    (hs0 : 0 ≤ s) {ℓ₀ : Fin d → ℤ} (hℓ₀ : ℓ₀ ≠ 0) (η : EuclideanSpace ℝ (Fin d)) :
    1 < sobolevGevreyWeight (σ + 1) lam s ℓ₀ η := by
  have hb : 1 < mixedBracket ℓ₀ η := by
    rcases eq_or_lt_of_le (one_le_mixedBracket ℓ₀ η) with he | hlt
    · exfalso
      have hsq := mixedBracket_sq ℓ₀ η
      rw [← he] at hsq
      have hN : 0 < latticeNorm ℓ₀ := latticeNorm_pos hℓ₀
      nlinarith [sq_nonneg ‖η‖]
    · exact hlt
  have hmono := rpow_mul_exp_strictMono (σ := σ + 1) hσ hlam hs0 (le_refl (1 : ℝ)) hb
  simp only [Real.one_rpow, one_mul, mul_one] at hmono
  exact lt_of_le_of_lt (Real.one_le_exp hlam) hmono

/-- **The regularizer symbol is `< 1`**, hence `S_ε ≠ id`, at every mode and frequency — and this
is exactly where `ε ≠ 0` is spent: at `ε = 0` the symbol is identically `1`. -/
theorem sepsSymbol_ne_one {ε : ℝ} (hε : ε ≠ 0) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) : sepsSymbol ε k η ≠ 1 := by
  have hε2 : 0 < ε ^ 2 := lt_of_le_of_ne (sq_nonneg ε) (Ne.symm (pow_ne_zero 2 hε))
  have hb : 0 < mixedBracket k η ^ 2 := pow_pos (mixedBracket_pos k η) 2
  have hneg : -(ε ^ 2) * mixedBracket k η ^ 2 < 0 := by nlinarith
  have hlt : sepsSymbol ε k η < 1 := by
    rw [sepsSymbol_def, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hneg
  exact ne_of_lt hlt

/-! ## The two halves of the commutator, in closed form at the isolated mode -/

/-- `B L w_α` at the mode `2ℓ₀`: the weight is evaluated at `(2ℓ₀, η)` — *after* the transport. -/
theorem toSchwartz_witBLw {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2)
    (ε σ lam t : ℝ) {ℓ₀ : Fin d → ℤ} (hℓ₀ : ℓ₀ ≠ 0) (α : Fin d → ℕ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ((witBLw hτ hs0 hs2 ε σ lam t ℓ₀ α).Φ (ℓ₀ + ℓ₀)).toSchwartz
        (half_pos (half_pos hτ)) η
      = ((sobolevGevreyWeight (σ + 1) lam s (ℓ₀ + ℓ₀) η : ℝ) : ℂ)
          * (((inner ℝ (latticeToEuclidean ℓ₀)
                (η - t • latticeToEuclidean (ℓ₀ + ℓ₀)) : ℝ) : ℂ)
              * ((witWw τ ε ℓ₀ α).Φ ℓ₀).toSchwartz hτ (η - t • latticeToEuclidean ℓ₀)) := by
  rw [witBLw, Packet.weight_Φ, GaussProfile.weight_toSchwartz_apply, witLw,
    Packet.toSchwartz_transport_isolated hτ _ t (ne_neg_self_of_ne_zero hℓ₀)
      (show (ℓ₀ + ℓ₀) - -ℓ₀ ∉ (witWw τ ε ℓ₀ α).S from three_notMem_witS hℓ₀),
    add_sub_cancel_right]

/-- `L B w_α` at the mode `2ℓ₀`: the weight is evaluated at `(ℓ₀, η − tℓ₀)` — *before* the
transport.  The two descent scalars cancel, which is what `descendScalarC_mul_upliftScalarC`
records. -/
theorem toSchwartz_witLBW {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2)
    (ε σ lam t : ℝ) {ℓ₀ : Fin d → ℤ} (hℓ₀ : ℓ₀ ≠ 0) (α : Fin d → ℕ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ((witLBW hτ hs0 hs2 ε σ lam t ℓ₀ α).Φ (ℓ₀ + ℓ₀)).toSchwartz
        (half_pos (half_pos hτ)) η
      = ((sobolevGevreyWeight (σ + 1) lam s ℓ₀ (η - t • latticeToEuclidean ℓ₀) : ℝ) : ℂ)
          * (((inner ℝ (latticeToEuclidean ℓ₀)
                (η - t • latticeToEuclidean (ℓ₀ + ℓ₀)) : ℝ) : ℂ)
              * ((witWw τ ε ℓ₀ α).Φ ℓ₀).toSchwartz hτ (η - t • latticeToEuclidean ℓ₀)) := by
  rw [witLBW, Packet.constMul_Φ, GaussProfile.constMul_toSchwartz_apply,
    Packet.toSchwartz_transport_isolated (half_pos hτ) _ t (ne_neg_self_of_ne_zero hℓ₀)
      (show (ℓ₀ + ℓ₀) - -ℓ₀ ∉ (witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ α).S from
        three_notMem_witS hℓ₀),
    add_sub_cancel_right, witUliftPacket, Packet.constMul_Φ,
    GaussProfile.constMul_toSchwartz_apply, witBW, Packet.weight_Φ,
    GaussProfile.weight_toSchwartz_apply]
  have hsc : descendScalarC d * upliftScalarC d = 1 := descendScalarC_mul_upliftScalarC d
  linear_combination
    (((inner ℝ (latticeToEuclidean ℓ₀) (η - t • latticeToEuclidean (ℓ₀ + ℓ₀)) : ℝ) : ℂ)
        * ((sobolevGevreyWeight (σ + 1) lam s ℓ₀ (η - t • latticeToEuclidean ℓ₀) : ℝ) : ℂ)
        * ((witWw τ ε ℓ₀ α).Φ ℓ₀).toSchwartz hτ (η - t • latticeToEuclidean ℓ₀)) * hsc

/-! ## The nondegeneracy of the datum's objects -/

/-- `f_ε(t) ≠ 0`. -/
theorem witBase_elt_ne_zero {τ : ℝ} (hτ : 0 < τ) (ℓ₀ : Fin d → ℤ) :
    (witBase τ ℓ₀).elt hτ ≠ 0 :=
  Packet.elt_ne_zero_of_toSchwartz hτ _ 0
    (toSchwartz_witBase_ne_zero hτ ℓ₀ 0 (zero_mem_witS ℓ₀) 0)

/-- `g = S_ε f_ε(t) ≠ 0`. -/
theorem witG_elt_ne_zero {τ : ℝ} (hτ : 0 < τ) (ε : ℝ) (ℓ₀ : Fin d → ℤ) :
    (witG τ ε ℓ₀).elt hτ ≠ 0 :=
  Packet.elt_ne_zero_of_toSchwartz hτ _ 0 (toSchwartz_witG_ne_zero hτ ε ℓ₀ 0 (zero_mem_witS ℓ₀) 0)

/-- `L g ≠ 0`: the transport does not annihilate the regularized profile. -/
theorem witLg_elt_ne_zero {τ : ℝ} (hτ : 0 < τ) (ε t : ℝ) {ℓ₀ : Fin d → ℤ} (hℓ₀ : ℓ₀ ≠ 0) :
    (witLg hτ ε t ℓ₀).elt (half_pos hτ) ≠ 0 :=
  Packet.elt_ne_zero_of_toSchwartz (half_pos hτ) _ (ℓ₀ + ℓ₀)
    (toSchwartz_witLg_ne_zero hτ ε t hℓ₀)

/-- `S_ε L g ≠ L g`: the regularizer acts nontrivially.  **`ε ≠ 0` is necessary** — at `ε = 0` the
symbol is `1` and the two objects coincide. -/
theorem witSepsLg_elt_ne_witLg_elt {τ : ℝ} (hτ : 0 < τ) {ε : ℝ} (hε : ε ≠ 0) (t : ℝ)
    {ℓ₀ : Fin d → ℤ} (hℓ₀ : ℓ₀ ≠ 0) :
    (witSepsLg hτ ε t ℓ₀).elt (half_pos hτ) ≠ (witLg hτ ε t ℓ₀).elt (half_pos hτ) := by
  refine Packet.elt_ne_elt (half_pos hτ) (half_pos hτ) _ _ (ℓ₀ + ℓ₀)
    (η := etaStar t ℓ₀) ?_
  rw [witSepsLg, Packet.mulSymbol_Φ, GaussProfile.mulTemperate_toSchwartz_apply,
    witSepsSym_apply]
  intro hcon
  have hone : ((sepsSymbol ε (ℓ₀ + ℓ₀) (etaStar t ℓ₀) : ℝ) : ℂ) = 1 :=
    mul_right_cancel₀ (toSchwartz_witLg_ne_zero hτ ε t hℓ₀) (by rw [hcon, one_mul])
  exact sepsSymbol_ne_one hε (ℓ₀ + ℓ₀) (etaStar t ℓ₀) (Complex.ofReal_eq_one.mp hone)

/-- `B w_α ≠ 0`. -/
theorem witBW_elt_ne_zero {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2)
    (ε σ lam : ℝ) (ℓ₀ : Fin d → ℤ) (α : Fin d → ℕ) :
    (witBW hτ hs0 hs2 ε σ lam ℓ₀ α).elt (half_pos hτ) ≠ 0 := by
  obtain ⟨η, hη⟩ := exists_toSchwartz_witWw_ne_zero hτ ε ℓ₀ ℓ₀ (self_mem_witS ℓ₀) α
  refine Packet.elt_ne_zero_of_toSchwartz (half_pos hτ) _ ℓ₀ (η := η) ?_
  rw [witBW, Packet.weight_Φ, GaussProfile.weight_toSchwartz_apply]
  exact mul_ne_zero (by
    simpa using (sobolevGevreyWeight_pos (σ + 1) lam s ℓ₀ η).ne') hη

/-- **`B w_α ≠ w_α`: the Sobolev–Gevrey weight is not the identity.**  Read at the mode `ℓ₀ ≠ 0`,
where the weight exceeds `1` for every `lam ≥ 0` — so the clause is uniform in the Gevrey
radius. -/
theorem witBW_elt_ne_witWw_elt {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2)
    (ε : ℝ) {σ lam : ℝ} (hσ : 0 < σ + 1) (hlam : 0 ≤ lam) {ℓ₀ : Fin d → ℤ} (hℓ₀ : ℓ₀ ≠ 0)
    (α : Fin d → ℕ) :
    (witBW hτ hs0 hs2 ε σ lam ℓ₀ α).elt (half_pos hτ) ≠ (witWw τ ε ℓ₀ α).elt hτ := by
  obtain ⟨η, hη⟩ := exists_toSchwartz_witWw_ne_zero hτ ε ℓ₀ ℓ₀ (self_mem_witS ℓ₀) α
  refine Packet.elt_ne_elt (half_pos hτ) hτ _ _ ℓ₀ (η := η) ?_
  rw [witBW, Packet.weight_Φ, GaussProfile.weight_toSchwartz_apply]
  intro hcon
  have hone : ((sobolevGevreyWeight (σ + 1) lam s ℓ₀ η : ℝ) : ℂ) = 1 :=
    mul_right_cancel₀ hη (by rw [hcon, one_mul])
  have := one_lt_sobolevGevreyWeight (σ := σ) hσ hlam hs0 hℓ₀ η
  rw [Complex.ofReal_eq_one.mp hone] at this
  exact lt_irrefl 1 this

/-- `B(v^α S_ε L g) ≠ 0` — the second slot of `𝒯_α`. -/
theorem witBvaSepsLg_elt_ne_zero {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2)
    (ε σ lam t : ℝ) {ℓ₀ : Fin d → ℤ} (hℓ₀ : ℓ₀ ≠ 0) (α : Fin d → ℕ) :
    (witBvaSepsLg hτ hs0 hs2 ε σ lam t ℓ₀ α).elt (half_pos (half_pos hτ)) ≠ 0 := by
  have h1 := toSchwartz_witLg_ne_zero hτ ε t hℓ₀
  have h2 : ((witSepsLg hτ ε t ℓ₀).Φ (ℓ₀ + ℓ₀)).toSchwartz (half_pos hτ)
      (etaStar t ℓ₀) ≠ 0 := by
    rw [witSepsLg, Packet.mulSymbol_Φ, GaussProfile.mulTemperate_toSchwartz_apply,
      witSepsSym_apply]
    exact mul_ne_zero (by
      simpa using (sepsSymbol_pos ε (ℓ₀ + ℓ₀) (etaStar t ℓ₀)).ne') h1
  have h3 : ((witVaSepsLg hτ ε t ℓ₀ α).Φ (ℓ₀ + ℓ₀)).toVel (half_pos hτ) ≠ 0 := by
    rw [witVaSepsLg, Packet.velMul_Φ]
    exact GaussProfile.toVel_monomialMul_ne_zero (half_pos hτ) α
      (GaussProfile.toVel_ne_zero_of_toSchwartz_apply (half_pos hτ) _ h2)
  obtain ⟨η, hη⟩ := GaussProfile.exists_toSchwartz_ne_zero (half_pos hτ) _ h3
  refine Packet.elt_ne_zero_of_toSchwartz (half_pos (half_pos hτ)) _ (ℓ₀ + ℓ₀) (η := η) ?_
  rw [witBvaSepsLg, Packet.weight_Φ, GaussProfile.weight_toSchwartz_apply]
  exact mul_ne_zero (by
    simpa using (sobolevGevreyWeight_pos (σ + 1) lam s (ℓ₀ + ℓ₀) η).ne') hη

/-- `L B w_α ≠ 0`. -/
theorem witLBW_elt_ne_zero {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2)
    (ε : ℝ) {σ lam : ℝ} (hσ : 0 < σ + 1) (hlam : 0 ≤ lam) (t : ℝ) {ℓ₀ : Fin d → ℤ}
    (hℓ₀ : ℓ₀ ≠ 0) (α : Fin d → ℕ) :
    (witLBW hτ hs0 hs2 ε σ lam t ℓ₀ α).elt (half_pos (half_pos hτ)) ≠ 0 := by
  obtain ⟨η, hpair, _, hprof⟩ :=
    exists_nondegenerate_frequency hτ ε (σ := σ) (lam := lam) (s := s) hσ hlam hs0 t hℓ₀ α
  refine Packet.elt_ne_zero_of_toSchwartz (half_pos (half_pos hτ)) _ (ℓ₀ + ℓ₀) (η := η) ?_
  rw [toSchwartz_witLBW hτ hs0 hs2 ε σ lam t hℓ₀ α η]
  exact mul_ne_zero
    (by simpa using
      (sobolevGevreyWeight_pos (σ + 1) lam s ℓ₀ (η - t • latticeToEuclidean ℓ₀)).ne')
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hpair) hprof)

/-- **`B L w_α ≠ L B w_α`.**

The clause that answers the reason a `lam = 0` witness would have been declined: the commutator
`[B, L] w_α` of `eq:P08-decomp` is **not** structurally forced to zero at this datum.  Both sides
carry the same pairing factor and the same profile factor at the mode `2ℓ₀`; they differ only in
where the weight is read, and `exists_nondegenerate_frequency` produces a frequency at which those
two readings disagree.

Regime: `0 ≤ s < 2`, `0 < τ`, `ℓ₀ ≠ 0`, `0 < σ + 1`, `0 ≤ lam`, **arbitrary real `t`**. -/
theorem witBLw_elt_ne_witLBW_elt {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2)
    (ε : ℝ) {σ lam : ℝ} (hσ : 0 < σ + 1) (hlam : 0 ≤ lam) (t : ℝ) {ℓ₀ : Fin d → ℤ}
    (hℓ₀ : ℓ₀ ≠ 0) (α : Fin d → ℕ) :
    (witBLw hτ hs0 hs2 ε σ lam t ℓ₀ α).elt (half_pos (half_pos hτ))
      ≠ (witLBW hτ hs0 hs2 ε σ lam t ℓ₀ α).elt (half_pos (half_pos hτ)) := by
  obtain ⟨η, hpair, hWne, hprof⟩ :=
    exists_nondegenerate_frequency hτ ε (σ := σ) (lam := lam) (s := s) hσ hlam hs0 t hℓ₀ α
  refine Packet.elt_ne_elt (half_pos (half_pos hτ)) (half_pos (half_pos hτ)) _ _ (ℓ₀ + ℓ₀)
    (η := η) ?_
  rw [toSchwartz_witBLw hτ hs0 hs2 ε σ lam t hℓ₀ α η,
    toSchwartz_witLBW hτ hs0 hs2 ε σ lam t hℓ₀ α η]
  intro hcon
  have hK : ((inner ℝ (latticeToEuclidean ℓ₀)
      (η - t • latticeToEuclidean (ℓ₀ + ℓ₀)) : ℝ) : ℂ)
      * ((witWw τ ε ℓ₀ α).Φ ℓ₀).toSchwartz hτ (η - t • latticeToEuclidean ℓ₀) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hpair) hprof
  exact hWne (Complex.ofReal_inj.mp (mul_right_cancel₀ hK hcon))

/-- **`𝒱` has content**: some component of `B(𝓕_{ε,j} w_{α−e_j})` is nonzero.  The component is
any `j` with `ℓ₀_j ≠ 0`, which exists exactly because `ℓ₀ ≠ 0`. -/
theorem exists_witBFw_elt_ne_zero {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2)
    (ε σ lam t : ℝ) {ℓ₀ : Fin d → ℤ} (hℓ₀ : ℓ₀ ≠ 0) (α : Fin d → ℕ) :
    ∃ j : Fin d,
      (witBFw hτ hs0 hs2 ε σ lam t ℓ₀ α j).elt (half_pos (half_pos hτ)) ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, ℓ₀ j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hℓ₀ (funext hc)
  refine ⟨j, ?_⟩
  obtain ⟨ζ, hζ⟩ :=
    exists_toSchwartz_witWw_ne_zero hτ ε ℓ₀ ℓ₀ (self_mem_witS ℓ₀) (α - Pi.single j 1)
  refine Packet.elt_ne_zero_of_toSchwartz (half_pos (half_pos hτ)) _ (ℓ₀ + ℓ₀)
    (η := ζ + t • latticeToEuclidean ℓ₀) ?_
  rw [witBFw, Packet.weight_Φ, GaussProfile.weight_toSchwartz_apply, witFw,
    Packet.toSchwartz_fieldMul_isolated hτ _ t (ne_neg_self_of_ne_zero hℓ₀) j
      (show (ℓ₀ + ℓ₀) - -ℓ₀ ∉ (witWw τ ε ℓ₀ (α - Pi.single j 1)).S from
        three_notMem_witS hℓ₀),
    add_sub_cancel_right, add_sub_cancel_right]
  refine mul_ne_zero (by
    simpa using (sobolevGevreyWeight_pos (σ + 1) lam s (ℓ₀ + ℓ₀)
      (ζ + t • latticeToEuclidean ℓ₀)).ne') ?_
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Int.cast_ne_zero.mpr hj)) hζ

end LandauDamping.Nonlinear.Witness

end
