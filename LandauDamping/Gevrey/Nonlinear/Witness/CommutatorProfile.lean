import LandauDamping.Gevrey.Nonlinear.Witness

/-!
# P08 Stage C — the witness commutator profile at `α = 0`, and `𝒞₀ = 0` at `t = 0`

`Witness/Pairing.lean` turned `calC` at packet arguments into a finite sum of frequency integrals.
This module computes the three profiles that sum names, **at the velocity multi-index `α = 0`**, and
reads off the first thing the project can say about the size of `𝒞₀`.

## Why `α = 0`

At `α = 0` the velocity monomial is absent (`GaussProfile.monomialMul_zero`), so the witness profile
`w_0 = S_ε f_ε(t)` has the shape

`ψ_k(η) = e^{-ε²(1+|k|²)}·e^{-(τ+ε²)‖η‖²}` on `witS ℓ₀`, and `0` off it,

i.e. **the mode dependence is a positive scalar and nothing else**, and the frequency dependence is
a single real, positive, even Gaussian.  That is what `witProfile` records.  Every quantity in this
module is therefore *real*; `calCIntegrand` is a real-valued `def` and `calCIntegrand_eq` is the
statement that the complex integrand of `Witness/Pairing.lean` is its coercion.

At general `α` the profile acquires a Hermite polynomial in `η` and the parity argument below has to
be redone; that is one of the clauses of the register entry `MATH-P08-calC-general-parameters`.

## The general-mode forms of two landed lemmas

`toSchwartz_witBLw` and `toSchwartz_witLBW` (`Witness/Nondegeneracy.lean`) compute the two halves of
the commutator **at the single mode `2ℓ₀`**, where the `e = −ℓ₀` summand of the transport is
annihilated because `3ℓ₀ ∉ witS ℓ₀`.  `toSchwartz_witBLw_zero` and `toSchwartz_witLBW_zero` here are
the same computation with that isolation hypothesis **dropped**: both summands of `witT ℓ₀` survive,
which is what a sum over all five modes of `witS ℓ₀` needs.

## The `t = 0` theorem, and what it is not

`calC_witness_eq_zero_of_t_eq_zero` proves `𝒞₀ = 0` at `t = 0`, at **every** `d` and every
`ε, σ, lam, s, τ > 0, ℓ₀`.  The mechanism is parity: at `t = 0` all the frequency shifts vanish, the
weight and the profile are even in `η`, and the field pairing `⟪e, η⟫` is odd, so each of the five
mode integrands is odd and each integral vanishes.

⚠️ **This is a structural fact about *this* datum, and it is not progress on `MATH-P08-t0`.**
`prop:P08-t0-failure` needs `|𝒞₀|` to be **large** at `t = 0`; this theorem says `𝒞₀` is exactly
**zero** there, so `witnessMainData` is provably *not* a witness for that proposition.  The paper's
own `t = 0` counterexample uses a datum concentrated at one large frequency — deliberately *not*
even in `η` — which is precisely the hypothesis this datum fails.

What the theorem does settle is the shape of any true statement about `𝒞₀ ≠ 0`: it must carry
`t ≠ 0`.

## Regime

Every `d`, every `τ > 0`, every `ε`, `σ`, `lam`, `t`, `ℓ₀`, and `0 ≤ s < 2`.  The velocity index is
fixed at `0` from `toSchwartz_witWw_zero` onwards.
-/

open MeasureTheory CylinderFourier
open scoped ComplexConjugate CylinderFourier SchwartzMap

namespace LandauDamping.Nonlinear.Witness

noncomputable section

variable {d : ℕ}

/-! ## The witness profile at `α = 0` -/

/-- **The witness profile at `α = 0`**, as a real function of the mode and the frequency:

`ψ_k(η) = e^{-ε²(1+|k|²)}·e^{-(τ+ε²)‖η‖²}`.

The first factor is the regularizer `σ_ε` evaluated through `mixedBracket_sq`; the second is the
base Gaussian tightened by `ε²`.  Real, positive, and even in `η`. -/
def witProfile (ε τ : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2)) * Real.exp (-(τ + ε ^ 2) * ‖η‖ ^ 2)

theorem witProfile_pos (ε τ : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    0 < witProfile ε τ k η := by
  rw [witProfile]; positivity

/-- The profile is **even in the frequency** — the parity that makes `𝒞₀` vanish at `t = 0`. -/
theorem witProfile_neg_eta (ε τ : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    witProfile ε τ k (-η) = witProfile ε τ k η := by
  rw [witProfile, witProfile, norm_neg]

/-! ## The profile as the packet's coefficient -/

/-- **`w_0`'s coefficient at a mode of `witS ℓ₀`.** -/
theorem toSchwartz_witWw_zero {τ : ℝ} (hτ : 0 < τ) (ε : ℝ) (ℓ₀ k : Fin d → ℤ)
    (hk : k ∈ witS ℓ₀) (η : EuclideanSpace ℝ (Fin d)) :
    ((witWw τ ε ℓ₀ 0).Φ k).toSchwartz hτ η = ((witProfile ε τ k η : ℝ) : ℂ) := by
  have hzero : (0 : Fin d → ℕ) = fun _ => 0 := rfl
  have hreal : FieldTrace.sepsSymbol ε k η * Real.exp (-τ * ‖η‖ ^ 2) = witProfile ε τ k η := by
    rw [FieldTrace.sepsSymbol_def, mixedBracket_sq, witProfile, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [witWw, Packet.velMul_Φ, hzero, GaussProfile.monomialMul_zero,
    GaussProfile.constMul_toSchwartz_apply, one_mul, witG, Packet.mulSymbol_Φ,
    GaussProfile.mulTemperate_toSchwartz_apply, toSchwartz_witBase hτ ℓ₀ k hk η,
    witSepsSym_apply, ← Complex.ofReal_mul, hreal]

/-- Off `witS ℓ₀` the coefficient is `0`. -/
theorem toSchwartz_witWw_zero_of_notMem {τ : ℝ} (hτ : 0 < τ) (ε : ℝ) {ℓ₀ k : Fin d → ℤ}
    (hk : k ∉ witS ℓ₀) (η : EuclideanSpace ℝ (Fin d)) :
    ((witWw τ ε ℓ₀ 0).Φ k).toSchwartz hτ η = 0 := by
  rw [Packet.toSchwartz_eq_zero hτ (witWw τ ε ℓ₀ 0) hk, SchwartzMap.zero_apply]

/-- **The profile extended by `0` off the mode set.**  Every statement below is unconditional in the
mode, which is what a `Finset` sum over `witS ℓ₀` with shifted arguments `k − e` needs: the shifted
mode may leave the set. -/
def witProfileOn (ε τ : ℝ) (ℓ₀ m : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if m ∈ witS ℓ₀ then witProfile ε τ m η else 0

theorem witProfileOn_neg_eta (ε τ : ℝ) (ℓ₀ m : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    witProfileOn ε τ ℓ₀ m (-η) = witProfileOn ε τ ℓ₀ m η := by
  rw [witProfileOn, witProfileOn, witProfile_neg_eta]

/-- **`w_0`'s coefficient, unconditionally in the mode.** -/
theorem toSchwartz_witWw_zero_eq {τ : ℝ} (hτ : 0 < τ) (ε : ℝ) (ℓ₀ m : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ((witWw τ ε ℓ₀ 0).Φ m).toSchwartz hτ η = ((witProfileOn ε τ ℓ₀ m η : ℝ) : ℂ) := by
  classical
  rw [witProfileOn]
  by_cases hm : m ∈ witS ℓ₀
  · rw [if_pos hm, toSchwartz_witWw_zero hτ ε ℓ₀ m hm η]
  · rw [if_neg hm, toSchwartz_witWw_zero_of_notMem hτ ε hm η, Complex.ofReal_zero]

/-! ## The three objects `calC` pairs -/

/-- **`B w_0` at every mode**: the weight times the profile. -/
theorem toSchwartz_witBW_zero {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2)
    (ε σ lam : ℝ) (ℓ₀ k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    ((witBW hτ hs0 hs2 ε σ lam ℓ₀ 0).Φ k).toSchwartz (half_pos hτ) η
      = ((sobolevGevreyWeight (σ + 1) lam s k η * witProfileOn ε τ ℓ₀ k η : ℝ) : ℂ) := by
  rw [witBW, Packet.weight_Φ, GaussProfile.weight_toSchwartz_apply,
    toSchwartz_witWw_zero_eq hτ ε ℓ₀ k η, Complex.ofReal_mul]

/-- **`B L w_0` at every mode** — the weight is evaluated *after* the transport, at `(k, η)`.

This is the general-mode form of the landed `toSchwartz_witBLw`, which is its `k = 2ℓ₀` case: the
isolation hypothesis `3ℓ₀ ∉ witS ℓ₀` is dropped and both summands of `witT ℓ₀` survive. -/
theorem toSchwartz_witBLw_zero {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2)
    (ε σ lam t : ℝ) (ℓ₀ k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    ((witBLw hτ hs0 hs2 ε σ lam t ℓ₀ 0).Φ k).toSchwartz (half_pos (half_pos hτ)) η
      = ((sobolevGevreyWeight (σ + 1) lam s k η
            * ∑ e ∈ Packet.witT ℓ₀,
                (inner ℝ (latticeToEuclidean e)
                    (η - t • latticeToEuclidean k) : ℝ)
                  * witProfileOn ε τ ℓ₀ (k - e) (η - t • latticeToEuclidean e) : ℝ) : ℂ) := by
  rw [witBLw, Packet.weight_Φ, GaussProfile.weight_toSchwartz_apply, witLw,
    Packet.toSchwartz_transport hτ (witWw τ ε ℓ₀ 0) t ℓ₀ k η, Complex.ofReal_mul,
    Complex.ofReal_sum]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  rw [toSchwartz_witWw_zero_eq hτ ε ℓ₀ (k - e) (η - t • latticeToEuclidean e),
    Complex.ofReal_mul]

/-- **`L B w_0` at every mode** — the weight is evaluated *before* the transport, at
`(k − e, η − te)`.  The two descent scalars cancel (`descendScalarC_mul_upliftScalarC`).

General-mode form of the landed `toSchwartz_witLBW`. -/
theorem toSchwartz_witLBW_zero {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2)
    (ε σ lam t : ℝ) (ℓ₀ k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    ((witLBW hτ hs0 hs2 ε σ lam t ℓ₀ 0).Φ k).toSchwartz (half_pos (half_pos hτ)) η
      = ((∑ e ∈ Packet.witT ℓ₀,
              (inner ℝ (latticeToEuclidean e) (η - t • latticeToEuclidean k) : ℝ)
                * sobolevGevreyWeight (σ + 1) lam s (k - e) (η - t • latticeToEuclidean e)
                * witProfileOn ε τ ℓ₀ (k - e) (η - t • latticeToEuclidean e) : ℝ) : ℂ) := by
  have hsc : descendScalarC d * upliftScalarC d = 1 := descendScalarC_mul_upliftScalarC d
  rw [witLBW, Packet.constMul_Φ, GaussProfile.constMul_toSchwartz_apply,
    Packet.toSchwartz_transport (half_pos hτ) (witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ 0) t ℓ₀ k η]
  have hterm : ∀ e ∈ Packet.witT ℓ₀,
      ((inner ℝ (latticeToEuclidean e) (η - t • latticeToEuclidean k) : ℝ) : ℂ)
          * ((witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ 0).Φ (k - e)).toSchwartz (half_pos hτ)
              (η - t • latticeToEuclidean e)
        = upliftScalarC d
            * (((inner ℝ (latticeToEuclidean e) (η - t • latticeToEuclidean k) : ℝ)
                  * sobolevGevreyWeight (σ + 1) lam s (k - e) (η - t • latticeToEuclidean e)
                  * witProfileOn ε τ ℓ₀ (k - e) (η - t • latticeToEuclidean e) : ℝ) : ℂ) := by
    intro e _
    rw [witUliftPacket, Packet.constMul_Φ, GaussProfile.constMul_toSchwartz_apply,
      toSchwartz_witBW_zero hτ hs0 hs2 ε σ lam ℓ₀ (k - e) (η - t • latticeToEuclidean e)]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Complex.ofReal_sum, ← mul_assoc, hsc,
    one_mul]

/-! ## The real integrand -/

/-- **`conj(A_k)·Δ_k` of `eq:P08-Cdef` at `α = 0`, as a real function.**

`A_k = W(k,η)·ψ_k(η)` is `B w_0`'s coefficient and
`Δ_k = ∑_{e ∈ {±ℓ₀}} ⟪e, η − tk⟫·[W(k,η) − W(k−e, η−te)]·ψ_{k−e}(η−te)` is the commutator's.  The
weight *difference* is the whole content: it is what vanishes when `B` commutes with the
transport. -/
def calCIntegrand (ε σ lam s τ t : ℝ) (ℓ₀ k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sobolevGevreyWeight (σ + 1) lam s k η * witProfileOn ε τ ℓ₀ k η
    * ∑ e ∈ Packet.witT ℓ₀,
        (inner ℝ (latticeToEuclidean e) (η - t • latticeToEuclidean k) : ℝ)
          * (sobolevGevreyWeight (σ + 1) lam s k η
              - sobolevGevreyWeight (σ + 1) lam s (k - e) (η - t • latticeToEuclidean e))
          * witProfileOn ε τ ℓ₀ (k - e) (η - t • latticeToEuclidean e)

/-- **The complex integrand of `Packet.calC_eq_sum_integral` is real at `α = 0`.** -/
theorem calCIntegrand_eq {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2)
    (ε σ lam t : ℝ) (ℓ₀ k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    conj (((witBW hτ hs0 hs2 ε σ lam ℓ₀ 0).Φ k).toSchwartz (half_pos hτ) η)
        * (((witBLw hτ hs0 hs2 ε σ lam t ℓ₀ 0).Φ k).toSchwartz (half_pos (half_pos hτ)) η
            - ((witLBW hτ hs0 hs2 ε σ lam t ℓ₀ 0).Φ k).toSchwartz
                (half_pos (half_pos hτ)) η)
      = ((calCIntegrand ε σ lam s τ t ℓ₀ k η : ℝ) : ℂ) := by
  rw [toSchwartz_witBW_zero hτ hs0 hs2 ε σ lam ℓ₀ k η,
    toSchwartz_witBLw_zero hτ hs0 hs2 ε σ lam t ℓ₀ k η,
    toSchwartz_witLBW_zero hτ hs0 hs2 ε σ lam t ℓ₀ k η, Complex.conj_ofReal,
    ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  refine congrArg _ ?_
  rw [calCIntegrand]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

/-! ## `eq:P08-Cdef` at the witness -/

/-- `B w_γ`'s mode set is the profile's, `witS ℓ₀` — every closure constructor in the chain
preserves it. -/
@[simp] theorem witBW_S {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2)
    (ε σ lam : ℝ) (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) :
    (witBW hτ hs0 hs2 ε σ lam ℓ₀ γ).S = witS ℓ₀ := rfl

/-- **`eq:P08-Cdef` at `witnessMainData`, `α = 0`**: the commutator pairing is a five-term sum of
real frequency integrals.

`(2π)^d·𝒞₀ = ∑_{k ∈ witS ℓ₀} ∫_{ℝ^d} calCIntegrand(k, η) dη`

Regime: every `d > 0`, every `m`, every `τ > 0`, every `ε`, `σ`, `lam`, `t`, `ℓ₀`, `0 ≤ s < 2`. -/
theorem calC_witness_eq_sum_integral (d m : ℕ) {ε σ lam s t τ : ℝ} (hd : 0 < d) (hτ : 0 < τ)
    (hs0 : 0 ≤ s) (hs2 : s < 2) (ℓ₀ : Fin d → ℤ) :
    letI D : MainData d m ε σ lam s t := witnessMainData d m hd hτ hs0 hs2 ℓ₀
    ((((2 * Real.pi) ^ d : ℝ)) : ℂ) * calC (D.BW 0) (D.BLw 0) (D.LBW 0)
      = ((∑ k ∈ witS ℓ₀, ∫ η : EuclideanSpace ℝ (Fin d),
            calCIntegrand ε σ lam s τ t ℓ₀ k η : ℝ) : ℂ) := by
  classical
  change ((((2 * Real.pi) ^ d : ℝ)) : ℂ)
        * calC ((witBW hτ hs0 hs2 ε σ lam ℓ₀ 0).elt (half_pos hτ))
            ((witBLw hτ hs0 hs2 ε σ lam t ℓ₀ 0).elt (half_pos (half_pos hτ)))
            ((witLBW hτ hs0 hs2 ε σ lam t ℓ₀ 0).elt (half_pos (half_pos hτ)))
      = ((∑ k ∈ witS ℓ₀, ∫ η : EuclideanSpace ℝ (Fin d),
            calCIntegrand ε σ lam s τ t ℓ₀ k η : ℝ) : ℂ)
  rw [Packet.calC_eq_sum_integral (half_pos hτ) (half_pos (half_pos hτ))
      (half_pos (half_pos hτ)) (witBW hτ hs0 hs2 ε σ lam ℓ₀ 0)
      (witBLw hτ hs0 hs2 ε σ lam t ℓ₀ 0) (witLBW hτ hs0 hs2 ε σ lam t ℓ₀ 0),
    witBW_S, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_congr_ae (Filter.Eventually.of_forall fun η =>
    calCIntegrand_eq hτ hs0 hs2 ε σ lam t ℓ₀ k η)]
  exact integral_ofReal

/-! ## The `t = 0` theorem -/

/-- The mixed bracket is even in the frequency alone (the landed `mixedBracket_neg` flips both
arguments; item 15 needs only the frequency). -/
theorem mixedBracket_neg_eta {n : ℕ} (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    mixedBracket k (-η) = mixedBracket k η := by
  rw [mixedBracket, mixedBracket, norm_neg]

/-- The Sobolev–Gevrey weight is even in the frequency alone. -/
theorem sobolevGevreyWeight_neg_eta {n : ℕ} (σ lam s : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) :
    sobolevGevreyWeight (d := d) (n := n) σ lam s k (-η) = sobolevGevreyWeight σ lam s k η := by
  simp only [sobolevGevreyWeight, mixedBracket_neg_eta]

/-- **At `t = 0` the integrand is odd in the frequency.**  Every factor is even except the field
pairing `⟪e, η⟫`, which supplies the single sign. -/
theorem calCIntegrand_neg_of_t_eq_zero {ε σ lam s τ : ℝ} (ℓ₀ k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    calCIntegrand ε σ lam s τ 0 ℓ₀ k (-η) = -calCIntegrand ε σ lam s τ 0 ℓ₀ k η := by
  simp only [calCIntegrand, zero_smul, sub_zero, sobolevGevreyWeight_neg_eta,
    witProfileOn_neg_eta, inner_neg_right, neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- **`𝒞₀ = 0` at `t = 0`, at every `d` and every other parameter.**

The five mode integrands are odd (`calCIntegrand_neg_of_t_eq_zero`), so each integral vanishes and
the sum with it.

⚠️ **Not progress on `MATH-P08-t0`.**  `prop:P08-t0-failure` needs `|𝒞₀|` *large* at `t = 0`; this
says it is `0`, so this datum is provably not a witness for that proposition.  What it does settle
is that `MATH-P08-witness-calC-nonzero` **as stated** — `𝒞_α ≠ 0` with no restriction on `t` — is
**false** for this datum, not merely unproved.

Regime: every `d > 0`, every `m`, every `τ > 0`, every `ε`, `σ`, `lam`, `ℓ₀`, `0 ≤ s < 2`. -/
theorem calC_witness_eq_zero_of_t_eq_zero (d m : ℕ) {ε σ lam s τ : ℝ} (hd : 0 < d) (hτ : 0 < τ)
    (hs0 : 0 ≤ s) (hs2 : s < 2) (ℓ₀ : Fin d → ℤ) :
    letI D : MainData d m ε σ lam s 0 := witnessMainData d m hd hτ hs0 hs2 ℓ₀
    calC (D.BW 0) (D.BLw 0) (D.LBW 0) = 0 := by
  classical
  change calC ((witBW hτ hs0 hs2 ε σ lam ℓ₀ 0).elt (half_pos hτ))
      ((witBLw hτ hs0 hs2 ε σ lam 0 ℓ₀ 0).elt (half_pos (half_pos hτ)))
      ((witLBW hτ hs0 hs2 ε σ lam 0 ℓ₀ 0).elt (half_pos (half_pos hτ))) = 0
  have hmode : ∀ k : Fin d → ℤ,
      ∫ η : EuclideanSpace ℝ (Fin d), calCIntegrand ε σ lam s τ 0 ℓ₀ k η = 0 := by
    intro k
    have hself : ∫ η : EuclideanSpace ℝ (Fin d), calCIntegrand ε σ lam s τ 0 ℓ₀ k (-η)
        = ∫ η : EuclideanSpace ℝ (Fin d), calCIntegrand ε σ lam s τ 0 ℓ₀ k η :=
      integral_neg_eq_self _ _
    rw [integral_congr_ae (Filter.Eventually.of_forall fun η =>
      calCIntegrand_neg_of_t_eq_zero ℓ₀ k η), integral_neg] at hself
    linarith
  have hsum := calC_witness_eq_sum_integral d m (ε := ε) (σ := σ) (lam := lam) (s := s)
    (t := 0) (τ := τ) hd hτ hs0 hs2 ℓ₀
  rw [Finset.sum_congr rfl fun k _ => hmode k, Finset.sum_const_zero,
    Complex.ofReal_zero] at hsum
  have hpi : ((((2 * Real.pi) ^ d : ℝ)) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    positivity
  exact (mul_eq_zero.mp hsum).resolve_left hpi

end

end LandauDamping.Nonlinear.Witness
