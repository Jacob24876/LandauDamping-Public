import Mathlib
import LandauDamping.Gevrey.Nonlinear.Algebraic.Steps
import LandauDamping.Gevrey.Nonlinear.Main.Moment
import LandauDamping.Gevrey.Nonlinear.SymbolPays

/-!
# P08 slice 11c — the four cores of `lem:P08-S`

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, inside the proof of `lem:P08-S`
(tex 2059–2070, 2078–2083, 2110–2120, 2125–2127).

`lem:P08-S`'s two halves each split into **two** pairing bounds — one carrying the transport factor
`Ê_ε(t,ℓ)·i(η−tk)` and one carrying only `Ê_{ε,j}(t,ℓ)` — and each of those appears with the symbol
`π_β = ∂^β_η σ_ε` in **either** slot of the pairing. That is four theorems, and this module is all
four.

## `eq:P08-symbol-pays` is the whole content

The mismatch terms are harmless because one `η`-derivative of `σ_ε` buys back the entire profile
derivative:

    |π_β(X)|·|η − tk| ≤ Σ^{(|β|)}·⟨t⟩      (|β| ≥ 1) ,

and, with no derivative factor to pay for, `|π_β(X)| ≤ Σ^{(|β|)}` with **no** `⟨t⟩`. Both bounds are
`ε`-free — that is `lem:P08-sigma-deriv`'s point — so `Σ^{(|β|)}` carries no `ε` and neither does
anything below.

Everything else is `lem:P08-V`'s machinery unchanged: the two summand lemmas here produce exactly
`Main/Moment.lean`'s `fieldMajorant` times a scalar, and
`twoPiPow_mul_norm_inner_le_of_pointwise` — the conversion kernel, stated at a free scalar `K` for
precisely this reason — closes all four cores. `K = Σ^{(|β|)}⟨t⟩` with the derivative factor,
`K = Σ^{(|β|)}` without.

## Four theorems, never a slot flag

`𝒮ᵒᵘᵗ` has `T_{π_β}` in **slot two** and `𝒮ⁱⁿ` in **slot one**; in slot one Mathlib's `inner` is
conjugate-linear, and `calSin` carries `conj(i^{|β|})` for exactly that reason
(`Nonlinear.calSin_coeff`: `conj(iⁿ) = (−i)ⁿ`). **The moduli agree**, which is precisely how a wrong
slot would build clean and survive all the way to `thm:P08-main`. So the slot is fixed by the
*statement* of each theorem — which element is the first argument of `inner` — and never by a
boolean, and the four are landed separately.

That the moduli agree is also why the four proofs share their two summand lemmas: `‖·‖ₑ` is
multiplicative and commutative, so `‖a‖ₑ·‖c‖ₑ` reduces to the same normal form whichever of `a`, `c`
carries `π_β`. The *statements* differ; the pointwise majorant does not.

`π_β` is `Nonlinear.sepsDerivSymbol ε β`, which is **`ℝ`-valued by construction** and coerced, so
`‖conj π_β(X)‖ = ‖π_β(X)‖` is not a step anyone has to take: both slots read the same
`ENNReal.ofReal |sepsDerivSymbol ε β k η|`.

## Regime

`ass:P08-params` (`q ≤ σ`, `0 < s < 1`, `0 ≤ λ`), `ass:P08-W` (`0 < C_W`, `1 ≤ γ_W`, the mode bound
off the zero mode), `0 ≤ t`, `0 < ε`, and `β ≠ 0` — the last is **not decoration**: at `β = 0`
`eq:P08-symbol-pays` is false, its left side growing like `⟨k,η⟩` while its right is constant.
`ass:P08-S` enters as `ProfileSliceRegular` and the source's own finiteness of the two weighted
norms as `MemLp`/`Summable`. **No `LDParameters`.**

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `lem:P08-S`'s proof, the four displayed
pairing bounds, together with `eq:P08-symbol-pays`, `eq:P08-sigma-deriv`, `eq:P08-T0`,
`eq:P08-prodfourier` and `eq:P08-prodfourier2`.
-/

namespace LandauDamping.Nonlinear

open MeasureTheory CylinderFourier FieldTrace LandauDamping.Background MultiIndex GaussianSymbol
open scoped ENNReal ComplexConjugate

noncomputable section

variable {d : ℕ}

/-! ## The two summand shapes -/

/-- The weight, as a single `ENNReal.ofReal`. Used by both summand lemmas and all four cores. -/
theorem enorm_ofReal_sobolevGevreyWeight (a lam s : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖((sobolevGevreyWeight a lam s k η : ℝ) : ℂ)‖ₑ
      = ENNReal.ofReal (sobolevGevreyWeight a lam s k η) := by
  rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _)]

/-- **`eq:P08-symbol-pays` in `ℝ≥0∞`.** `|π_β(X)|·|η − tk| ≤ Σ^{(|β|)}⟨t⟩`, with both sides as a
single `ENNReal.ofReal`. Needs `β ≠ 0`; see the module docstring. -/
theorem ofReal_abs_sepsDerivSymbol_mul_enorm_le {ε : ℝ} (hε : 0 < ε) (β : Fin d → ℕ) (hβ : β ≠ 0)
    (t : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal |sepsDerivSymbol ε β k η| * ‖η - t • latticeToEuclidean k‖ₑ
      ≤ ENNReal.ofReal (SigmaConst d (∑ j, β j) * jbr t) := by
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sepsDerivSymbol_apply]
  exact abs_euclidCoordDerivFamily_sepsSymbol_mul_norm_sub_smul_le β hβ hε t k η

/-- **`eq:P08-sigma-deriv` with the bracket dropped, in `ℝ≥0∞`.** `|π_β(X)| ≤ Σ^{(|β|)}`, with no
`⟨t⟩` and no hypothesis on `β`. -/
theorem ofReal_abs_sepsDerivSymbol_le {ε : ℝ} (hε : 0 < ε) (β : Fin d → ℕ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal |sepsDerivSymbol ε β k η| ≤ ENNReal.ofReal (SigmaConst d (∑ j, β j)) := by
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sepsDerivSymbol_apply]
  exact abs_euclidCoordDerivFamily_sepsSymbol_le_one β hε k η

/-- **The transport summand shape** (`eq:P08-prodfourier` behind the symbol). The pointwise product
of the two coefficient moduli, one of them carrying `π_β` and the other the transported
`𝒟ₜ`-weighted series, is at most `Σ^{(|β|)}⟨t⟩` times `lem:P08-T0`'s `ℓ`-summand.

This is `eq:P08-symbol-pays` spent once, and it is the reason the mismatch terms cost `⟨t⟩²` rather
than diverging. Regime: every `(σ, λ, s, t)`, every `(k, η)`, every pair of coefficient families;
`β ≠ 0` and `0 < ε`. -/
theorem symbol_transport_pointwise_le {ε : ℝ} (hε : 0 < ε) (β : Fin d → ℕ) (hβ : β ≠ 0)
    (σ lam s t : ℝ) (W ρ : (Fin d → ℤ) → ℂ)
    (h₁ h₂ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal |sepsDerivSymbol ε β k η|
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖h₁ k η‖ₑ)
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ‖∑' l : Fin d → ℤ, (∑ j, fieldSymbol W ρ l j * dtSymbol t k η j)
                  * h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      ≤ ENNReal.ofReal (SigmaConst d (∑ j, β j) * jbr t)
          * ∑' l : Fin d → ℤ, fieldMajorant σ lam s t W ρ h₁ h₂ k l η := by
  have hsym := ofReal_abs_sepsDerivSymbol_mul_enorm_le hε β hβ t k η
  calc ENNReal.ofReal |sepsDerivSymbol ε β k η|
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖h₁ k η‖ₑ)
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ‖∑' l : Fin d → ℤ, (∑ j, fieldSymbol W ρ l j * dtSymbol t k η j)
                  * h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      ≤ ENNReal.ofReal |sepsDerivSymbol ε β k η|
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖h₁ k η‖ₑ)
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ∑' l : Fin d → ℤ, ‖(∑ j, fieldSymbol W ρ l j * dtSymbol t k η j)
                  * h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl enorm_tsum_le_tsum_enorm)
    _ = ∑' l : Fin d → ℤ, ENNReal.ofReal |sepsDerivSymbol ε β k η|
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖h₁ k η‖ₑ)
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ‖(∑ j, fieldSymbol W ρ l j * dtSymbol t k η j)
                  * h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    _ ≤ ∑' l : Fin d → ℤ, ENNReal.ofReal (SigmaConst d (∑ j, β j) * jbr t)
          * fieldMajorant σ lam s t W ρ h₁ h₂ k l η := by
        refine ENNReal.tsum_le_tsum fun l => ?_
        calc ENNReal.ofReal |sepsDerivSymbol ε β k η|
              * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖h₁ k η‖ₑ)
              * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
                  * ‖(∑ j, fieldSymbol W ρ l j * dtSymbol t k η j)
                      * h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ)
            = ENNReal.ofReal |sepsDerivSymbol ε β k η|
              * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖h₁ k η‖ₑ)
              * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
                  * (‖∑ j, fieldSymbol W ρ l j * dtSymbol t k η j‖ₑ
                      * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ)) := by
              rw [enorm_mul]
          _ ≤ ENNReal.ofReal |sepsDerivSymbol ε β k η|
              * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖h₁ k η‖ₑ)
              * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
                  * ((‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ)
                      * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ)) :=
              mul_le_mul' le_rfl (mul_le_mul' le_rfl
                (mul_le_mul' (enorm_field_dot_dtSymbol_le t (fieldSymbol W ρ l) k η) le_rfl))
          _ = (ENNReal.ofReal |sepsDerivSymbol ε β k η| * ‖η - t • latticeToEuclidean k‖ₑ)
              * fieldMajorant σ lam s t W ρ h₁ h₂ k l η := by
              rw [fieldMajorant, ennGevreyMajorant_eq_ofReal_weight]
              ring
          _ ≤ ENNReal.ofReal (SigmaConst d (∑ j, β j) * jbr t)
              * fieldMajorant σ lam s t W ρ h₁ h₂ k l η := mul_le_mul' hsym le_rfl
    _ = ENNReal.ofReal (SigmaConst d (∑ j, β j) * jbr t)
          * ∑' l : Fin d → ℤ, fieldMajorant σ lam s t W ρ h₁ h₂ k l η := ENNReal.tsum_mul_left

/-- **The plain summand shape** (`eq:P08-prodfourier2` behind the symbol). No `𝒟ₜ` factor, so
`eq:P08-sigma-deriv` alone suffices and the bound costs `Σ^{(|β|)}` with **no** `⟨t⟩`.

Regime: as `symbol_transport_pointwise_le`, less `β ≠ 0` — which is not needed, since the bracket is
simply dropped. -/
theorem symbol_field_pointwise_le {ε : ℝ} (hε : 0 < ε) (β : Fin d → ℕ)
    (σ lam s t : ℝ) (W ρ : (Fin d → ℤ) → ℂ) (j : Fin d)
    (h₁ h₂ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal |sepsDerivSymbol ε β k η|
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖h₁ k η‖ₑ)
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ‖∑' l : Fin d → ℤ, fieldSymbol W ρ l j
                  * h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      ≤ ENNReal.ofReal (SigmaConst d (∑ j, β j))
          * ∑' l : Fin d → ℤ, fieldMajorant σ lam s t W ρ h₁ h₂ k l η := by
  have hsym := ofReal_abs_sepsDerivSymbol_le hε β k η
  calc ENNReal.ofReal |sepsDerivSymbol ε β k η|
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖h₁ k η‖ₑ)
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ‖∑' l : Fin d → ℤ, fieldSymbol W ρ l j
                  * h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      ≤ ENNReal.ofReal |sepsDerivSymbol ε β k η|
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖h₁ k η‖ₑ)
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ∑' l : Fin d → ℤ, ‖fieldSymbol W ρ l j
                  * h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl enorm_tsum_le_tsum_enorm)
    _ = ∑' l : Fin d → ℤ, ENNReal.ofReal |sepsDerivSymbol ε β k η|
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖h₁ k η‖ₑ)
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ‖fieldSymbol W ρ l j * h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    _ ≤ ∑' l : Fin d → ℤ, ENNReal.ofReal (SigmaConst d (∑ j, β j))
          * fieldMajorant σ lam s t W ρ h₁ h₂ k l η := by
        refine ENNReal.tsum_le_tsum fun l => ?_
        have hstep : ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖h₁ k η‖ₑ
              * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
                * ‖fieldSymbol W ρ l j * h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ)
            ≤ fieldMajorant σ lam s t W ρ h₁ h₂ k l η := by
          have hj : ‖fieldSymbol W ρ l j‖ₑ ≤ ‖fieldSymbol W ρ l‖ₑ := by
            rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
            exact ENNReal.ofReal_le_ofReal (norm_fieldSymbol_coord_le W ρ l j)
          calc ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖h₁ k η‖ₑ
                * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
                  * ‖fieldSymbol W ρ l j * h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ)
              = ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖h₁ k η‖ₑ
                * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
                  * ‖fieldSymbol W ρ l j‖ₑ)
                * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
                rw [enorm_mul]; ring
            _ ≤ ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖h₁ k η‖ₑ
                * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
                  * ‖fieldSymbol W ρ l‖ₑ)
                * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ :=
                mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl hj)) le_rfl
            _ = fieldMajorant σ lam s t W ρ h₁ h₂ k l η := by
                rw [fieldMajorant, ennGevreyMajorant_eq_ofReal_weight]
        calc ENNReal.ofReal |sepsDerivSymbol ε β k η|
              * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖h₁ k η‖ₑ)
              * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
                  * ‖fieldSymbol W ρ l j * h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ)
            = ENNReal.ofReal |sepsDerivSymbol ε β k η|
              * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖h₁ k η‖ₑ
                * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
                  * ‖fieldSymbol W ρ l j
                      * h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ)) := by ring
          _ ≤ ENNReal.ofReal |sepsDerivSymbol ε β k η|
              * fieldMajorant σ lam s t W ρ h₁ h₂ k l η := mul_le_mul' le_rfl hstep
          _ ≤ ENNReal.ofReal (SigmaConst d (∑ j, β j))
              * fieldMajorant σ lam s t W ρ h₁ h₂ k l η := mul_le_mul' hsym le_rfl
    _ = ENNReal.ofReal (SigmaConst d (∑ j, β j))
          * ∑' l : Fin d → ℤ, fieldMajorant σ lam s t W ρ h₁ h₂ k l η := ENNReal.tsum_mul_left


/-- `π_β` is real-valued by construction, so its coerced enorm is the absolute value. Both slots
read this same expression — see the module docstring on why no `Complex.norm_conj` step appears. -/
theorem enorm_ofReal_sepsDerivSymbol (ε : ℝ) (β : Fin d → ℕ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖((sepsDerivSymbol ε β k η : ℝ) : ℂ)‖ₑ = ENNReal.ofReal |sepsDerivSymbol ε β k η| := by
  rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs]

/-! ## The four cores -/

/-- **`lem:P08-S`, `𝒮ᵒᵘᵗ`'s first summand** (tex 2059–2070): the symbol in **slot two**, with the
transport factor.

    (2π)^d |⟪B u_α, T_{π_β} B L w_γ⟫| ≤ Σ^{(|β|)}·P·⟨t⟩²·‖Aρ_ε(t)‖·‖B û_α‖·‖B ŵ_γ‖ .

`eq:P08-prodfourier` reads `B L w_γ`'s coefficient as the transported series, `eq:P08-symbol-pays`
converts `|π_β(X)|·|η−tk|` into `Σ^{(|β|)}⟨t⟩`, and what is left is `eq:P08-T0`'s integrand. -/
theorem abs_inner_symbol_transport_slot_two_le {ε σ s lam C_W γW : ℝ} (hε : 0 < ε)
    (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (S : PacketCFourier d) (t : ℝ) (ht : 0 ≤ t)
    (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (β : Fin d → ℕ) (hβ : β ≠ 0)
    (uα Buα wγ Lwγ BLwγ TBLwγ : CylinderL2 d d) (Dtwγ : Fin d → CylinderL2 d d)
    (hE : Summable fun ℓ : Fin d → ℤ => ‖fieldSymbol W ρ ℓ‖)
    (hregDtwγ : ∀ j : Fin d, ProfileSliceRegular d (Dtwγ j)) (hDtwγ : IsDtCoeff t wγ Dtwγ)
    (hLwγ : (Lwγ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      ∑ j, fieldOfCoeff (fieldSymbol W ρ) (p.1 + torusShift (t • p.2)) j
        * (Dtwγ j : Cylinder d d → ℂ) p)
    (hBLwγ : IsWeightCoeff (σ + 1) lam s Lwγ BLwγ)
    (hT : IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) BLwγ TBLwγ)
    (hBuα : IsWeightCoeff (σ + 1) lam s uα Buα)
    (hregBuα : ProfileSliceRegular d Buα) (hregT : ProfileSliceRegular d TBLwγ)
    (hmeasu : ∀ k, Measurable (srcCoeffIntegral d d uα k))
    (hmeasw : ∀ k, Measurable (srcCoeffIntegral d d wγ k))
    (hrho : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2)
    (hmemu : ∀ k : Fin d → ℤ, MemLp (weightMul (sobolevGevreyWeight (σ + 1) lam s)
      (srcCoeffIntegral d d uα) k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumu : Summable fun k : Fin d → ℤ =>
      fiberL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d uα)) k ^ 2)
    (hmemw : ∀ k : Fin d → ℤ, MemLp (weightMul (sobolevGevreyWeight (σ + 1) lam s)
      (srcCoeffIntegral d d wγ) k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumw : Summable fun k : Fin d → ℤ =>
      fiberL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d wγ)) k ^ 2) :
    ennStreamNormA σ lam s t ρ ≠ ⊤
      ∧ ennMixedL2 (ennGevreyMajorant (σ + 1) lam s (srcCoeffIntegral d d uα)) ≠ ⊤
      ∧ ennMixedL2 (ennGevreyMajorant (σ + 1) lam s (srcCoeffIntegral d d wγ)) ≠ ⊤
      ∧ (2 * Real.pi) ^ d * ‖(inner ℂ Buα TBLwγ : ℂ)‖
        ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t ^ 2 * streamNormA σ lam s t ρ
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d uα))
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
                (srcCoeffIntegral d d wγ)) := by
  have hK : (0 : ℝ) ≤ SigmaConst d (∑ j, β j) * jbr t :=
    mul_nonneg (SigmaConst_nonneg d _) (jbr_pos t).le
  have hpt : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      ‖(fun k η => srcCoeffIntegral d d Buα k η) k η‖ₑ
          * ‖(fun k η => srcCoeffIntegral d d TBLwγ k η) k η‖ₑ
        ≤ ENNReal.ofReal (SigmaConst d (∑ j, β j) * jbr t)
          * ∑' l : Fin d → ℤ, fieldMajorant σ lam s t W ρ (srcCoeffIntegral d d uα)
              (srcCoeffIntegral d d wγ) k l η := by
    intro k η
    have hA : ‖srcCoeffIntegral d d Buα k η‖ₑ
        = ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
          * ‖srcCoeffIntegral d d uα k η‖ₑ := by
      rw [hBuα k η, enorm_mul, enorm_ofReal_sobolevGevreyWeight]
    have hC : ‖srcCoeffIntegral d d TBLwγ k η‖ₑ
        = ENNReal.ofReal |sepsDerivSymbol ε β k η|
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
            * ‖∑' l : Fin d → ℤ, (∑ j, fieldSymbol W ρ l j * dtSymbol t k η j)
                * srcCoeffIntegral d d wγ (k - l) (η - t • latticeToEuclidean l)‖ₑ) := by
      rw [hT k η, hBLwγ k η,
        S.prod_deriv t (fieldSymbol W ρ) wγ Dtwγ Lwγ hE hregDtwγ hDtwγ hLwγ k η,
        enorm_mul, enorm_mul, enorm_ofReal_sepsDerivSymbol, enorm_ofReal_sobolevGevreyWeight]
    simp only [hA, hC]
    calc ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
            * ‖srcCoeffIntegral d d uα k η‖ₑ
          * (ENNReal.ofReal |sepsDerivSymbol ε β k η|
            * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ‖∑' l : Fin d → ℤ, (∑ j, fieldSymbol W ρ l j * dtSymbol t k η j)
                  * srcCoeffIntegral d d wγ (k - l) (η - t • latticeToEuclidean l)‖ₑ))
        = ENNReal.ofReal |sepsDerivSymbol ε β k η|
            * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ‖srcCoeffIntegral d d uα k η‖ₑ)
            * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ‖∑' l : Fin d → ℤ, (∑ j, fieldSymbol W ρ l j * dtSymbol t k η j)
                  * srcCoeffIntegral d d wγ (k - l) (η - t • latticeToEuclidean l)‖ₑ) := by
          ring
      _ ≤ ENNReal.ofReal (SigmaConst d (∑ j, β j) * jbr t)
            * ∑' l : Fin d → ℤ, fieldMajorant σ lam s t W ρ (srcCoeffIntegral d d uα)
                (srcCoeffIntegral d d wγ) k l η :=
          symbol_transport_pointwise_le hε β hβ σ lam s t W ρ _ _ k η
  obtain ⟨hAtop, h1top, h2top, hbd⟩ :=
    twoPiPow_mul_norm_inner_le_of_pointwise hσq hs0 hs1 hlam hC_W hγW t ht W ρ hW
      (SigmaConst d (∑ j, β j) * jbr t) hK Buα TBLwγ (srcCoeffIntegral d d uα)
      (srcCoeffIntegral d d wγ) hmeasu hmeasw
      (fun k η => srcCoeffIntegral d d Buα k η) (fun k η => srcCoeffIntegral d d TBLwγ k η)
      (fun k => coeFn_srcCoeff_eq_srcCoeffIntegral d d Buα k (hregBuα.coeff_integrable k))
      (fun k => coeFn_srcCoeff_eq_srcCoeffIntegral d d TBLwγ k (hregT.coeff_integrable k))
      hpt hrho hmemu hsumu hmemw hsumw
  refine ⟨hAtop, h1top, h2top, ?_⟩
  calc (2 * Real.pi) ^ d * ‖(inner ℂ Buα TBLwγ : ℂ)‖
      ≤ SigmaConst d (∑ j, β j) * jbr t * Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
          * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d uα))
          * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
              (srcCoeffIntegral d d wγ)) := hbd
    _ = SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t ^ 2 * streamNormA σ lam s t ρ
          * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d uα))
          * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
              (srcCoeffIntegral d d wγ)) := by ring


/-- **`lem:P08-S`, `𝒮ⁱⁿ`'s first summand** (tex 2110–2120): the symbol in **slot one**, with the
transport factor.

    (2π)^d |⟪T_{π_β} B u_{α−β}, B L w_α⟫| ≤ Σ^{(|β|)}·P·⟨t⟩²·‖Aρ_ε(t)‖·‖B û_{α−β}‖·‖B ŵ_α‖ .

The source's own remark applies verbatim: `π_β` is real and is evaluated at the **same** frequency
`X` as in slot two, so the modulus is unchanged and `eq:P08-symbol-pays` applies identically. What
differs is the statement — `T_{π_β}B u_{α−β}` is the *first* argument of `inner` — and that is the
whole reason this is a separate theorem. -/
theorem abs_inner_symbol_transport_slot_one_le {ε σ s lam C_W γW : ℝ} (hε : 0 < ε)
    (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (S : PacketCFourier d) (t : ℝ) (ht : 0 ≤ t)
    (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (β : Fin d → ℕ) (hβ : β ≠ 0)
    (uαβ Buαβ TBuαβ wα Lwα BLwα : CylinderL2 d d) (Dtwα : Fin d → CylinderL2 d d)
    (hE : Summable fun ℓ : Fin d → ℤ => ‖fieldSymbol W ρ ℓ‖)
    (hregDtwα : ∀ j : Fin d, ProfileSliceRegular d (Dtwα j)) (hDtwα : IsDtCoeff t wα Dtwα)
    (hLwα : (Lwα : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      ∑ j, fieldOfCoeff (fieldSymbol W ρ) (p.1 + torusShift (t • p.2)) j
        * (Dtwα j : Cylinder d d → ℂ) p)
    (hBLwα : IsWeightCoeff (σ + 1) lam s Lwα BLwα)
    (hBuαβ : IsWeightCoeff (σ + 1) lam s uαβ Buαβ)
    (hT : IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) Buαβ TBuαβ)
    (hregT : ProfileSliceRegular d TBuαβ) (hregBLwα : ProfileSliceRegular d BLwα)
    (hmeasu : ∀ k, Measurable (srcCoeffIntegral d d uαβ k))
    (hmeasw : ∀ k, Measurable (srcCoeffIntegral d d wα k))
    (hrho : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2)
    (hmemu : ∀ k : Fin d → ℤ, MemLp (weightMul (sobolevGevreyWeight (σ + 1) lam s)
      (srcCoeffIntegral d d uαβ) k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumu : Summable fun k : Fin d → ℤ =>
      fiberL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d uαβ)) k ^ 2)
    (hmemw : ∀ k : Fin d → ℤ, MemLp (weightMul (sobolevGevreyWeight (σ + 1) lam s)
      (srcCoeffIntegral d d wα) k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumw : Summable fun k : Fin d → ℤ =>
      fiberL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d wα)) k ^ 2) :
    ennStreamNormA σ lam s t ρ ≠ ⊤
      ∧ ennMixedL2 (ennGevreyMajorant (σ + 1) lam s (srcCoeffIntegral d d uαβ)) ≠ ⊤
      ∧ ennMixedL2 (ennGevreyMajorant (σ + 1) lam s (srcCoeffIntegral d d wα)) ≠ ⊤
      ∧ (2 * Real.pi) ^ d * ‖(inner ℂ TBuαβ BLwα : ℂ)‖
        ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t ^ 2 * streamNormA σ lam s t ρ
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d uαβ))
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
                (srcCoeffIntegral d d wα)) := by
  have hK : (0 : ℝ) ≤ SigmaConst d (∑ j, β j) * jbr t :=
    mul_nonneg (SigmaConst_nonneg d _) (jbr_pos t).le
  have hpt : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      ‖(fun k η => srcCoeffIntegral d d TBuαβ k η) k η‖ₑ
          * ‖(fun k η => srcCoeffIntegral d d BLwα k η) k η‖ₑ
        ≤ ENNReal.ofReal (SigmaConst d (∑ j, β j) * jbr t)
          * ∑' l : Fin d → ℤ, fieldMajorant σ lam s t W ρ (srcCoeffIntegral d d uαβ)
              (srcCoeffIntegral d d wα) k l η := by
    intro k η
    have hA : ‖srcCoeffIntegral d d TBuαβ k η‖ₑ
        = ENNReal.ofReal |sepsDerivSymbol ε β k η|
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
            * ‖srcCoeffIntegral d d uαβ k η‖ₑ) := by
      rw [hT k η, hBuαβ k η, enorm_mul, enorm_mul, enorm_ofReal_sepsDerivSymbol,
        enorm_ofReal_sobolevGevreyWeight]
    have hC : ‖srcCoeffIntegral d d BLwα k η‖ₑ
        = ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
          * ‖∑' l : Fin d → ℤ, (∑ j, fieldSymbol W ρ l j * dtSymbol t k η j)
              * srcCoeffIntegral d d wα (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
      rw [hBLwα k η,
        S.prod_deriv t (fieldSymbol W ρ) wα Dtwα Lwα hE hregDtwα hDtwα hLwα k η, enorm_mul,
        enorm_ofReal_sobolevGevreyWeight]
    simp only [hA, hC]
    exact symbol_transport_pointwise_le hε β hβ σ lam s t W ρ _ _ k η
  obtain ⟨hAtop, h1top, h2top, hbd⟩ :=
    twoPiPow_mul_norm_inner_le_of_pointwise hσq hs0 hs1 hlam hC_W hγW t ht W ρ hW
      (SigmaConst d (∑ j, β j) * jbr t) hK TBuαβ BLwα (srcCoeffIntegral d d uαβ)
      (srcCoeffIntegral d d wα) hmeasu hmeasw
      (fun k η => srcCoeffIntegral d d TBuαβ k η) (fun k η => srcCoeffIntegral d d BLwα k η)
      (fun k => coeFn_srcCoeff_eq_srcCoeffIntegral d d TBuαβ k (hregT.coeff_integrable k))
      (fun k => coeFn_srcCoeff_eq_srcCoeffIntegral d d BLwα k (hregBLwα.coeff_integrable k))
      hpt hrho hmemu hsumu hmemw hsumw
  refine ⟨hAtop, h1top, h2top, ?_⟩
  calc (2 * Real.pi) ^ d * ‖(inner ℂ TBuαβ BLwα : ℂ)‖
      ≤ SigmaConst d (∑ j, β j) * jbr t * Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
          * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d uαβ))
          * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
              (srcCoeffIntegral d d wα)) := hbd
    _ = SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t ^ 2 * streamNormA σ lam s t ρ
          * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d uαβ))
          * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
              (srcCoeffIntegral d d wα)) := by ring

/-- **`lem:P08-S`, `𝒮ᵒᵘᵗ`'s second summand** (tex 2078–2083): the symbol in **slot two**, no
transport factor.

    (2π)^d |⟪B u_α, T_{π_β} B(𝓕_{ε,j} w)⟫| ≤ Σ^{(|β|)}·P·⟨t⟩·‖Aρ_ε(t)‖·‖B û_α‖·‖B ŵ‖ .

There is no profile derivative to pay for, so `eq:P08-sigma-deriv` with the bracket dropped is all
that is spent and the bound costs a **single** `⟨t⟩` — `lem:P08-T0`'s own. -/
theorem abs_inner_symbol_field_slot_two_le {ε σ s lam C_W γW : ℝ} (hε : 0 < ε)
    (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (S : PacketCFourier d) (t : ℝ) (ht : 0 ≤ t)
    (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (β : Fin d → ℕ) (jc : Fin d)
    (uα Buα w Fw BFw TBFw : CylinderL2 d d)
    (hE : Summable fun ℓ : Fin d → ℤ => ‖fieldSymbol W ρ ℓ‖)
    (hregw : ProfileSliceRegular d w)
    (hFw : (Fw : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      fieldOfCoeff (fieldSymbol W ρ) (p.1 + torusShift (t • p.2)) jc * (w : Cylinder d d → ℂ) p)
    (hBFw : IsWeightCoeff (σ + 1) lam s Fw BFw)
    (hT : IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) BFw TBFw)
    (hBuα : IsWeightCoeff (σ + 1) lam s uα Buα)
    (hregBuα : ProfileSliceRegular d Buα) (hregT : ProfileSliceRegular d TBFw)
    (hmeasu : ∀ k, Measurable (srcCoeffIntegral d d uα k))
    (hmeasw : ∀ k, Measurable (srcCoeffIntegral d d w k))
    (hrho : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2)
    (hmemu : ∀ k : Fin d → ℤ, MemLp (weightMul (sobolevGevreyWeight (σ + 1) lam s)
      (srcCoeffIntegral d d uα) k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumu : Summable fun k : Fin d → ℤ =>
      fiberL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d uα)) k ^ 2)
    (hmemw : ∀ k : Fin d → ℤ, MemLp (weightMul (sobolevGevreyWeight (σ + 1) lam s)
      (srcCoeffIntegral d d w) k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumw : Summable fun k : Fin d → ℤ =>
      fiberL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d w)) k ^ 2) :
    ennStreamNormA σ lam s t ρ ≠ ⊤
      ∧ ennMixedL2 (ennGevreyMajorant (σ + 1) lam s (srcCoeffIntegral d d uα)) ≠ ⊤
      ∧ ennMixedL2 (ennGevreyMajorant (σ + 1) lam s (srcCoeffIntegral d d w)) ≠ ⊤
      ∧ (2 * Real.pi) ^ d * ‖(inner ℂ Buα TBFw : ℂ)‖
        ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d uα))
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
                (srcCoeffIntegral d d w)) := by
  have hK : (0 : ℝ) ≤ SigmaConst d (∑ j, β j) := SigmaConst_nonneg d _
  have hpt : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      ‖(fun k η => srcCoeffIntegral d d Buα k η) k η‖ₑ
          * ‖(fun k η => srcCoeffIntegral d d TBFw k η) k η‖ₑ
        ≤ ENNReal.ofReal (SigmaConst d (∑ j, β j))
          * ∑' l : Fin d → ℤ, fieldMajorant σ lam s t W ρ (srcCoeffIntegral d d uα)
              (srcCoeffIntegral d d w) k l η := by
    intro k η
    have hA : ‖srcCoeffIntegral d d Buα k η‖ₑ
        = ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
          * ‖srcCoeffIntegral d d uα k η‖ₑ := by
      rw [hBuα k η, enorm_mul, enorm_ofReal_sobolevGevreyWeight]
    have hC : ‖srcCoeffIntegral d d TBFw k η‖ₑ
        = ENNReal.ofReal |sepsDerivSymbol ε β k η|
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
            * ‖∑' l : Fin d → ℤ, fieldSymbol W ρ l jc
                * srcCoeffIntegral d d w (k - l) (η - t • latticeToEuclidean l)‖ₑ) := by
      rw [hT k η, hBFw k η, S.prod_plain t (fieldSymbol W ρ) jc w Fw hE hregw hFw k η,
        enorm_mul, enorm_mul, enorm_ofReal_sepsDerivSymbol, enorm_ofReal_sobolevGevreyWeight]
    simp only [hA, hC]
    calc ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
            * ‖srcCoeffIntegral d d uα k η‖ₑ
          * (ENNReal.ofReal |sepsDerivSymbol ε β k η|
            * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ‖∑' l : Fin d → ℤ, fieldSymbol W ρ l jc
                  * srcCoeffIntegral d d w (k - l) (η - t • latticeToEuclidean l)‖ₑ))
        = ENNReal.ofReal |sepsDerivSymbol ε β k η|
            * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ‖srcCoeffIntegral d d uα k η‖ₑ)
            * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ‖∑' l : Fin d → ℤ, fieldSymbol W ρ l jc
                  * srcCoeffIntegral d d w (k - l) (η - t • latticeToEuclidean l)‖ₑ) := by
          ring
      _ ≤ ENNReal.ofReal (SigmaConst d (∑ j, β j))
            * ∑' l : Fin d → ℤ, fieldMajorant σ lam s t W ρ (srcCoeffIntegral d d uα)
                (srcCoeffIntegral d d w) k l η :=
          symbol_field_pointwise_le hε β σ lam s t W ρ jc _ _ k η
  obtain ⟨hAtop, h1top, h2top, hbd⟩ :=
    twoPiPow_mul_norm_inner_le_of_pointwise hσq hs0 hs1 hlam hC_W hγW t ht W ρ hW
      (SigmaConst d (∑ j, β j)) hK Buα TBFw (srcCoeffIntegral d d uα)
      (srcCoeffIntegral d d w) hmeasu hmeasw
      (fun k η => srcCoeffIntegral d d Buα k η) (fun k η => srcCoeffIntegral d d TBFw k η)
      (fun k => coeFn_srcCoeff_eq_srcCoeffIntegral d d Buα k (hregBuα.coeff_integrable k))
      (fun k => coeFn_srcCoeff_eq_srcCoeffIntegral d d TBFw k (hregT.coeff_integrable k))
      hpt hrho hmemu hsumu hmemw hsumw
  exact ⟨hAtop, h1top, h2top, hbd⟩

/-- **`lem:P08-S`, `𝒮ⁱⁿ`'s second summand** (tex 2125–2127): the symbol in **slot one**, no
transport factor.

    (2π)^d |⟪T_{π_β} B u_{α−β}, B(𝓕_{ε,j} w)⟫| ≤ Σ^{(|β|)}·P·⟨t⟩·‖Aρ_ε(t)‖·‖B û_{α−β}‖·‖B ŵ‖ . -/
theorem abs_inner_symbol_field_slot_one_le {ε σ s lam C_W γW : ℝ} (hε : 0 < ε)
    (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (S : PacketCFourier d) (t : ℝ) (ht : 0 ≤ t)
    (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (β : Fin d → ℕ) (jc : Fin d)
    (uαβ Buαβ TBuαβ w Fw BFw : CylinderL2 d d)
    (hE : Summable fun ℓ : Fin d → ℤ => ‖fieldSymbol W ρ ℓ‖)
    (hregw : ProfileSliceRegular d w)
    (hFw : (Fw : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      fieldOfCoeff (fieldSymbol W ρ) (p.1 + torusShift (t • p.2)) jc * (w : Cylinder d d → ℂ) p)
    (hBFw : IsWeightCoeff (σ + 1) lam s Fw BFw)
    (hBuαβ : IsWeightCoeff (σ + 1) lam s uαβ Buαβ)
    (hT : IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) Buαβ TBuαβ)
    (hregT : ProfileSliceRegular d TBuαβ) (hregBFw : ProfileSliceRegular d BFw)
    (hmeasu : ∀ k, Measurable (srcCoeffIntegral d d uαβ k))
    (hmeasw : ∀ k, Measurable (srcCoeffIntegral d d w k))
    (hrho : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2)
    (hmemu : ∀ k : Fin d → ℤ, MemLp (weightMul (sobolevGevreyWeight (σ + 1) lam s)
      (srcCoeffIntegral d d uαβ) k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumu : Summable fun k : Fin d → ℤ =>
      fiberL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d uαβ)) k ^ 2)
    (hmemw : ∀ k : Fin d → ℤ, MemLp (weightMul (sobolevGevreyWeight (σ + 1) lam s)
      (srcCoeffIntegral d d w) k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumw : Summable fun k : Fin d → ℤ =>
      fiberL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d w)) k ^ 2) :
    ennStreamNormA σ lam s t ρ ≠ ⊤
      ∧ ennMixedL2 (ennGevreyMajorant (σ + 1) lam s (srcCoeffIntegral d d uαβ)) ≠ ⊤
      ∧ ennMixedL2 (ennGevreyMajorant (σ + 1) lam s (srcCoeffIntegral d d w)) ≠ ⊤
      ∧ (2 * Real.pi) ^ d * ‖(inner ℂ TBuαβ BFw : ℂ)‖
        ≤ SigmaConst d (∑ j, β j) * Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d uαβ))
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
                (srcCoeffIntegral d d w)) := by
  have hK : (0 : ℝ) ≤ SigmaConst d (∑ j, β j) := SigmaConst_nonneg d _
  have hpt : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      ‖(fun k η => srcCoeffIntegral d d TBuαβ k η) k η‖ₑ
          * ‖(fun k η => srcCoeffIntegral d d BFw k η) k η‖ₑ
        ≤ ENNReal.ofReal (SigmaConst d (∑ j, β j))
          * ∑' l : Fin d → ℤ, fieldMajorant σ lam s t W ρ (srcCoeffIntegral d d uαβ)
              (srcCoeffIntegral d d w) k l η := by
    intro k η
    have hA : ‖srcCoeffIntegral d d TBuαβ k η‖ₑ
        = ENNReal.ofReal |sepsDerivSymbol ε β k η|
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
            * ‖srcCoeffIntegral d d uαβ k η‖ₑ) := by
      rw [hT k η, hBuαβ k η, enorm_mul, enorm_mul, enorm_ofReal_sepsDerivSymbol,
        enorm_ofReal_sobolevGevreyWeight]
    have hC : ‖srcCoeffIntegral d d BFw k η‖ₑ
        = ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
          * ‖∑' l : Fin d → ℤ, fieldSymbol W ρ l jc
              * srcCoeffIntegral d d w (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
      rw [hBFw k η, S.prod_plain t (fieldSymbol W ρ) jc w Fw hE hregw hFw k η, enorm_mul,
        enorm_ofReal_sobolevGevreyWeight]
    simp only [hA, hC]
    exact symbol_field_pointwise_le hε β σ lam s t W ρ jc _ _ k η
  obtain ⟨hAtop, h1top, h2top, hbd⟩ :=
    twoPiPow_mul_norm_inner_le_of_pointwise hσq hs0 hs1 hlam hC_W hγW t ht W ρ hW
      (SigmaConst d (∑ j, β j)) hK TBuαβ BFw (srcCoeffIntegral d d uαβ)
      (srcCoeffIntegral d d w) hmeasu hmeasw
      (fun k η => srcCoeffIntegral d d TBuαβ k η) (fun k η => srcCoeffIntegral d d BFw k η)
      (fun k => coeFn_srcCoeff_eq_srcCoeffIntegral d d TBuαβ k (hregT.coeff_integrable k))
      (fun k => coeFn_srcCoeff_eq_srcCoeffIntegral d d BFw k (hregBFw.coeff_integrable k))
      hpt hrho hmemu hsumu hmemw hsumw
  exact ⟨hAtop, h1top, h2top, hbd⟩

end

end LandauDamping.Nonlinear
