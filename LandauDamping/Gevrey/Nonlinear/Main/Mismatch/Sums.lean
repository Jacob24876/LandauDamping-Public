import Mathlib
import LandauDamping.Gevrey.Nonlinear.Main.Mismatch.Summands

/-!
# P08 slice 11c — `lem:P08-S` (`eq:P08-Sout`, `eq:P08-Sin`)

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, `lem:P08-S`.

The two symbol-mismatch terms of `prop:P08-decomp` are sums over the punctured multi-index set
`{0 ≠ β ≤ α}`, and this module is the summation:

    (2π)^d |𝒮ᵒᵘᵗ_α| ≤ P·Γ_m²·⟨t⟩²·‖Aρ_ε(t)‖·𝖤(t)²·∑_{0≠β≤α} C(α,β)·Σ^{(|β|)}·(1 + |α−β|)
    (2π)^d |𝒮ⁱⁿ_α|  ≤ P·Γ_m²·⟨t⟩²·‖Aρ_ε(t)‖·𝖤(t)²·∑_{0≠β≤α} C(α,β)·Σ^{(|β|)}·(1 + |α|)

`Main/Mismatch/Summands.lean` bounds one `β`-summand of each; here the only work left is the
triangle inequality over the punctured `Finset.Iic α`, the fact that the binomial coefficient is the
whole modulus of each scalar (`|i^{|β|}| = |conj(i^{|β|})| = 1`), and the `ℕ`→`ℝ` bridge below.

## The two weights are genuinely different, and that is the source's asymmetry

`𝒮ᵒᵘᵗ` carries the symbol on `B(v^{α−β} L g)`, so `eq:P08-vaLg` is spent at `γ = α−β` and its
Leibniz coefficients sum to `|α−β|`.  `𝒮ⁱⁿ` carries the symbol on the *other* slot and splits
`B(v^α L g)`, whose coefficients sum to `|α|`.  Added termwise the two weights give
`2 + |α| + |α−β|`, which is exactly the bracket `eq:P08-Omega` maximizes — see
`Main/Assembly.lean`'s `sum_Sin_add_sum_Sout_eq`.

## `|α−β|` is a real difference of casts

`OmegaConst` — and therefore `abs_T_le_of_terms`, which compares against it — spells the weight
`(∑ j, (α j - β j) : ℝ)`, i.e. **real** subtraction of the casts.  The Leibniz coefficients that
actually appear are `(α − β) j` in truncated `ℕ` subtraction.  On the punctured `Finset.Iic α` the
two agree, because `mem_erase_Iic_iff` gives `β ≤ α` pointwise and `Nat.cast_sub` then applies; that
step is where `β ≤ α` is spent, and it is the only place either theorem needs it beyond `β ≠ 0`.

## Regime

`ass:P08-params`, `ass:P08-W`, `0 ≤ t`, `0 < ε`, `|α| ≤ m`; `ass:P08-S` as `ProfileSliceRegular`,
`ass:P08-R`(Rb) as velocity-moment integrability plus the `𝖤`-family's own finiteness, and
`def:P08-Seps` as the coefficient relation.  `eq:P08-vaLg` (item 71) enters as its **conclusion**,
once per `β`.  **No `LDParameters`**, hence no `m > d/2`, no `s > 1/3`, no `b > 6`, no Penrose
condition and no smallness.

⚠️ Both statements are **conditional**, in exactly the sense items 66, 69 and 72 are: they hold for
any datum meeting the naming, coefficient and regularity relations, not for `f_ε(t)`, because
nothing in either repository jointly exhibits those relations at one profile.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `lem:P08-S` (`eq:P08-Sout`,
`eq:P08-Sin`), `eq:P08-Soutdef`, `eq:P08-Sindef`, `eq:P08-vaLg`.
-/

namespace LandauDamping.Nonlinear

open MeasureTheory CylinderFourier FieldTrace LandauDamping.Background MultiIndex GaussianSymbol
open scoped ENNReal ComplexConjugate

noncomputable section

variable {d : ℕ}

/-! ## The two scalar moduli -/

/-- `𝒮ᵒᵘᵗ`'s scalar has modulus `C(α,β)`: `|i^{|β|}| = 1`. -/
theorem norm_multiChoose_mul_I_pow (α β : Fin d → ℕ) :
    ‖((multiChoose α β : ℂ) * Complex.I ^ (∑ j, β j))‖ = (multiChoose α β : ℝ) := by
  rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_I, one_pow, mul_one]

/-- `𝒮ⁱⁿ`'s scalar has the **same** modulus, `C(α,β)`, although the scalar itself is different:
`conj(i^{|β|}) = (−i)^{|β|} ≠ i^{|β|}`.  That the two moduli agree is exactly why the slot-one and
slot-two cores are landed as separate theorems (`Main/Mismatch/Cores.lean`). -/
theorem norm_multiChoose_mul_conj_I_pow (α β : Fin d → ℕ) :
    ‖((multiChoose α β : ℂ) * (starRingEnd ℂ) (Complex.I ^ (∑ j, β j)))‖
      = (multiChoose α β : ℝ) := by
  rw [norm_mul, RCLike.norm_conj, Complex.norm_natCast, norm_pow, Complex.norm_I, one_pow, mul_one]

/-! ## `eq:P08-Sout` -/

/-- **Item 73a — `lem:P08-S`, the `𝒮ᵒᵘᵗ` half (`eq:P08-Sout`).**

    (2π)^d |𝒮ᵒᵘᵗ_α| ≤ P·Γ_m²·⟨t⟩²·‖Aρ_ε(t)‖·𝖤(t)²·∑_{0≠β≤α} C(α,β)·Σ^{(|β|)}·(1 + |α−β|) .

`eq:P08-Soutdef` reads `𝒮ᵒᵘᵗ_α = ∑_{0≠β≤α} C(α,β)·i^{|β|}·⟪B u_α, T_{π_β}B(v^{α−β}Lg)⟫`; the
triangle inequality, `|i^{|β|}| = 1` and `abs_inner_symbol_Sout_summand_le` at `γ = α−β` are the
whole proof.  `Tsymbol_velocityMul_Lg_split` supplies each summand's splitting from `eq:P08-vaLg`'s
conclusion at `α−β`.

The `β`-indexed families are `prop:P08-decomp`'s own: `ToutB β` is the weighted symbol image the
decomposition names, `vLg β`/`TvLg β`/`BvLg β` are `v^{α−β}Lg`, `T_{π_β}(v^{α−β}Lg)` and
`B(v^{α−β}Lg)`, and `w β`/`wj β j`/`Lw β`/`Dtw β` are the profiles `eq:P08-vaLg` is stated at.

Regime: the module's, at `|α| ≤ m`.  Every `β` in the punctured `Finset.Iic α` is nonzero, which is
`eq:P08-symbol-pays`'s hypothesis, and satisfies `β ≤ α`, which is what turns the truncated `ℕ`
difference into `OmegaConst`'s real one. -/
theorem abs_Sout_le {m : ℕ} {ε σ s lam C_W γW : ℝ} (hε : 0 < ε)
    (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (S : PacketCFourier d) (t : ℝ) (ht : 0 ≤ t)
    (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (hE : Summable fun ℓ : Fin d → ℤ => ‖fieldSymbol W ρ ℓ‖)
    (hrho : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2)
    (α : Fin d → ℕ) (hα : α ∈ multiIndexLeDeg d m)
    (f g uα Buα : CylinderL2 d d)
    (vLg TvLg BvLg w Lw BLw TBLw ToutB : (Fin d → ℕ) → CylinderL2 d d)
    (Dtw wj Fw BFw TBFw : (Fin d → ℕ) → Fin d → CylinderL2 d d)
    -- ▸ `ass:P08-R`(Rb), `def:P08-Seps` and the `𝖤`-family's finiteness
    (hφ : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff f k v‖))
    (hφm : ∀ k, AEStronglyMeasurable (fiberCoeff f k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hψ : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff g k v‖))
    (hψm : ∀ k, AEStronglyMeasurable (fiberCoeff g k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hSeps : ∀ (k : Fin d → ℤ) (ζ : EuclideanSpace ℝ (Fin d)),
      Background.srcFourier (fiberCoeff g k) ζ
        = ((sepsSymbol ε k ζ : ℝ) : ℂ) * Background.srcFourier (fiberCoeff f k) ζ)
    (hmemf : ∀ δ ∈ multiIndexLeDeg d m, ∀ k, MemLp (energyFamily σ lam s f δ k) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumf : ∀ δ ∈ multiIndexLeDeg d m, Summable fun k =>
      fiberL2 (energyFamily σ lam s f δ) k ^ 2)
    -- ▸ the naming equations
    (hu : (uα : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial α p.2 * (f : Cylinder d d → ℂ) p)
    (hw : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0),
      (w β : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
        fun p => velocityMonomial (α - β) p.2 * (g : Cylinder d d → ℂ) p)
    (hwj : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ∀ j,
      (wj β j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
        fun p => velocityMonomial ((α - β) - Pi.single j 1) p.2 * (g : Cylinder d d → ℂ) p)
    (hFw : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ∀ j,
      (Fw β j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
        fieldOfCoeff (fieldSymbol W ρ) (p.1 + torusShift (t • p.2)) j
          * (wj β j : Cylinder d d → ℂ) p)
    (hLw : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0),
      (Lw β : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
        ∑ j, fieldOfCoeff (fieldSymbol W ρ) (p.1 + torusShift (t • p.2)) j
          * (Dtw β j : Cylinder d d → ℂ) p)
    -- ▸ the coefficient relations
    (hBuα : IsWeightCoeff (σ + 1) lam s uα Buα)
    (hDtw : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), IsDtCoeff t (w β) (Dtw β))
    (hBLw : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0),
      IsWeightCoeff (σ + 1) lam s (Lw β) (BLw β))
    (hBFw : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ∀ j,
      IsWeightCoeff (σ + 1) lam s (Fw β j) (BFw β j))
    (hTBLw : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0),
      IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) (BLw β) (TBLw β))
    (hTBFw : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ∀ j,
      IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) (BFw β j) (TBFw β j))
    -- ▸ `eq:P08-vaLg` (item 71) at `γ = α − β`, as its conclusion; and the symbol before the weight
    (hstep : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0),
      BvLg β = BLw β - ∑ j : Fin d, (((α - β : Fin d → ℕ) j : ℕ) : ℂ) • BFw β j)
    (hTvLg : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0),
      IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) (vLg β) (TvLg β))
    (hBvLg : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0),
      IsWeightCoeff (σ + 1) lam s (vLg β) (BvLg β))
    (hToutB : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0),
      IsWeightCoeff (σ + 1) lam s (TvLg β) (ToutB β))
    -- ▸ `ass:P08-S`
    (hregBuα : ProfileSliceRegular d Buα)
    (hregDtw : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ∀ j, ProfileSliceRegular d (Dtw β j))
    (hregTBLw : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ProfileSliceRegular d (TBLw β))
    (hregwj : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ∀ j, ProfileSliceRegular d (wj β j))
    (hregTBFw : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ∀ j, ProfileSliceRegular d (TBFw β j))
    (hregBvLg : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ProfileSliceRegular d (BvLg β))
    (hregBLw : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ProfileSliceRegular d (BLw β))
    (hregBFw : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ∀ j, ProfileSliceRegular d (BFw β j))
    (hregToutB : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ProfileSliceRegular d (ToutB β))
    -- ▸ measurability
    (hmeasu : ∀ k, Measurable (srcCoeffIntegral d d uα k))
    (hmeasw : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ∀ k,
      Measurable (srcCoeffIntegral d d (w β) k))
    (hmeaswj : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ∀ (j : Fin d) (k : Fin d → ℤ),
      Measurable (srcCoeffIntegral d d (wj β j) k)) :
    (2 * Real.pi) ^ d * ‖calSout α Buα ToutB‖
      ≤ Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t ^ 2 * streamNormA σ lam s t ρ
          * Efun m σ lam s f ^ 2
          * ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
              (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j)
                * (1 + (∑ j, (α j - β j) : ℝ)) := by
  classical
  have h2pi : (0 : ℝ) ≤ (2 * Real.pi) ^ d := by positivity
  have hαm : (∑ j, α j) ≤ m := mem_multiIndexLeDeg.mp hα
  -- ▸ the per-`β` bound, in the shape the sum consumes
  have hbd : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0),
      (2 * Real.pi) ^ d * ‖(multiChoose α β : ℂ) * Complex.I ^ (∑ j, β j)
          * (inner ℂ Buα (ToutB β) : ℂ)‖
        ≤ (multiChoose α β : ℝ) * (SigmaConst d (∑ j, β j) * Pconst d s σ C_W
            * GammaConst d m ^ 2 * jbr t ^ 2 * streamNormA σ lam s t ρ * Efun m σ lam s f ^ 2
            * (1 + (∑ j, (α j - β j) : ℝ))) := by
    intro β hβmem
    obtain ⟨hβ0, hβle⟩ := (mem_erase_Iic_iff α β).mp hβmem
    have hβne : β ≠ 0 := fun hz => hβ0 (by rw [hz]; rfl)
    have hsub : (∑ j, (α - β : Fin d → ℕ) j) ≤ m :=
      le_trans (Finset.sum_le_sum fun j _ => Nat.sub_le (α j) (β j)) hαm
    have hsplit := Tsymbol_velocityMul_Lg_split β (α - β) (vLg β) (BvLg β) (TvLg β) (ToutB β)
      (BLw β) (TBLw β) (BFw β) (TBFw β) (hstep β hβmem) (hTvLg β hβmem) (hBvLg β hβmem)
      (hToutB β hβmem) (hTBLw β hβmem) (hTBFw β hβmem) (hregBvLg β hβmem) (hregBLw β hβmem)
      (hregBFw β hβmem) (hregToutB β hβmem) (hregTBLw β hβmem) (hregTBFw β hβmem)
    have hsummand := abs_inner_symbol_Sout_summand_le hε hσq hs0 hs1 hlam hC_W hγW S t ht W ρ
      hW hE hrho β hβne α (α - β) hα hsub f g uα Buα (w β) (Lw β) (BLw β) (TBLw β) (ToutB β)
      (Dtw β) (wj β) (Fw β) (BFw β) (TBFw β) hφ hφm hψ hψm hSeps hmemf hsumf hu
      (hw β hβmem) (hwj β hβmem) (hFw β hβmem) (hLw β hβmem) hBuα (hDtw β hβmem)
      (hBLw β hβmem) (hBFw β hβmem) (hTBLw β hβmem) (hTBFw β hβmem) hsplit hregBuα
      (hregDtw β hβmem) (hregTBLw β hβmem) (hregwj β hβmem) (hregTBFw β hβmem) hmeasu
      (hmeasw β hβmem) (hmeaswj β hβmem)
    have hcast : (∑ j, ((α - β : Fin d → ℕ) j : ℝ)) = (∑ j, (α j - β j) : ℝ) :=
      Finset.sum_congr rfl fun j _ => by rw [Pi.sub_apply, Nat.cast_sub (hβle j)]
    rw [hcast] at hsummand
    calc (2 * Real.pi) ^ d * ‖(multiChoose α β : ℂ) * Complex.I ^ (∑ j, β j)
            * (inner ℂ Buα (ToutB β) : ℂ)‖
        = (multiChoose α β : ℝ) * ((2 * Real.pi) ^ d * ‖(inner ℂ Buα (ToutB β) : ℂ)‖) := by
          rw [norm_mul, norm_multiChoose_mul_I_pow]; ring
      _ ≤ (multiChoose α β : ℝ) * (SigmaConst d (∑ j, β j) * Pconst d s σ C_W
            * GammaConst d m ^ 2 * jbr t ^ 2 * streamNormA σ lam s t ρ * Efun m σ lam s f ^ 2
            * (1 + (∑ j, (α j - β j) : ℝ))) :=
          mul_le_mul_of_nonneg_left hsummand (Nat.cast_nonneg _)
  -- ▸ the triangle inequality over the punctured index set
  calc (2 * Real.pi) ^ d * ‖calSout α Buα ToutB‖
      ≤ (2 * Real.pi) ^ d * ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
          ‖(multiChoose α β : ℂ) * Complex.I ^ (∑ j, β j)
            * (inner ℂ Buα (ToutB β) : ℂ)‖ :=
        mul_le_mul_of_nonneg_left (by rw [calSout]; exact norm_sum_le _ _) h2pi
    _ = ∑ β ∈ (Finset.Iic α).erase (fun _ => 0), (2 * Real.pi) ^ d
          * ‖(multiChoose α β : ℂ) * Complex.I ^ (∑ j, β j)
            * (inner ℂ Buα (ToutB β) : ℂ)‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ β ∈ (Finset.Iic α).erase (fun _ => 0), (multiChoose α β : ℝ)
          * (SigmaConst d (∑ j, β j) * Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t ^ 2
            * streamNormA σ lam s t ρ * Efun m σ lam s f ^ 2
            * (1 + (∑ j, (α j - β j) : ℝ))) := Finset.sum_le_sum hbd
    _ = Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t ^ 2 * streamNormA σ lam s t ρ
          * Efun m σ lam s f ^ 2
          * ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
              (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j)
                * (1 + (∑ j, (α j - β j) : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ => by ring

/-! ## `eq:P08-Sin` -/

/-- **Item 73b — `lem:P08-S`, the `𝒮ⁱⁿ` half (`eq:P08-Sin`).**

    (2π)^d |𝒮ⁱⁿ_α| ≤ P·Γ_m²·⟨t⟩²·‖Aρ_ε(t)‖·𝖤(t)²·∑_{0≠β≤α} C(α,β)·Σ^{(|β|)}·(1 + |α|) .

`eq:P08-Sindef` reads `𝒮ⁱⁿ_α = ∑_{0≠β≤α} C(α,β)·conj(i^{|β|})·⟪T_{π_β}B u_{α−β}, B(v^α Lg)⟫`.  The
weight is `(1 + |α|)` and not `(1 + |α−β|)`: `eq:P08-vaLg` is spent on the *second* slot, at
`γ = α`, and its data is therefore **shared across `β`** — only `u_{α−β}`, its weighting and the
symbol image `TinB β` are `β`-indexed.

`isMultCoeff_comm` moves `T_{π_β}` past `B` — `prop:P08-decomp` names `TinB β` as
`B(T_{π_β}u_{α−β})`, while `Main/Mismatch/Cores.lean` is stated at `T_{π_β}(B u_{α−β})` — which is
the source's "`B` is a Fourier multiplier", proved rather than absorbed.

Regime: the module's, at `|α| ≤ m`.  `β ≤ α` is spent only through `|α−β| ≤ m`, which
`Nat.sub_le` gives without it; `β ≠ 0` is `eq:P08-symbol-pays`'s hypothesis and is not optional. -/
theorem abs_Sin_le {m : ℕ} {ε σ s lam C_W γW : ℝ} (hε : 0 < ε)
    (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (S : PacketCFourier d) (t : ℝ) (ht : 0 ≤ t)
    (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (hE : Summable fun ℓ : Fin d → ℤ => ‖fieldSymbol W ρ ℓ‖)
    (hrho : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2)
    (α : Fin d → ℕ) (hα : α ∈ multiIndexLeDeg d m)
    (f g wα Lwα BLwα BvaLg : CylinderL2 d d)
    (uu Buu Tin TinB : (Fin d → ℕ) → CylinderL2 d d)
    (Dtwα wj Fw BFw : Fin d → CylinderL2 d d)
    -- ▸ `ass:P08-R`(Rb), `def:P08-Seps` and the `𝖤`-family's finiteness
    (hφ : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff f k v‖))
    (hφm : ∀ k, AEStronglyMeasurable (fiberCoeff f k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hψ : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff g k v‖))
    (hψm : ∀ k, AEStronglyMeasurable (fiberCoeff g k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hSeps : ∀ (k : Fin d → ℤ) (ζ : EuclideanSpace ℝ (Fin d)),
      Background.srcFourier (fiberCoeff g k) ζ
        = ((sepsSymbol ε k ζ : ℝ) : ℂ) * Background.srcFourier (fiberCoeff f k) ζ)
    (hmemf : ∀ δ ∈ multiIndexLeDeg d m, ∀ k, MemLp (energyFamily σ lam s f δ k) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumf : ∀ δ ∈ multiIndexLeDeg d m, Summable fun k =>
      fiberL2 (energyFamily σ lam s f δ) k ^ 2)
    -- ▸ the naming equations
    (hu : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0),
      (uu (α - β) : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
        fun p => velocityMonomial (α - β) p.2 * (f : Cylinder d d → ℂ) p)
    (hwα : (wα : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial α p.2 * (g : Cylinder d d → ℂ) p)
    (hwj : ∀ j, (wj j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial (α - Pi.single j 1) p.2 * (g : Cylinder d d → ℂ) p)
    (hFw : ∀ j, (Fw j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      fieldOfCoeff (fieldSymbol W ρ) (p.1 + torusShift (t • p.2)) j
        * (wj j : Cylinder d d → ℂ) p)
    (hLwα : (Lwα : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      ∑ j, fieldOfCoeff (fieldSymbol W ρ) (p.1 + torusShift (t • p.2)) j
        * (Dtwα j : Cylinder d d → ℂ) p)
    -- ▸ the coefficient relations, and `eq:P08-vaLg` (item 71) at `γ = α`
    (hBuu : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0),
      IsWeightCoeff (σ + 1) lam s (uu (α - β)) (Buu (α - β)))
    (hTin : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0),
      IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) (uu (α - β)) (Tin β))
    (hTinB : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0),
      IsWeightCoeff (σ + 1) lam s (Tin β) (TinB β))
    (hDtwα : IsDtCoeff t wα Dtwα) (hBLwα : IsWeightCoeff (σ + 1) lam s Lwα BLwα)
    (hBFw : ∀ j, IsWeightCoeff (σ + 1) lam s (Fw j) (BFw j))
    (hstep : BvaLg = BLwα - ∑ j : Fin d, (α j : ℂ) • BFw j)
    -- ▸ `ass:P08-S`
    (hregTinB : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ProfileSliceRegular d (TinB β))
    (hregDtwα : ∀ j, ProfileSliceRegular d (Dtwα j))
    (hregBLwα : ProfileSliceRegular d BLwα)
    (hregwj : ∀ j, ProfileSliceRegular d (wj j))
    (hregBFw : ∀ j, ProfileSliceRegular d (BFw j))
    -- ▸ measurability
    (hmeasu : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ∀ k,
      Measurable (srcCoeffIntegral d d (uu (α - β)) k))
    (hmeaswα : ∀ k, Measurable (srcCoeffIntegral d d wα k))
    (hmeaswj : ∀ (j : Fin d) (k : Fin d → ℤ), Measurable (srcCoeffIntegral d d (wj j) k)) :
    (2 * Real.pi) ^ d * ‖calSin α TinB BvaLg‖
      ≤ Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t ^ 2 * streamNormA σ lam s t ρ
          * Efun m σ lam s f ^ 2
          * ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
              (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j)
                * (1 + (∑ j, α j : ℝ)) := by
  classical
  have h2pi : (0 : ℝ) ≤ (2 * Real.pi) ^ d := by positivity
  have hαm : (∑ j, α j) ≤ m := mem_multiIndexLeDeg.mp hα
  have hbd : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0),
      (2 * Real.pi) ^ d * ‖(multiChoose α β : ℂ)
          * (starRingEnd ℂ) (Complex.I ^ (∑ j, β j)) * (inner ℂ (TinB β) BvaLg : ℂ)‖
        ≤ (multiChoose α β : ℝ) * (SigmaConst d (∑ j, β j) * Pconst d s σ C_W
            * GammaConst d m ^ 2 * jbr t ^ 2 * streamNormA σ lam s t ρ * Efun m σ lam s f ^ 2
            * (1 + (∑ j, α j : ℝ))) := by
    intro β hβmem
    obtain ⟨hβ0, hβle⟩ := (mem_erase_Iic_iff α β).mp hβmem
    have hβne : β ≠ 0 := fun hz => hβ0 (by rw [hz]; rfl)
    have hδ : (α - β : Fin d → ℕ) ∈ multiIndexLeDeg d m :=
      mem_multiIndexLeDeg.mpr
        (le_trans (Finset.sum_le_sum fun j _ => Nat.sub_le (α j) (β j)) hαm)
    have hcomm : IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ))
        (Buu (α - β)) (TinB β) :=
      isMultCoeff_comm (hTin β hβmem) (hBuu β hβmem) (hTinB β hβmem)
    have hsummand := abs_inner_symbol_Sin_summand_le hε hσq hs0 hs1 hlam hC_W hγW S t ht W ρ
      hW hE hrho β hβne α (α - β) hαm hδ f g (uu (α - β)) (Buu (α - β)) (TinB β) wα Lwα BLwα
      BvaLg Dtwα wj Fw BFw hφ hφm hψ hψm hSeps hmemf hsumf (hu β hβmem) hwα hwj hFw hLwα
      (hBuu β hβmem) hcomm hDtwα hBLwα hBFw hstep (hregTinB β hβmem) hregDtwα hregBLwα hregwj
      hregBFw (hmeasu β hβmem) hmeaswα hmeaswj
    calc (2 * Real.pi) ^ d * ‖(multiChoose α β : ℂ)
            * (starRingEnd ℂ) (Complex.I ^ (∑ j, β j)) * (inner ℂ (TinB β) BvaLg : ℂ)‖
        = (multiChoose α β : ℝ) * ((2 * Real.pi) ^ d * ‖(inner ℂ (TinB β) BvaLg : ℂ)‖) := by
          rw [norm_mul, norm_multiChoose_mul_conj_I_pow]; ring
      _ ≤ (multiChoose α β : ℝ) * (SigmaConst d (∑ j, β j) * Pconst d s σ C_W
            * GammaConst d m ^ 2 * jbr t ^ 2 * streamNormA σ lam s t ρ * Efun m σ lam s f ^ 2
            * (1 + (∑ j, α j : ℝ))) :=
          mul_le_mul_of_nonneg_left hsummand (Nat.cast_nonneg _)
  calc (2 * Real.pi) ^ d * ‖calSin α TinB BvaLg‖
      ≤ (2 * Real.pi) ^ d * ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
          ‖(multiChoose α β : ℂ) * (starRingEnd ℂ) (Complex.I ^ (∑ j, β j))
            * (inner ℂ (TinB β) BvaLg : ℂ)‖ :=
        mul_le_mul_of_nonneg_left (by rw [calSin]; exact norm_sum_le _ _) h2pi
    _ = ∑ β ∈ (Finset.Iic α).erase (fun _ => 0), (2 * Real.pi) ^ d
          * ‖(multiChoose α β : ℂ) * (starRingEnd ℂ) (Complex.I ^ (∑ j, β j))
            * (inner ℂ (TinB β) BvaLg : ℂ)‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ β ∈ (Finset.Iic α).erase (fun _ => 0), (multiChoose α β : ℝ)
          * (SigmaConst d (∑ j, β j) * Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t ^ 2
            * streamNormA σ lam s t ρ * Efun m σ lam s f ^ 2
            * (1 + (∑ j, α j : ℝ))) := Finset.sum_le_sum hbd
    _ = Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t ^ 2 * streamNormA σ lam s t ρ
          * Efun m σ lam s f ^ 2
          * ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
              (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j)
                * (1 + (∑ j, α j : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ => by ring

end

end LandauDamping.Nonlinear
