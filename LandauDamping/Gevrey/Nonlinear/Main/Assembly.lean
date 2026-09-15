import Mathlib
import LandauDamping.Gevrey.Nonlinear.Main.Functionals

/-!
# P08 slice 11d — Steps 2–5 of `thm:P08-main`'s proof, as real arithmetic

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, the proof of `thm:P08-main` (tex
2162–2200).  Two theorems, both **pure real arithmetic**: no measure theory, no `ℝ≥0∞`, no
`CylinderL2`, no coefficient identity.  That is the point of splitting them out — Step 3's
comparison against `eq:P08-Omega` is the one place `thm:P08-main` uses the *definition* of `Ω_m`,
and keeping it a separate theorem is what lets it be audited against the tex line by line.

## Step 3, and the only inequality it spends

Per multi-index `α`, `prop:P08-decomp` gives `𝒯_α = 𝒞_α − 𝒱_α − 𝒮ⁱⁿ_α + 𝒮ᵒᵘᵗ_α`.  Feeding the four
bounds of `cor:P08-maincomm`, `lem:P08-V` and `lem:P08-S` into the triangle inequality leaves the
bracket

    |α| + ∑_{0 ≠ β ≤ α} C(α,β)·Σ^{(|β|)}·(1 + |α|)
        + ∑_{0 ≠ β ≤ α} C(α,β)·Σ^{(|β|)}·(1 + |α−β|)

multiplying `P·Γ_m²·⟨t⟩²·‖Aρ_ε(t)‖·𝖤(t)²`.  The two `β`-sums merge termwise into
`∑_β C(α,β)Σ^{(|β|)}(2 + |α| + |α−β|)` — the blueprint's math-check verified this with residual
exactly `0` — and the whole bracket is then at most `Ω_m` by `le_OmegaConst`, which is
`eq:P08-Omega` at its defining maximum.  The **only** other inequality spent is the source's own
`⟨t⟩ ≤ ⟨t⟩²` (`one_le_jbr`), used once, on `lem:P08-V`'s term.

## Step 5, and the size of `C_♯`

Summing over the `N_m` multi-indices of degree `≤ m` costs one factor `N_m`
(`Finset.sum_le_card_nsmul`), and converting `𝖤(t)²` into `∑_{|β| ≤ m}‖F_β‖²` and `𝖣₁(t)²` into
`𝖣(t)` costs a second (`Efun_sq_le`, `Dfun1_sq_le`, which are one Cauchy–Schwarz at two families).

⚠️ **So `C_♯ = N_m²·Γ_m²·(M₁ + P·Ω_m)` and `C_♭ = N_m²·Γ_m²·M₂`, with `N_m` squared.**  That is what
`Nonlinear/Constants.lean` defines and what this module proves; the approved blueprint's sketch for
this step reads as if a single `N_m` were involved, and a reader sizing the constant from it would
be short one factor.  `N_m` enters *twice* and for two different reasons — once as the cardinality
of the index set, once through `eq:P08-D1`'s Cauchy–Schwarz — and both are visible in the proof
below.

## The `(2π)^d` travels as an opaque nonnegative scalar

Every bound in §8.5 carries the repository↔source pairing normalization `(2π)^d` on its left
(`plancherel_inner_sourceNormalized`).  Rather than hard-code it, both theorems here take a scalar
`c` with `0 ≤ c` multiplying each norm; `thm:P08-main` instantiates `c = (2 * Real.pi) ^ d`.  This
is a strict generalization of the approved blueprint's shape, it keeps the arithmetic layer free of
the normalization question entirely, and at `c = 1` the statements are the source's displays
verbatim.

## Regime

Every `d`, `m`, `α` with `|α| ≤ m`; `0 < s`, `0 ≤ σ`, `0 < C_W` (only to sign `M₁`, `M₂` and `P`),
`0 ≤ λ`, `0 ≤ ‖Aρ_ε(t)‖`, `0 ≤ c`.  `0 ≤ 𝖤(t)` and `0 ≤ 𝖣₁(t)` are **not** needed — both occur
only squared.  No `LDParameters`, hence no `m > d/2`,
no `s > 1/3`, no `b > 6`, no Penrose condition and no smallness.  **No hypothesis on `t`** — the
`⟨t⟩ ≤ ⟨t⟩²` step needs only `1 ≤ ⟨t⟩`, which holds at every real `t`.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: the proof of `thm:P08-main`, Steps 2–5
(`eq:P08-step2C`, `eq:P08-step3err`), with `eq:P08-Omega`, `eq:P08-Csharp` and `eq:P08-D1`.
-/

namespace LandauDamping.Nonlinear

open CylinderFourier MultiIndex GaussianSymbol

variable {d : ℕ}

/-! ## Item 74.1 — Steps 2–4, the per-`α` assembly -/

/-- **The two `β`-sums of Step 3 merge into `eq:P08-Omega`'s bracket.**

`(1 + |α−β|)` is `𝒮ᵒᵘᵗ`'s weight and `(1 + |α|)` is `𝒮ⁱⁿ`'s; added termwise they give
`(2 + |α| + |α−β|)`, which is exactly the factor `OmegaConst` carries.  Stated separately because
it is the arithmetic identity the blueprint's math-check verified with residual `0`, and because
`le_OmegaConst` is stated at that merged form.

Regime: every `d`, `α`, and every finite index set. -/
theorem sum_Sin_add_sum_Sout_eq (α : Fin d → ℕ) :
    (∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
        (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j) * (1 + (∑ j, α j : ℝ)))
      + ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
          (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j) * (1 + (∑ j, (α j - β j) : ℝ))
      = ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
          (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j)
            * (2 + (∑ j, α j : ℝ) + (∑ j, (α j - β j) : ℝ)) := by
  classical
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun β _ => by ring

/-- **Steps 2–4 of `thm:P08-main`'s proof, per multi-index** (tex 2162–2175).

Given the decomposition `𝒯_α = 𝒞_α − 𝒱_α − 𝒮ⁱⁿ_α + 𝒮ᵒᵘᵗ_α` (`prop:P08-decomp`) and the four
bounds of `cor:P08-maincomm`, `lem:P08-V` and `lem:P08-S`, the triangle inequality and
`eq:P08-Omega` give

    c|𝒯_α| ≤ Γ_m²(M₁ + P·Ω_m)·⟨t⟩²·A·E₁² + Γ_m²·M₂·λ·⟨t⟩^{2−κ}·A·D₁² ,

with `κ = σ − q`.  `A`, `E₁`, `D₁` stand for `‖Aρ_ε(t)‖`, `𝖤(t)` and `𝖣₁(t)`; they are free
nonnegative reals here, since **nothing in this step is about what they are**.

The only inequalities spent are `⟨t⟩ ≤ ⟨t⟩²` on `𝒱_α`'s term and `le_OmegaConst`.  Pure real
arithmetic: no measure theory, no `ℝ≥0∞`, no `toReal`.

**`0 ≤ E₁` and `0 ≤ D₁` are deliberately absent**, on item 37's precedent: `E₁` and `D₁` occur only
squared, so the statement holds for every real value of each.  Both instances used
(`Efun`, `Dfun1`) are nonnegative anyway, and nothing downstream is weakened. -/
theorem abs_T_le_of_terms {m : ℕ} (s σ C_W lam t c : ℝ) (hC_W : 0 ≤ C_W) (hc : 0 ≤ c)
    (α : Fin d → ℕ) (hα : (∑ j, α j) ≤ m) (A E1 D1 : ℝ) (hA : 0 ≤ A)
    (T C V Sin Sout : ℂ) (hdec : T = C - V - Sin + Sout)
    (hC : c * ‖C‖ ≤ GammaConst d m ^ 2 * (M1 d s σ C_W * jbr t ^ 2 * A * E1 ^ 2
        + M2 d s σ C_W * lam * jbr t ^ (2 - (σ - (qOrder d : ℝ))) * A * D1 ^ 2))
    (hV : c * ‖V‖ ≤ (∑ j, α j : ℝ) * Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t * A * E1 ^ 2)
    (hSin : c * ‖Sin‖ ≤ Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t ^ 2 * A * E1 ^ 2
        * ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
            (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j) * (1 + (∑ j, α j : ℝ)))
    (hSout : c * ‖Sout‖ ≤ Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t ^ 2 * A * E1 ^ 2
        * ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
            (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j)
              * (1 + (∑ j, (α j - β j) : ℝ))) :
    c * ‖T‖
      ≤ GammaConst d m ^ 2 * (M1 d s σ C_W + Pconst d s σ C_W * OmegaConst d m)
            * jbr t ^ 2 * A * E1 ^ 2
        + GammaConst d m ^ 2 * M2 d s σ C_W * lam
            * jbr t ^ (2 - (σ - (qOrder d : ℝ))) * A * D1 ^ 2 := by
  classical
  have hP : (0 : ℝ) ≤ Pconst d s σ C_W := Pconst_nonneg hC_W
  have hΓ : (0 : ℝ) ≤ GammaConst d m ^ 2 := sq_nonneg _
  have hjb1 : (1 : ℝ) ≤ jbr t := one_le_jbr t
  have hjb0 : (0 : ℝ) ≤ jbr t := (jbr_pos t).le
  have hjbsq : jbr t ≤ jbr t ^ 2 := by nlinarith [hjb1, hjb0]
  -- ▸ the common factor of the three error terms
  set Q : ℝ := Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t ^ 2 * A * E1 ^ 2 with hQdef
  have hQ0 : (0 : ℝ) ≤ Q := by
    rw [hQdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hP hΓ) (pow_nonneg hjb0 2)) hA)
      (sq_nonneg E1)
  -- ▸ `lem:P08-V`'s single `⟨t⟩` is bought up to `⟨t⟩²`; this is the source's own step
  have hVQ : (∑ j, α j : ℝ) * Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t * A * E1 ^ 2
      ≤ (∑ j, α j : ℝ) * Q := by
    have hK : (0 : ℝ) ≤ (∑ j, α j : ℝ) * Pconst d s σ C_W * GammaConst d m ^ 2 * A * E1 ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (Finset.sum_nonneg fun j _ => Nat.cast_nonneg (α j)) hP) hΓ) hA) (sq_nonneg E1)
    calc (∑ j, α j : ℝ) * Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t * A * E1 ^ 2
        = ((∑ j, α j : ℝ) * Pconst d s σ C_W * GammaConst d m ^ 2 * A * E1 ^ 2) * jbr t := by ring
      _ ≤ ((∑ j, α j : ℝ) * Pconst d s σ C_W * GammaConst d m ^ 2 * A * E1 ^ 2) * jbr t ^ 2 :=
          mul_le_mul_of_nonneg_left hjbsq hK
      _ = (∑ j, α j : ℝ) * Q := by rw [hQdef]; ring
  -- ▸ Step 3: the three error terms against `eq:P08-Omega`'s defining maximum
  have hbracket : (∑ j, α j : ℝ)
        + (∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
            (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j) * (1 + (∑ j, α j : ℝ)))
        + ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
            (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j) * (1 + (∑ j, (α j - β j) : ℝ))
      ≤ OmegaConst d m := by
    rw [add_assoc, sum_Sin_add_sum_Sout_eq α]
    exact le_OmegaConst α hα
  have herr : (∑ j, α j : ℝ) * Q
        + Q * (∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
            (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j) * (1 + (∑ j, α j : ℝ)))
        + Q * ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
            (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j) * (1 + (∑ j, (α j - β j) : ℝ))
      ≤ Q * OmegaConst d m := by
    calc (∑ j, α j : ℝ) * Q
          + Q * (∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
              (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j) * (1 + (∑ j, α j : ℝ)))
          + Q * ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
              (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j) * (1 + (∑ j, (α j - β j) : ℝ))
        = Q * ((∑ j, α j : ℝ)
            + (∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
                (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j) * (1 + (∑ j, α j : ℝ)))
            + ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
                (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j)
                  * (1 + (∑ j, (α j - β j) : ℝ))) := by ring
      _ ≤ Q * OmegaConst d m := mul_le_mul_of_nonneg_left hbracket hQ0
  -- ▸ the triangle inequality on `eq:P08-decomp`
  have htri : ‖T‖ ≤ ‖C‖ + ‖V‖ + ‖Sin‖ + ‖Sout‖ := by
    rw [hdec]
    have h1 : ‖C - V - Sin + Sout‖ ≤ ‖C - V - Sin‖ + ‖Sout‖ := norm_add_le _ _
    have h2 : ‖C - V - Sin‖ ≤ ‖C - V‖ + ‖Sin‖ := norm_sub_le _ _
    have h3 : ‖C - V‖ ≤ ‖C‖ + ‖V‖ := norm_sub_le _ _
    linarith
  have hsplit : c * ‖T‖ ≤ c * ‖C‖ + c * ‖V‖ + c * ‖Sin‖ + c * ‖Sout‖ := by
    have := mul_le_mul_of_nonneg_left htri hc
    linarith [this]
  -- ▸ assemble
  have hfin : c * ‖T‖ ≤ GammaConst d m ^ 2 * (M1 d s σ C_W * jbr t ^ 2 * A * E1 ^ 2
        + M2 d s σ C_W * lam * jbr t ^ (2 - (σ - (qOrder d : ℝ))) * A * D1 ^ 2)
      + Q * OmegaConst d m := by
    have hVQ' := le_trans hV hVQ
    linarith [hsplit, hC, hVQ', hSin, hSout, herr]
  refine le_trans hfin (le_of_eq ?_)
  rw [hQdef]
  ring

/-! ## Item 74.2 — Step 5, the sum over the `N_m` multi-indices -/

/-- **Step 5 of `thm:P08-main`'s proof.**  Summing the per-`α` bound over
`{α : |α| ≤ m}` and converting `𝖤(t)²` and `𝖣₁(t)²` by `eq:P08-D1`:

    c|∑_{|α| ≤ m} 𝒯_α| ≤ C_♯·⟨t⟩²·A·∑_{|β| ≤ m}‖F_β‖² + C_♭·λ·⟨t⟩^{2−κ}·A·𝖣(t) .

⚠️ **`N_m` enters twice, and that is why `C_♯` carries `N_m²`.**  Once as the cardinality of the
index set (`Finset.sum_le_card_nsmul`), once through `eq:P08-D1`'s Cauchy–Schwarz
(`Efun_sq_le`, `Dfun1_sq_le`).  `Csharp d m s σ C_W = N_m²·Γ_m²·(M₁ + P·Ω_m)` and
`Cflat d m s σ C_W = N_m²·Γ_m²·M₂`, exactly as `Nonlinear/Constants.lean` defines them.

Pure real arithmetic; `A` is a free nonnegative real.  `0 < s`, `0 ≤ σ`, `0 < C_W` are spent only
on the signs of `M₁` and `M₂`, and `0 ≤ λ` only on the sign of the dissipation term. -/
theorem sum_abs_T_le_of_perAlpha {m : ℕ} {s σ C_W lam t c : ℝ}
    (hs0 : 0 < s) (hσ : 0 ≤ σ) (hC_W : 0 < C_W) (hlam : 0 ≤ lam) (hc : 0 ≤ c)
    (A : ℝ) (hA : 0 ≤ A) (f : CylinderL2 d d) (T : (Fin d → ℕ) → ℂ)
    (hT : ∀ α ∈ multiIndexLeDeg d m, c * ‖T α‖
      ≤ GammaConst d m ^ 2 * (M1 d s σ C_W + Pconst d s σ C_W * OmegaConst d m)
            * jbr t ^ 2 * A * Efun m σ lam s f ^ 2
        + GammaConst d m ^ 2 * M2 d s σ C_W * lam
            * jbr t ^ (2 - (σ - (qOrder d : ℝ))) * A * Dfun1 m σ lam s f ^ 2) :
    c * ‖∑ α ∈ multiIndexLeDeg d m, T α‖
      ≤ Csharp d m s σ C_W * jbr t ^ 2 * A * Fsq m σ lam s f
        + Cflat d m s σ C_W * lam * jbr t ^ (2 - (σ - (qOrder d : ℝ))) * A
            * Dfun m σ lam s f := by
  classical
  have hΓ : (0 : ℝ) ≤ GammaConst d m ^ 2 := sq_nonneg _
  have hP : (0 : ℝ) ≤ Pconst d s σ C_W := Pconst_nonneg hC_W.le
  have hΩ : (0 : ℝ) ≤ OmegaConst d m := OmegaConst_nonneg d m
  have hM1 : (0 : ℝ) ≤ M1 d s σ C_W := (M1_pos hs0 hσ hC_W).le
  have hM2 : (0 : ℝ) ≤ M2 d s σ C_W := (M2_pos hs0 hσ hC_W).le
  have hjb0 : (0 : ℝ) ≤ jbr t := (jbr_pos t).le
  have hNm : ((multiIndexLeDeg d m).card : ℝ) = (Nm d m : ℝ) := by rw [Nm]
  -- ▸ the triangle inequality and the counting bound
  have hcard : c * ‖∑ α ∈ multiIndexLeDeg d m, T α‖
      ≤ (Nm d m : ℝ) * (GammaConst d m ^ 2
            * (M1 d s σ C_W + Pconst d s σ C_W * OmegaConst d m)
            * jbr t ^ 2 * A * Efun m σ lam s f ^ 2
          + GammaConst d m ^ 2 * M2 d s σ C_W * lam
            * jbr t ^ (2 - (σ - (qOrder d : ℝ))) * A * Dfun1 m σ lam s f ^ 2) := by
    have hnorm : ‖∑ α ∈ multiIndexLeDeg d m, T α‖ ≤ ∑ α ∈ multiIndexLeDeg d m, ‖T α‖ :=
      norm_sum_le _ _
    have h1 : c * ‖∑ α ∈ multiIndexLeDeg d m, T α‖ ≤ ∑ α ∈ multiIndexLeDeg d m, c * ‖T α‖ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hnorm hc
    refine le_trans h1 ?_
    have h2 := Finset.sum_le_card_nsmul (multiIndexLeDeg d m) (fun α => c * ‖T α‖) _ hT
    rw [nsmul_eq_mul, hNm] at h2
    exact h2
  refine le_trans hcard ?_
  -- ▸ `eq:P08-D1` at the two families, and `C_♯`/`C_♭` assembled
  have hE := Efun_sq_le (d := d) m σ lam s f
  have hD := Dfun1_sq_le (d := d) m σ lam s f
  have hcoefE : (0 : ℝ) ≤ (Nm d m : ℝ) * (GammaConst d m ^ 2
      * (M1 d s σ C_W + Pconst d s σ C_W * OmegaConst d m) * jbr t ^ 2 * A) :=
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg hΓ (by nlinarith [hM1, hP, hΩ]))
        (pow_nonneg hjb0 2)) hA)
  have hcoefD : (0 : ℝ) ≤ (Nm d m : ℝ) * (GammaConst d m ^ 2 * M2 d s σ C_W * lam
      * jbr t ^ (2 - (σ - (qOrder d : ℝ))) * A) :=
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hΓ hM2) hlam)
        (Real.rpow_nonneg hjb0 _)) hA)
  have hE' := mul_le_mul_of_nonneg_left hE hcoefE
  have hD' := mul_le_mul_of_nonneg_left hD hcoefD
  have hCs : Csharp d m s σ C_W
      = (Nm d m : ℝ) ^ 2 * GammaConst d m ^ 2
        * (M1 d s σ C_W + Pconst d s σ C_W * OmegaConst d m) := rfl
  have hCf : Cflat d m s σ C_W
      = (Nm d m : ℝ) ^ 2 * GammaConst d m ^ 2 * M2 d s σ C_W := rfl
  rw [hCs, hCf]
  nlinarith [hE', hD']

end LandauDamping.Nonlinear
