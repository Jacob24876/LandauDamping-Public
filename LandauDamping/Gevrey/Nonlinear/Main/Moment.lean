import Mathlib
import LandauDamping.Gevrey.Nonlinear.Algebraic
import LandauDamping.Gevrey.Nonlinear.Estimates
import LandauDamping.Gevrey.Nonlinear.Main.Functionals

/-!
# P08 slice 11b — `lem:P08-V` (`eq:P08-V`), the moment-drop term

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, `lem:P08-V`.

`𝒱_α = ∑_j α_j ⟪B w_α, B(𝓕_{ε,j} w_{α−e_j})⟫` is the term the Leibniz rule of `eq:P08-leibniz`
produces when `v^α` is commuted past the transport operator `L`. It is the **easiest** of the three
error terms: no symbol derivative, no `𝒟ₜ` factor, and therefore no `⟨t⟩²` — it pays a single
`⟨t⟩`, which is `lem:P08-T0`'s.

## The proof, and where each hypothesis is spent

Per component `j`, `abs_inner_field_mul_le` is the whole estimate:

1. `lem:P08-isometry` in pairing form (`twoPiPow_mul_enorm_inner_le_tsum_lintegral`) turns
   `(2π)^d|⟪Bw₁, BFw₂⟫|` into `∑'_k ∫⁻ |B ŵ₁(X)|·|\widehat{BFw₂}(X)|`;
2. `eq:P08-prodfourier2` (`PacketCFourier.prod_plain`) reads the second coefficient as the shifted
   convolution `∑'_ℓ Ê_j(ℓ)·ŵ₂(Y)`;
3. `|Ê_j(ℓ)| ≤ |Ê(ℓ)|` (`norm_fieldSymbol_coord_le`) replaces the component by the vector, which
   is what `lem:P08-T0` is stated at;
4. `lintegral_tsum` exchanges the `ℓ`-sum with the `η`-integral — the one measurability obligation,
   discharged by `measurable_fieldMajorant`;
5. `lem:P08-T0` (`trilinear_T0`) closes it, with constant `P·⟨t⟩`.

Then item 37 (`lem:P08-vSeps-norm`), through `Main/Functionals.lean`'s two composites, converts
each `‖B ŵ_γ‖` into `Γ_m·𝖤(t)`, once at `γ = α` and once at `γ = α − e_j`.

## The `(2π)^d` on the left is the repository↔source normalization

Inherited verbatim from `cor:P08-maincomm`: the repository's `CylinderL2` pairing is the
mass-one-torus inner product while the source's `⟪·,·⟫` and `eq:P08-normnotation`'s norms are
source-normalized, and `plancherel_inner_sourceNormalized` is the conversion. Both sides of every
display below are in one normalization, so no constant is hidden. **Audit 6's caveat travels with
it:** that lemma carries `(2π)^n`, and the `d` here is correct only because P08 runs at `n = d`.

## `α − e_j` is truncated `ℕ` subtraction, and no case split is needed

`wj j` names `v^{α − e_j} g` with `α − Pi.single j 1` in `ℕ`, so at `α_j = 0` it is `v^α g` — a junk
value. It is harmless: the coefficient `(α j : ℂ)` is then `0` and multiplies the term away, and
`∑ i, (α − Pi.single j 1) i ≤ ∑ i, α i ≤ m` holds regardless (`Nat.sub_le`), so item 37 applies at
**every** `j`. `Nonlinear.calV_eq_filter` is the fidelity twin recording that the tex's
`∑_{j : α_j ≥ 1}` is the same number; it is already proved and is not restated here.

## Regime

`ass:P08-params` (`q ≤ σ`, `0 < s < 1`, `0 ≤ λ`), `ass:P08-W` (`0 < C_W`, `1 ≤ γ_W`, the mode bound
off the zero mode), `0 ≤ t`, `0 < ε`, `|α| ≤ m`, `ass:P08-S` as `ProfileSliceRegular`, and
`ass:P08-R`(Rb) as the velocity-moment integrability of the two profiles together with the
`𝖤`-family's own finiteness. **No `LDParameters`**, hence no `m > d/2`, no `s > 1/3`, no `b > 6`,
no Penrose condition and no smallness.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `lem:P08-V` (`eq:P08-V`), and inside its
proof the displayed pairing bound (tex 1995–2005), `eq:P08-T0`, `eq:P08-prodfourier2`.
-/

namespace LandauDamping.Nonlinear

open MeasureTheory CylinderFourier FieldTrace LandauDamping.Background MultiIndex
open scoped ENNReal ComplexConjugate

noncomputable section

variable {d : ℕ}

/-! ## The `ℓ`-summand majorant of `lem:P08-V`'s proof -/

/-- **`lem:P08-T0`'s integrand, named.** With `X = (k,η)`, `Y = (k−ℓ, η−tℓ)` and
`B = sobolevGevreyWeight (σ+1) λ s`,

    B(X)|ĥ₁(X)| · B(X)|Ê_ε(t,ℓ)| · |ĥ₂(Y)| ,

which is the summand of `eq:P08-T0`'s left-hand side character for character. It is given a name
here for one reason: `lintegral_tsum` needs a measurable function of `η` at fixed `(k, ℓ)`, and
`measurable_fieldMajorant` is that hypothesis discharged once instead of inline. -/
def fieldMajorant (σ lam s t : ℝ) (W ρ : (Fin d → ℤ) → ℂ)
    (h₁ h₂ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) (k l : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ennGevreyMajorant (σ + 1) lam s h₁ k η
    * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖fieldSymbol W ρ l‖ₑ)
    * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ

/-- The majorant is measurable in the velocity frequency, mode pair by mode pair — what licenses the
exchange of the `ℓ`-sum with the `η`-integral. Its only input is the source's own measurability of
the two coefficient families. -/
theorem measurable_fieldMajorant (σ lam s t : ℝ) (W ρ : (Fin d → ℤ) → ℂ)
    {h₁ h₂ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hh₁ : ∀ k, Measurable (h₁ k)) (hh₂ : ∀ k, Measurable (h₂ k)) (k l : Fin d → ℤ) :
    Measurable (fieldMajorant σ lam s t W ρ h₁ h₂ k l) := by
  refine ((measurable_ennGevreyMajorant _ _ _ (hh₁ k)).mul ?_).mul
    (((hh₂ (k - l)).comp (measurable_id.sub_const _)).enorm)
  exact ((measurable_sobolevGevreyWeight (σ + 1) lam s k).ennreal_ofReal).mul measurable_const

/-- **The summand bound.** The `ℓ`-summand of `lem:P08-V`'s pairing integrand, weighted by the first
factor `|B(X)ĥ₁(X)|`, is at most `fieldMajorant`. The only inequality spent is
`|Ê_j(ℓ)| ≤ |Ê(ℓ)|`; everything else is a rearrangement.

Regime: every `(σ, λ, s, t)`, every `(j, k, ℓ, η)`, every pair of coefficient families. -/
theorem enorm_mul_enorm_field_summand_le (σ lam s t : ℝ) (W ρ : (Fin d → ℤ) → ℂ) (j : Fin d)
    (h₁ h₂ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) (k l : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ) * h₁ k η‖ₑ
        * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
            * ‖fieldSymbol W ρ l j * h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      ≤ fieldMajorant σ lam s t W ρ h₁ h₂ k l η := by
  have hw : ‖((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ)‖ₑ
      = ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) := by
    rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _)]
  have h1 : ‖((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ) * h₁ k η‖ₑ
      = ennGevreyMajorant (σ + 1) lam s h₁ k η := by
    rw [ennGevreyMajorant_eq_ofReal_weight, enorm_mul, hw]
  have hj : ‖fieldSymbol W ρ l j‖ₑ ≤ ‖fieldSymbol W ρ l‖ₑ := by
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (norm_fieldSymbol_coord_le W ρ l j)
  rw [fieldMajorant, h1, enorm_mul]
  calc ennGevreyMajorant (σ + 1) lam s h₁ k η
        * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
            * (‖fieldSymbol W ρ l j‖ₑ * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ))
      = ennGevreyMajorant (σ + 1) lam s h₁ k η
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖fieldSymbol W ρ l j‖ₑ)
          * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ := by ring
    _ ≤ ennGevreyMajorant (σ + 1) lam s h₁ k η
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖fieldSymbol W ρ l‖ₑ)
          * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ :=
        mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl hj)) le_rfl

/-! ## The `[0,∞]` → `ℝ` conversion of §8.5, once -/

/-- **The packet's second `ℝ≥0∞ → ℝ` conversion point, factored.**

Whenever the two coefficient fields of a pairing have their pointwise modulus product dominated by
a **scalar multiple** `K` of `lem:P08-T0`'s `ℓ`-summand,

    |â(X)|·|ĉ(X)|  ≤  K · ∑_ℓ B(X)|ĥ₁(X)|·B(X)|Ê_ε(t,ℓ)|·|ĥ₂(Y)| ,

the source-normalized pairing obeys

    (2π)^d |⟪F,G⟫|  ≤  K·P·⟨t⟩·‖Aρ_ε(t)‖·‖B ĥ₁‖·‖B ĥ₂‖ .

Every use in §8.5 is an instance: `lem:P08-V` at `K = 1`, and each of the four cores of
`lem:P08-S` at `K = Σ^{(|β|)}⟨t⟩` (with the derivative factor) or `K = Σ^{(|β|)}` (without) — which
is exactly the content of `eq:P08-symbol-pays`, "the symbol pays".

**The three finiteness clauses are conjuncts of the conclusion**, in `cor:P08-maincomm`'s idiom: no
`toReal` appears in the statement, so nothing can satisfy the bound through `toReal ⊤ = 0` or
through a real `tsum` of a non-summable family reading `0`.

Regime: `ass:P08-params`, `ass:P08-W`, `0 ≤ t`, `0 ≤ K`, the source's own measurability of `h₁`,
`h₂`, and its own finiteness of the two weighted norms. No `LDParameters`. -/
theorem twoPiPow_mul_norm_inner_le_of_pointwise {σ s lam C_W γW : ℝ}
    (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (t : ℝ) (ht : 0 ≤ t) (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (K : ℝ) (hK : 0 ≤ K) (F G : CylinderL2 d d)
    (h₁ h₂ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hh₁ : ∀ k, Measurable (h₁ k)) (hh₂ : ∀ k, Measurable (h₂ k))
    (a c : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ k : Fin d → ℤ, (fun η => srcCoeff d d F (k, η)) =ᵐ[volume] a k)
    (hc : ∀ k : Fin d → ℤ, (fun η => srcCoeff d d G (k, η)) =ᵐ[volume] c k)
    (hpt : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)), ‖a k η‖ₑ * ‖c k η‖ₑ
      ≤ ENNReal.ofReal K * ∑' l : Fin d → ℤ, fieldMajorant σ lam s t W ρ h₁ h₂ k l η)
    (hrho : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2)
    (hmem₁ : ∀ k : Fin d → ℤ, MemLp (weightMul (sobolevGevreyWeight (σ + 1) lam s) h₁ k) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsum₁ : Summable fun k : Fin d → ℤ =>
      fiberL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) h₁) k ^ 2)
    (hmem₂ : ∀ k : Fin d → ℤ, MemLp (weightMul (sobolevGevreyWeight (σ + 1) lam s) h₂ k) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsum₂ : Summable fun k : Fin d → ℤ =>
      fiberL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) h₂) k ^ 2) :
    ennStreamNormA σ lam s t ρ ≠ ⊤
      ∧ ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁) ≠ ⊤
      ∧ ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂) ≠ ⊤
      ∧ (2 * Real.pi) ^ d * ‖(inner ℂ F G : ℂ)‖
        ≤ K * Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) h₁)
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) h₂) := by
  obtain ⟨hAtop, hAeq⟩ := ennStreamNormA_ne_top_and_eq σ lam s t ρ hrho
  obtain ⟨h1top, h1eq⟩ :=
    ennMixedL2_ennGevreyMajorant_ne_top_and_eq (σ + 1) lam s h₁ hmem₁ hsum₁
  obtain ⟨h2top, h2eq⟩ :=
    ennMixedL2_ennGevreyMajorant_ne_top_and_eq (σ + 1) lam s h₂ hmem₂ hsum₂
  refine ⟨hAtop, h1top, h2top, ?_⟩
  have hpair := twoPiPow_mul_enorm_inner_le_tsum_lintegral F G a c ha hc
  have hswap : ∀ k : Fin d → ℤ,
      ∫⁻ η : EuclideanSpace ℝ (Fin d), ENNReal.ofReal K
          * ∑' l : Fin d → ℤ, fieldMajorant σ lam s t W ρ h₁ h₂ k l η
        = ENNReal.ofReal K * ∑' l : Fin d → ℤ,
            ∫⁻ η : EuclideanSpace ℝ (Fin d), fieldMajorant σ lam s t W ρ h₁ h₂ k l η := by
    intro k
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_tsum fun l => (measurable_fieldMajorant σ lam s t W ρ hh₁ hh₂ k l).aemeasurable]
  have hchain : ENNReal.ofReal ((2 * Real.pi) ^ d) * ‖(inner ℂ F G : ℂ)‖ₑ
      ≤ ENNReal.ofReal K * (ENNReal.ofReal (Pconst d s σ C_W * jbr t)
          * ennStreamNormA σ lam s t ρ * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁)
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂)) := by
    refine le_trans hpair ?_
    calc ∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin d), ‖a k η‖ₑ * ‖c k η‖ₑ
        ≤ ∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin d), ENNReal.ofReal K
            * ∑' l : Fin d → ℤ, fieldMajorant σ lam s t W ρ h₁ h₂ k l η :=
          ENNReal.tsum_le_tsum fun k => lintegral_mono fun η => hpt k η
      _ = ∑' k : Fin d → ℤ, ENNReal.ofReal K * ∑' l : Fin d → ℤ,
            ∫⁻ η : EuclideanSpace ℝ (Fin d), fieldMajorant σ lam s t W ρ h₁ h₂ k l η :=
          tsum_congr hswap
      _ = ENNReal.ofReal K * ∑' (k : Fin d → ℤ) (l : Fin d → ℤ),
            ∫⁻ η : EuclideanSpace ℝ (Fin d), fieldMajorant σ lam s t W ρ h₁ h₂ k l η :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (Pconst d s σ C_W * jbr t)
            * ennStreamNormA σ lam s t ρ * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁)
            * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂)) :=
          mul_le_mul' le_rfl (trilinear_T0 hσq hs0 hs1 hlam hC_W hγW t ht W ρ hW h₁ h₂ hh₁ hh₂)
  rw [hAeq, h1eq, h2eq] at hchain
  have hP : (0 : ℝ) ≤ Pconst d s σ C_W * jbr t :=
    mul_nonneg (Pconst_nonneg hC_W.le) (jbr_pos t).le
  have hsA : (0 : ℝ) ≤ streamNormA σ lam s t ρ := streamNormA_nonneg _ _ _ _ _
  have hn1 : (0 : ℝ) ≤ mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) h₁) :=
    mixedL2_nonneg _
  have hn2 : (0 : ℝ) ≤ mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) h₂) :=
    mixedL2_nonneg _
  rw [← ENNReal.ofReal_mul hP, ← ENNReal.ofReal_mul (mul_nonneg hP hsA),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hP hsA) hn1), ← ENNReal.ofReal_mul hK,
    ← ofReal_norm_eq_enorm,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ d)] at hchain
  have hfin := (ENNReal.ofReal_le_ofReal_iff
    (by exact mul_nonneg hK (mul_nonneg (mul_nonneg (mul_nonneg hP hsA) hn1) hn2))).mp hchain
  calc (2 * Real.pi) ^ d * ‖(inner ℂ F G : ℂ)‖
      ≤ K * (Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
          * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) h₁)
          * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) h₂)) := hfin
    _ = K * Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
          * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) h₁)
          * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) h₂) := by ring

/-! ## Item 72.7 — the single-component pairing bound -/

/-- **The displayed pairing bound inside `lem:P08-V`'s proof** (tex 1995–2005). For one field
component `j`,

    (2π)^d |⟪B w₁, B(𝓕_{ε,j} w₂)⟫|
      ≤ P·⟨t⟩·‖Aρ_ε(t)‖·‖B ŵ₁‖·‖B ŵ₂‖ ,

with `P = Pconst d s σ C_W` the constant of `eq:P08-T0`. `Fw₂` is the product `𝓕_{ε,j}(t,z+tv)·w₂`,
named by the caller and tied to `w₂` by the a.e. equation `hFw₂`, exactly as
`prop:P08-decomp`'s Step 4 supplies it.

**Second `ℝ≥0∞ → ℝ` conversion point of the packet** (`cor:P08-maincomm` was the first): every
finiteness is a `≠ ⊤` **conjunct of the conclusion**, never a `toReal` in the statement, so nothing
can satisfy the bound through `toReal ⊤ = 0` or a non-summable real `tsum`.

Regime: `ass:P08-params`, `ass:P08-W`, `0 ≤ t`, `ass:P08-S` as `ProfileSliceRegular` on `w₂`, `Bw₁`
and `BFw₂`, and the source's own finiteness of the two weighted norms. No `LDParameters`. -/
theorem abs_inner_field_mul_le {σ s lam C_W γW : ℝ}
    (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (S : PacketCFourier d) (t : ℝ) (ht : 0 ≤ t)
    (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (j : Fin d) (w₁ w₂ Bw₁ Fw₂ BFw₂ : CylinderL2 d d)
    (hE : Summable fun ℓ : Fin d → ℤ => ‖fieldSymbol W ρ ℓ‖)
    (hregw₂ : ProfileSliceRegular d w₂) (hregBw₁ : ProfileSliceRegular d Bw₁)
    (hregBFw₂ : ProfileSliceRegular d BFw₂)
    (hFw₂ : (Fw₂ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      fieldOfCoeff (fieldSymbol W ρ) (p.1 + torusShift (t • p.2)) j * (w₂ : Cylinder d d → ℂ) p)
    (hBw₁ : IsWeightCoeff (σ + 1) lam s w₁ Bw₁) (hBFw₂ : IsWeightCoeff (σ + 1) lam s Fw₂ BFw₂)
    (hmeas₁ : ∀ k, Measurable (srcCoeffIntegral d d w₁ k))
    (hmeas₂ : ∀ k, Measurable (srcCoeffIntegral d d w₂ k))
    (hrho : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2)
    (hmem₁ : ∀ k : Fin d → ℤ, MemLp (weightMul (sobolevGevreyWeight (σ + 1) lam s)
      (srcCoeffIntegral d d w₁) k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsum₁ : Summable fun k : Fin d → ℤ =>
      fiberL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d w₁)) k ^ 2)
    (hmem₂ : ∀ k : Fin d → ℤ, MemLp (weightMul (sobolevGevreyWeight (σ + 1) lam s)
      (srcCoeffIntegral d d w₂) k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsum₂ : Summable fun k : Fin d → ℤ =>
      fiberL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d w₂)) k ^ 2) :
    ennStreamNormA σ lam s t ρ ≠ ⊤
      ∧ ennMixedL2 (ennGevreyMajorant (σ + 1) lam s (srcCoeffIntegral d d w₁)) ≠ ⊤
      ∧ ennMixedL2 (ennGevreyMajorant (σ + 1) lam s (srcCoeffIntegral d d w₂)) ≠ ⊤
      ∧ (2 * Real.pi) ^ d * ‖(inner ℂ Bw₁ BFw₂ : ℂ)‖
        ≤ Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d w₁))
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
                (srcCoeffIntegral d d w₂)) := by
  have hpt : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      ‖(fun k η => srcCoeffIntegral d d Bw₁ k η) k η‖ₑ
          * ‖(fun k η => srcCoeffIntegral d d BFw₂ k η) k η‖ₑ
        ≤ ENNReal.ofReal 1 * ∑' l : Fin d → ℤ, fieldMajorant σ lam s t W ρ
            (srcCoeffIntegral d d w₁) (srcCoeffIntegral d d w₂) k l η := by
    -- ▸ the pointwise majorant: `eq:P08-prodfourier2`, then `|E_j| <= |E|`
    intro k η
    have hwn : ‖((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ)‖ₑ
        = ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) := by
      rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _)]
    have hcoeff : srcCoeffIntegral d d BFw₂ k η
        = ((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ)
          * ∑' l : Fin d → ℤ, fieldSymbol W ρ l j
              * srcCoeffIntegral d d w₂ (k - l) (η - t • latticeToEuclidean l) := by
      rw [hBFw₂ k η, S.prod_plain t (fieldSymbol W ρ) j w₂ Fw₂ hE hregw₂ hFw₂ k η]
    have hsecond : ‖srcCoeffIntegral d d BFw₂ k η‖ₑ
        = ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
          * ‖∑' l : Fin d → ℤ, fieldSymbol W ρ l j
              * srcCoeffIntegral d d w₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
      rw [hcoeff, enorm_mul, hwn]
    rw [ENNReal.ofReal_one, one_mul]
    calc ‖srcCoeffIntegral d d Bw₁ k η‖ₑ * ‖srcCoeffIntegral d d BFw₂ k η‖ₑ
        = ‖((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ)
              * srcCoeffIntegral d d w₁ k η‖ₑ
            * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ‖∑' l : Fin d → ℤ, fieldSymbol W ρ l j
                  * srcCoeffIntegral d d w₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) := by
          rw [hBw₁ k η, hsecond]
      _ ≤ ‖((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ)
              * srcCoeffIntegral d d w₁ k η‖ₑ
            * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ∑' l : Fin d → ℤ, ‖fieldSymbol W ρ l j
                  * srcCoeffIntegral d d w₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl enorm_tsum_le_tsum_enorm)
      _ = ∑' l : Fin d → ℤ, ‖((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ)
              * srcCoeffIntegral d d w₁ k η‖ₑ
            * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ‖fieldSymbol W ρ l j
                  * srcCoeffIntegral d d w₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) := by
          rw [ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      _ ≤ ∑' l : Fin d → ℤ, fieldMajorant σ lam s t W ρ (srcCoeffIntegral d d w₁)
            (srcCoeffIntegral d d w₂) k l η :=
          ENNReal.tsum_le_tsum fun l => enorm_mul_enorm_field_summand_le σ lam s t W ρ j
            (srcCoeffIntegral d d w₁) (srcCoeffIntegral d d w₂) k l η
  obtain ⟨hAtop, h1top, h2top, hbd⟩ :=
    twoPiPow_mul_norm_inner_le_of_pointwise hσq hs0 hs1 hlam hC_W hγW t ht W ρ hW 1 zero_le_one
      Bw₁ BFw₂ (srcCoeffIntegral d d w₁) (srcCoeffIntegral d d w₂) hmeas₁ hmeas₂
      (fun k η => srcCoeffIntegral d d Bw₁ k η) (fun k η => srcCoeffIntegral d d BFw₂ k η)
      (fun k => coeFn_srcCoeff_eq_srcCoeffIntegral d d Bw₁ k (hregBw₁.coeff_integrable k))
      (fun k => coeFn_srcCoeff_eq_srcCoeffIntegral d d BFw₂ k (hregBFw₂.coeff_integrable k))
      hpt hrho hmem₁ hsum₁ hmem₂ hsum₂
  refine ⟨hAtop, h1top, h2top, ?_⟩
  calc (2 * Real.pi) ^ d * ‖(inner ℂ Bw₁ BFw₂ : ℂ)‖
      ≤ 1 * Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
          * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
              (srcCoeffIntegral d d w₁))
          * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
              (srcCoeffIntegral d d w₂)) := hbd
    _ = Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
          * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
              (srcCoeffIntegral d d w₁))
          * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
              (srcCoeffIntegral d d w₂)) := by ring

/-! ## Item 72 — `lem:P08-V` (`eq:P08-V`) -/

/-- **Item 72 — `lem:P08-V` (`eq:P08-V`).**

    (2π)^d |𝒱_α| ≤ |α|·P·Γ_m²·⟨t⟩·‖Aρ_ε(t)‖·𝖤(t)² .

`𝒱_α = ∑_j α_j⟪B w_α, B(𝓕_{ε,j}w_{α−e_j})⟫` is `eq:P08-Vdef`; `wα` names `v^α g`, `wj j` names
`v^{α−e_j} g`, `Fw j` is the field product and `BFw j` its weighting, exactly as
`B_velocityMul_Lg_eq` (item 71) produces them.

Proof: `norm_sum_le` and `Complex.norm_natCast` give `∑_j α_j‖⟪·,·⟫‖`; `abs_inner_field_mul_le`
bounds each pairing; then `lem:P08-vSeps-norm` (item 37, through
`memLp_summable_and_mixedL2_weightMul_le_GammaConst_Efun`) converts both weighted norms into
`Γ_m·𝖤(t)`, once at `γ = α` and once at `γ = α − e_j`. `∑_j α_j = |α|`.

⚠️ `α − e_j` is truncated `ℕ` subtraction and needs **no case split**: `∑ i, (α − e_j) i ≤ |α| ≤ m`
holds at every `j`, so item 37 applies uniformly, and at `α_j = 0` the coefficient kills the term.

Regime: as the module docstring. **No `LDParameters`**; `ε` enters only through `hε : 0 < ε` and
`hSeps`, and `Γ_m` is `ε`-free by `eq:P08-sigma-deriv`. -/
theorem abs_V_le {m : ℕ} {ε σ s lam C_W γW : ℝ}
    (hε : 0 < ε) (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (S : PacketCFourier d) (t : ℝ) (ht : 0 ≤ t)
    (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (hE : Summable fun ℓ : Fin d → ℤ => ‖fieldSymbol W ρ ℓ‖)
    (hrho : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2)
    (α : Fin d → ℕ) (hα : (∑ j, α j) ≤ m)
    (f g wα Bwα : CylinderL2 d d) (wj Fw BFw : Fin d → CylinderL2 d d)
    -- ▸ `ass:P08-R`(Rb) and `def:P08-Seps`, the inputs of `lem:P08-vSeps-norm`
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
    (hmemf : ∀ β ∈ multiIndexLeDeg d m, ∀ k, MemLp (energyFamily σ lam s f β k) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumf : ∀ β ∈ multiIndexLeDeg d m, Summable fun k =>
      fiberL2 (energyFamily σ lam s f β) k ^ 2)
    -- ▸ the naming equations `prop:P08-decomp` supplies
    (hwα : (wα : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial α p.2 * (g : Cylinder d d → ℂ) p)
    (hwj : ∀ j, (wj j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial (α - Pi.single j 1) p.2 * (g : Cylinder d d → ℂ) p)
    (hFw : ∀ j, (Fw j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      fieldOfCoeff (fieldSymbol W ρ) (p.1 + torusShift (t • p.2)) j
        * (wj j : Cylinder d d → ℂ) p)
    -- ▸ the weight, `ass:P08-S`, and measurability
    (hBwα : IsWeightCoeff (σ + 1) lam s wα Bwα)
    (hBFw : ∀ j, IsWeightCoeff (σ + 1) lam s (Fw j) (BFw j))
    (hregwj : ∀ j, ProfileSliceRegular d (wj j)) (hregBwα : ProfileSliceRegular d Bwα)
    (hregBFw : ∀ j, ProfileSliceRegular d (BFw j))
    (hmeaswα : ∀ k, Measurable (srcCoeffIntegral d d wα k))
    (hmeaswj : ∀ (j : Fin d) (k : Fin d → ℤ), Measurable (srcCoeffIntegral d d (wj j) k)) :
    (2 * Real.pi) ^ d * ‖calV α Bwα BFw‖
      ≤ (∑ j, α j : ℝ) * Pconst d s σ C_W * GammaConst d m ^ 2 * jbr t
          * streamNormA σ lam s t ρ * Efun m σ lam s f ^ 2 := by
  classical
  have hPn : (0 : ℝ) ≤ Pconst d s σ C_W := Pconst_nonneg hC_W.le
  have hsA : (0 : ℝ) ≤ streamNormA σ lam s t ρ := streamNormA_nonneg _ _ _ _ _
  have hΓ : (0 : ℝ) ≤ GammaConst d m := (GammaConst_pos d m).le
  have hEf : (0 : ℝ) ≤ Efun m σ lam s f := Efun_nonneg _ _ _ _ _
  have hjb : (0 : ℝ) ≤ jbr t := (jbr_pos t).le
  -- ▸ item 37 at `γ = α`
  obtain ⟨hmemα, hsumα, hleα⟩ :=
    memLp_summable_and_mixedL2_weightMul_le_GammaConst_Efun hε α hα σ lam s f g wα
      hφ hφm hψ hψm hSeps hmemf hsumf hwα
  -- ▸ the per-component bound
  have hstep : ∀ j : Fin d, (α j : ℝ) * ((2 * Real.pi) ^ d * ‖(inner ℂ Bwα (BFw j) : ℂ)‖)
      ≤ (α j : ℝ) * (Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
          * (GammaConst d m * Efun m σ lam s f) * (GammaConst d m * Efun m σ lam s f)) := by
    intro j
    have hsub : (∑ i, (α - Pi.single j 1 : Fin d → ℕ) i) ≤ m :=
      le_trans (Finset.sum_le_sum fun i _ => Nat.sub_le (α i) ((Pi.single j 1 : Fin d → ℕ) i)) hα
    obtain ⟨hmemj, hsumj, hlej⟩ :=
      memLp_summable_and_mixedL2_weightMul_le_GammaConst_Efun hε (α - Pi.single j 1) hsub σ lam s
        f g (wj j) hφ hφm hψ hψm hSeps hmemf hsumf (hwj j)
    obtain ⟨-, -, -, hbound⟩ :=
      abs_inner_field_mul_le hσq hs0 hs1 hlam hC_W hγW S t ht W ρ hW j wα (wj j) Bwα (Fw j)
        (BFw j) hE (hregwj j) hregBwα (hregBFw j) (hFw j) hBwα (hBFw j) hmeaswα (hmeaswj j)
        hrho hmemα hsumα hmemj hsumj
    refine mul_le_mul_of_nonneg_left (le_trans hbound ?_) (Nat.cast_nonneg (α j))
    have hA := mul_le_mul_of_nonneg_left hleα
      (mul_nonneg (mul_nonneg hPn hjb) hsA)
    have hB := mul_le_mul_of_nonneg_left hlej
      (mul_nonneg (mul_nonneg (mul_nonneg hPn hjb) hsA) (mul_nonneg hΓ hEf))
    calc Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
                (srcCoeffIntegral d d wα))
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
                (srcCoeffIntegral d d (wj j)))
        ≤ Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
            * (GammaConst d m * Efun m σ lam s f)
            * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
                (srcCoeffIntegral d d (wj j))) :=
          mul_le_mul_of_nonneg_right hA (mixedL2_nonneg _)
      _ ≤ Pconst d s σ C_W * jbr t * streamNormA σ lam s t ρ
            * (GammaConst d m * Efun m σ lam s f) * (GammaConst d m * Efun m σ lam s f) := hB
  -- ▸ the finite sum over the components
  have hV : (2 * Real.pi) ^ d * ‖calV α Bwα BFw‖
      ≤ ∑ j : Fin d, (α j : ℝ) * ((2 * Real.pi) ^ d * ‖(inner ℂ Bwα (BFw j) : ℂ)‖) := by
    have hnorm : ‖calV α Bwα BFw‖
        ≤ ∑ j : Fin d, (α j : ℝ) * ‖(inner ℂ Bwα (BFw j) : ℂ)‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_natCast]
    calc (2 * Real.pi) ^ d * ‖calV α Bwα BFw‖
        ≤ (2 * Real.pi) ^ d * ∑ j : Fin d, (α j : ℝ) * ‖(inner ℂ Bwα (BFw j) : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = ∑ j : Fin d, (α j : ℝ) * ((2 * Real.pi) ^ d * ‖(inner ℂ Bwα (BFw j) : ℂ)‖) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  refine le_trans hV (le_trans (Finset.sum_le_sum fun j _ => hstep j) (le_of_eq ?_))
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  ring

end

end LandauDamping.Nonlinear
