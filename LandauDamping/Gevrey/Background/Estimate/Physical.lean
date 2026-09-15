import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Coefficient
import LandauDamping.Gevrey.Background.Estimate.Pairing

/-!
# P07 slice 5, item 21 — `eq:P07-main` as a statement about `L²(𝕋^d × ℝ^d)`

`prop:P07-bg-verbatim` / `prop:P07-bg-quantified` of
`IntakeTex/P07_energy_linear_background_pedantic.tex`, restated with the pairing an honest inner
product of `CylinderL2 d d` elements rather than the coefficient-side sum–integral of item 19
(`Estimate/Pairing.lean`).

## Which `L²` the source means — read this before using `abs_inner_background_le_physical`

`def:P07-fourier` and `lem:P07-isometry` fix the tex's normalization, and it is **not** the
mass-1 one:

* `⟪h, g⟫_{L²_{z,v}} = ∫_{𝕋^d} ∫_{ℝ^d} conj(h) g dv dz` with the **unnormalized** torus measure
  (`eq:P07-plancherel`; the tex's own proof uses `∫_{𝕋^d} e^{i(k-k')·z} dz = (2π)^d δ_{k,k'}`, so
  the position leg carries total mass `(2π)^d`);
* `ĥ_k(η) = (2π)^{-d} ∫∫ e^{-ik·z - iη·v} h dv dz` (`eq:P07-ft`) — the coefficient *is*
  normalized, which is what makes `eq:P07-plancherel` constant-free.

The base's `CylinderL2 d d` carries the **mass-1** torus measure, so the source's objects are
* `‖·‖_{L²_{z,v}} = CylinderFourier.boxNorm d d` (`= √((2π)^d) ‖·‖`, tex B Def 3, certified as the
  box integral by `boxNorm_sq_eq_toReal_boxNormSq`), and
* `⟪·,·⟫_{L²_{z,v}} = (2π)^d ⟪·,·⟫_{CylinderL2}`,

and the source's coefficient is `CylinderFourier.srcCoeff d d` (base item 24.10 — the velocity
kernel is `e^{-i⟪v,η⟫}`, a *dilation* of Mathlib's `e^{-2πi⟪v,ξ⟫}`, not a rescaling).
`twoPi_pow_mul_norm_inner_self_eq_tsum_integral` below is `eq:P07-plancherel` at `h = g` in these
letters, and its **Plancherel constant is exactly `1`**
(`plancherel_sourceNormalized_of_dim_eq`, base item 24.19).

⚠ The `(2π)^d` in front of the inner product is therefore **not** a Plancherel constant and not a
loss: it is the definition of the source's pairing, the same `(2π)^d` that sits inside `boxNorm`.
Writing the bound with the mass-1 `‖·‖` on *both* sides instead — as the blueprint's display for
item 21 does — would be a genuine `(2π)^{d/2}` **weakening**, because the left-hand side is
quadratic in the fields and the right-hand side linear. Both sides here are the source's.

## Gate G4-a — why `srcRealizes`, never `Realizes`

The two multiplier hypotheses are `CylinderFourier.srcRealizes` (base item 24.21, tex B Def 12):
`ĝ(k, η) = W^B(k, η) f̂(k, η)` in the **source's** frequency variable. Routing them through
`Realizes` instead would evaluate the Gevrey weight at `2πξ`
(`srcRealizes_iff_realizes_dilate`, `srcWeightedFourierSq_eq`), and `exp(λ⟨k,2πξ⟩^s)` is *not*
comparable to `exp(λ⟨k,ξ⟩^s)` — it silently rescales the Gevrey radius by `(2π)^s`.

## Proof route: Cauchy–Schwarz is applied in the physical space

Step 5 of `sec:P07-proof` is Cauchy–Schwarz in a Hilbert space, and `CylinderL2 d d` is one, so
this file applies it there (`norm_inner_le_norm`, constant `1`) instead of transporting item 19's
coefficient-side conclusion. Both give the identical constant — the transform is unitary — and
the physical route needs only the *diagonal* source-normalized Plancherel identity, which the base
provides. The **polarized** one (`∑ₖ ∫ conj(f̂) ĝ dη = (2π)^d ⟪f, g⟫`) is absent from
`AnalysisBase`; it is general-purpose infrastructure and is not reproduced here.

## Main declarations

* `tsum_lintegral_enorm_sq_srcCoeff_eq_boxNormSq` — the `ℝ≥0∞` layer of `eq:P07-plancherel`,
  constant `1`.
* `twoPi_pow_mul_norm_inner_self_eq_tsum_integral` — `eq:P07-plancherel` at `h = g`, constant `1`.
* `boxNorm_eq_sqrt_weightedCoeffSq_of_srcRealizes` — the transfer that turns item 17's weighted
  coefficient functional into the physical `‖B v^α G(t)‖_{L²_{z,v}}`.
* **`abs_inner_background_le_physical`** — item 21, `prop:P07-bg-verbatim` /
  `prop:P07-bg-quantified`.
-/

namespace LandauDamping.Background

open CylinderFourier MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-! ## `eq:P07-plancherel` — the Plancherel constant at `n = d` is `1` -/

/-- **`eq:P07-plancherel`, `ℝ≥0∞` layer.** The source-normalized coefficient functional of
`F ∈ L²(𝕋^d × ℝ^d)` is its squared box `L²` mass, with constant **exactly `1`**:

`∑ₖ ∫ ‖f̂(k, η)‖ₑ² dη = ‖F‖²_{L²_{z,v}}`.

Base items 24.15 + 24.7 at `n = d`; the `(2π)^n` of the velocity dilation and the `(2π)^d` of the
position box cancel. Regime: every `d`, every `F` — no hypothesis. -/
theorem tsum_lintegral_enorm_sq_srcCoeff_eq_boxNormSq (F : CylinderL2 d d) :
    (∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin d), ‖srcCoeff d d F (k, η)‖ₑ ^ 2)
      = boxNormSq d d F := by
  rw [tsum_lintegral_enorm_sq_srcCoeff, boxNormSq_eq_enorm_sq]

/-- **`eq:P07-plancherel` at `h = g`, in the source's letters.** The source's pairing
`⟪·,·⟫_{L²_{z,v}} = (2π)^d ⟪·,·⟫_{CylinderL2}` has, on the diagonal, exactly the source's
coefficient functional:

`(2π)^d |⟪F, F⟫| = ∑ₖ ∫ |f̂(k, η)|² dη`.

This is the certificate for the `(2π)^d` that `abs_inner_background_le_physical` carries: the
constant relating the two sides is `1` (`plancherel_sourceNormalized_of_dim_eq`, base item 24.19),
so no normalization is being fudged. Regime: `n = d`, every `F` — no hypothesis. -/
theorem twoPi_pow_mul_norm_inner_self_eq_tsum_integral (F : CylinderL2 d d) :
    (2 * Real.pi) ^ d * ‖(inner ℂ F F : ℂ)‖
      = ∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin d), ‖srcCoeff d d F (k, η)‖ ^ 2 := by
  rw [plancherel_sourceNormalized_of_dim_eq, boxNorm_sq]
  congr 1
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_of_nonneg (norm_nonneg F)]

/-! ## The transfer: item 17's coefficient functional is a physical box norm -/

/-- **The `Ψ`-side transfer.** If `g` is the source-normalized realization of the Gevrey
multiplier `W^B = sobolevGevreyWeight (σ+1) λ s` applied to `G` (tex B Def 12, i.e.
`def:P07-mult-domain`'s "`B v^α G(t)` is defined"), then the coefficient functional item 17
estimates *is* the physical box `L²` norm of `g`:

`‖g‖_{L²_{z,v}} = √(𝓜(W^B, Ĝ))`.

Regime: every `σ, λ, s`, every `G, g` with `srcRealizes`; no measurability or integrability
hypothesis — the slice-wise a.e. rewriting of `tsum_lintegral_enorm_sq_srcCoeff_eq_boxNormSq`
needs none. -/
theorem boxNorm_eq_sqrt_weightedCoeffSq_of_srcRealizes (σ lam s : ℝ) {G g : CylinderL2 d d}
    (hG : srcRealizes d d
      (fun p => ((sobolevGevreyWeight (σ + 1) lam s p.1 p.2 : ℝ) : ℂ)) G g) :
    boxNorm d d g
      = Real.sqrt
          (weightedCoeffSq (sobolevGevreyWeight (σ + 1) lam s) (srcCoeff d d G)).toReal := by
  have hkey : weightedCoeffSq (sobolevGevreyWeight (σ + 1) lam s) (srcCoeff d d G)
      = boxNormSq d d g := by
    rw [weightedCoeffSq, ← tsum_lintegral_enorm_sq_srcCoeff_eq_boxNormSq]
    refine tsum_congr fun k => lintegral_congr_ae ?_
    filter_upwards [ae_slice_of_ae_coeffMeasure hG k] with η hη
    rw [hη, enorm_mul,
      ← ofReal_norm_eq_enorm ((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ),
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sobolevGevreyWeight_nonneg (σ + 1) lam s k η), mul_pow]
  rw [hkey, ← boxNorm_sq_eq_toReal_boxNormSq, Real.sqrt_sq (boxNorm_nonneg g)]

/-! ## Item 21 — `eq:P07-main` in `L²(𝕋^d × ℝ^d)` -/

set_option linter.unusedVariables false in
/-- **Item 21 — `prop:P07-bg-verbatim` / `prop:P07-bg-quantified` (`eq:P07-main`), physical
side.** The background forcing estimate as a statement about honest `L²(𝕋^d × ℝ^d)` functions:

`|⟪B v^α f_ε(t), B v^α G(t)⟫_{L²_{z,v}}| ≤ C_⋆ ⟨t⟩ ‖Aρ_ε(t)‖_{ℓ²_k} ‖B v^α f_ε(t)‖_{L²_{z,v}}`,

with `C_⋆` the constant `eq:P07-Cstar` verbatim, `⟪·,·⟫_{L²_{z,v}} = (2π)^d ⟪·,·⟫_{CylinderL2}`
and `‖·‖_{L²_{z,v}} = boxNorm d d` — the source's normalization on both sides (module docstring).
`g_f` and `g_G` are the source-normalized realizations `B v^α f_ε(t)` and `B v^α G(t)`
(`srcRealizes`, tex B Def 12 = `def:P07-mult-domain`), so the `ass:P07-R` membership is carried by
their very existence as `CylinderL2 d d` elements.

Regime: item 17's hypothesis block (`0 ≤ σ`, `0 < s ≤ 1`, `0 < λ ≤ λ₁`, `0 ≤ t`), `ass:P07-W`
(`0 < C_W`, `1 ≤ γ_W`, the mode bound), `hΘ` (`eq:P07-Theta-alpha` on the `ℝ≥0∞` layer), `hρ`
(the `ℓ²_k` half of `ass:P07-R`), and `ha` (`eq:P07-identity-mod`) — all applied to the source
coefficient family `srcCoeff d d G`.

`hf` is carried **only for source fidelity** (`linter.unusedVariables` is switched off for it): it
records that the `f`-side slot of `eq:P07-main` is `B v^α f_ε(t)`. Cauchy–Schwarz in the physical
space sees only `‖g_f‖`, so the statement proved here is in fact stronger than `eq:P07-main` — it
holds for every `g_f ∈ L²(𝕋^d × ℝ^d)`.

Proof: Cauchy–Schwarz in `CylinderL2 d d` (`norm_inner_le_norm`, constant `1`), then
`boxNorm_eq_sqrt_weightedCoeffSq_of_srcRealizes` and item 17
(`weightedCoeffSq_background_le`) on the `Ψ`-side factor. -/
theorem abs_inner_background_le_physical {σ s lam lam1 C_W γW : ℝ} {m : ℕ}
    (hσ : 0 ≤ σ) (hs0 : 0 < s) (hs1 : s ≤ 1) (hlam : 0 < lam) (hlam_le : lam ≤ lam1)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (t : ℝ) (ht : 0 ≤ t)
    (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ k : Fin d → ℤ, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) (Theta0 : ℝ)
    (hTheta0 : 0 ≤ Theta0)
    (hΘ : thetaAlphaSq σ lam s Φ ≤ ENNReal.ofReal (((Real.sqrt d + m) * Theta0) ^ 2))
    (hρ : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2)
    (f G g_f g_G : CylinderL2 d d)
    (hf : srcRealizes d d
      (fun p => ((sobolevGevreyWeight (σ + 1) lam s p.1 p.2 : ℝ) : ℂ)) f g_f)
    (hG : srcRealizes d d
      (fun p => ((sobolevGevreyWeight (σ + 1) lam s p.1 p.2 : ℝ) : ℂ)) G g_G)
    (ha : ∀ᵐ p ∂(coeffMeasure d d), ‖srcCoeff d d G p‖
      ≤ ‖fieldSymbol W ρ p.1‖ * ‖Φ (p.2 - t • latticeToEuclidean p.1)‖) :
    (2 * Real.pi) ^ d * ‖(inner ℂ g_f g_G : ℂ)‖
      ≤ Cstar σ C_W d m Theta0 * Real.sqrt (1 + t ^ 2) * streamNormA σ lam s t ρ
          * boxNorm d d g_f := by
  -- Step 3 (item 17), transported to the physical norm of the realization `g_G`
  have hΨ : boxNorm d d g_G
      ≤ Cstar σ C_W d m Theta0 * Real.sqrt (1 + t ^ 2) * streamNormA σ lam s t ρ := by
    rw [boxNorm_eq_sqrt_weightedCoeffSq_of_srcRealizes σ lam s hG]
    exact weightedCoeffSq_background_le hσ hs0 hs1 hlam hlam_le hC_W hγW t ht W ρ hW Φ
      Theta0 hTheta0 hΘ hρ (srcCoeff d d G) ha
  -- Step 5: Cauchy–Schwarz in the physical Hilbert space, constant `1`
  have hcs : ‖(inner ℂ g_f g_G : ℂ)‖ ≤ ‖g_f‖ * ‖g_G‖ := norm_inner_le_norm g_f g_G
  have hsq : Real.sqrt ((2 * Real.pi) ^ d) * Real.sqrt ((2 * Real.pi) ^ d)
      = (2 * Real.pi) ^ d := Real.mul_self_sqrt (by positivity)
  have hfactor : (2 * Real.pi) ^ d * (‖g_f‖ * ‖g_G‖) = boxNorm d d g_f * boxNorm d d g_G := by
    rw [boxNorm, boxNorm]
    linear_combination (‖g_f‖ * ‖g_G‖) * hsq.symm
  calc (2 * Real.pi) ^ d * ‖(inner ℂ g_f g_G : ℂ)‖
      ≤ (2 * Real.pi) ^ d * (‖g_f‖ * ‖g_G‖) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = boxNorm d d g_f * boxNorm d d g_G := hfactor
    _ ≤ boxNorm d d g_f
          * (Cstar σ C_W d m Theta0 * Real.sqrt (1 + t ^ 2) * streamNormA σ lam s t ρ) :=
        mul_le_mul_of_nonneg_left hΨ (boxNorm_nonneg g_f)
    _ = Cstar σ C_W d m Theta0 * Real.sqrt (1 + t ^ 2) * streamNormA σ lam s t ρ
          * boxNorm d d g_f := by ring

end LandauDamping.Background
