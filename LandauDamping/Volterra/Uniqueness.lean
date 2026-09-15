import LandauDamping.Volterra.GaussianSummation

/-!
# Uniqueness for the per-mode Volterra equation, and the arbitrary-solution capstones

Closes debt **D-1** of the Phase-4 staging plan.

Every transfer estimate of the density-decay chain is stated for a function `ρ` *hypothesised* to
satisfy `eq:volterra`, and every capstone is then instantiated at the **constructed** Neumann sum
`rhoNeumann`. Paper B, by contrast, states its results for an **arbitrary** solution -- and
uniqueness was never established, which is why B123 calls Paper B's version "the risky
arbitrary-solution statement" and why `eq:main-density` / `eq:cor-L1` stood recorded
`not-formalized`.

This module supplies the missing step: inside the smallness window there is **only one**
profile-finite solution, so the arbitrary-solution statements follow from the constructed ones.

## The argument

Entirely a contraction argument, and short. If `ρ₁` and `ρ₂` both solve `eq:volterra` a.e. with the
same source, their difference `u` satisfies `u = T_K u` a.e. -- the source cancels. Then

    ‖A·‖u‖‖₂  ≤  ε₀ · ‖A·‖u‖‖₂

by `eLpNorm_A_volterraOp_le`, and `ennreal_absorb_le` at `Y = 0` turns that into
`‖A·‖u‖‖₂ ≤ (1−ε₀)⁻¹ · 0 = 0`. Finiteness of the left side is what makes the absorption legal, and
`ε₀ < 1` is what makes `(1−ε₀)⁻¹` finite. Finally `A ≥ 1 > 0` upgrades `A·‖u‖ = 0` a.e. to `u = 0`
a.e.

**The one genuinely new ingredient is linearity of `volterraOp`**, which is not free: it needs both
integrands integrable on each slice `(0,t]`, since `∫(f − g) = ∫f − ∫g` requires it. That is
`integrableOn_kernel_mul` below, and it is why the profile-finiteness hypotheses appear in
`volterraOp_sub` at all.

## Fidelity: no `alignment:` row for the uniqueness theorem itself

B123 §B2 *Scope choice* names this result exactly -- "a separate uniqueness theorem
identifying `ρ` with `ρ_Neu` almost everywhere" -- as the alternative to the a-priori `MemLp`
route the migration took. But **no paper states it as a lemma**, so there is no label to cite, and
inventing one would be precisely the defect the Stage-4 label cleanup removed. It is therefore
recorded as repo-side infrastructure with no row, exactly as `measurable_rhoNeumann` is.

What carries rows is the *consequence*: the two arbitrary-solution capstones at the end, which are
what `eq:main-density` and `eq:cor-L1` actually assert.

## Layering note

The abstract results here (`integrableOn_kernel_mul` through `eq_rhoNeumann_of_solves`) depend only
on the `DensityDecayTransfer` chain and are stated for an arbitrary kernel `K`. The import of
`GaussianSummation` is for the two `K_VP` corollaries at the end; nothing in the abstract half uses
the Gaussian layer.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped ENNReal BigOperators

namespace Volterra

variable {d : Nat}

/-! ## Slice integrability and linearity of the Volterra operator -/

/-- **Slice integrability.** For a measurable, profile-finite `f` and `t ≥ 0`, the Volterra
integrand `τ ↦ K(t−τ,k)·f(τ)` is integrable on the slice `(0,t]`.

Route: the weighted profile `A·‖f‖` is `L²` on `(0,∞)`, hence `L¹` on the **finite-measure** slice;
`A ≥ 1` drops the weight to give `f ∈ L¹((0,t])`; and the model kernel bound makes
`τ ↦ K(t−τ,k)` bounded there by `C*·δ·t`, since `0 ≤ t−τ ≤ t` and the Gaussian factor is `≤ 1`.

Regime: `0 ≤ t` and `k ≠ 0` (the kernel bound is stated only off the zero mode); parameters
`0 ≤ σ`, `0 ≤ λ`. **This is the hypothesis that makes `volterraOp` linear**, and hence the only
reason profile-finiteness appears in `volterraOp_sub`. -/
theorem integrableOn_kernel_mul {σ lam s : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k)
    {f : ℝ → ℂ} (hfmeas : Measurable f)
    (hf : MemLp (fun t => A σ lam s k t * ‖f t‖) 2 (volume.restrict (Set.Ioi 0)))
    {t : ℝ} (_ht : 0 ≤ t) :
    Integrable (fun τ => K (t - τ) k * f τ) (volume.restrict (Set.Ioc 0 t)) := by
  obtain ⟨hC0, hastar, hδ0, hKle⟩ := hKb
  have hsub : Set.Ioc 0 t ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
  haveI hfin : IsFiniteMeasure (volume.restrict (Set.Ioc 0 t)) := by
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  -- the weighted profile is `L¹` on the finite slice
  have hAf : Integrable (fun τ => A σ lam s k τ * ‖f τ‖) (volume.restrict (Set.Ioc 0 t)) :=
    (hf.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable one_le_two
  -- `A ≥ 1` drops the weight: `‖f‖ ≤ A·‖f‖`
  have hnorm : Integrable (fun τ => ‖f τ‖) (volume.restrict (Set.Ioc 0 t)) := by
    refine hAf.mono' hfmeas.norm.aestronglyMeasurable (ae_of_all _ (fun τ => ?_))
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h1 := one_le_A (s := s) hσ hlam k τ
    nlinarith [norm_nonneg (f τ)]
  have hfint : Integrable f (volume.restrict (Set.Ioc 0 t)) :=
    (integrable_norm_iff hfmeas.aestronglyMeasurable).mp hnorm
  -- the kernel slice is measurable and bounded on `(0,t]`
  have hKslice : Measurable fun τ => K (t - τ) k :=
    hKmeas.comp (measurable_const.sub measurable_id)
  have hKbound : ∀ᵐ τ ∂(volume.restrict (Set.Ioc 0 t)),
      ‖K (t - τ) k‖ ≤ Cstar * δ * t := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun τ hτ => ?_))
    have hτ0 : 0 ≤ t - τ := by have := hτ.2; linarith
    have hτt : t - τ ≤ t := by have := hτ.1; linarith
    have hgauss : Real.exp (-(astar * latticeNorm k ^ 2 * (t - τ) ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      positivity
    have hCδ : 0 ≤ Cstar * δ := mul_nonneg hC0 hδ0
    calc ‖K (t - τ) k‖
        ≤ Cstar * δ * (t - τ) * Real.exp (-(astar * latticeNorm k ^ 2 * (t - τ) ^ 2)) :=
          hKle (t - τ) hτ0 k hk
      _ ≤ Cstar * δ * (t - τ) * 1 :=
          mul_le_mul_of_nonneg_left hgauss (mul_nonneg hCδ hτ0)
      _ = Cstar * δ * (t - τ) := mul_one _
      _ ≤ Cstar * δ * t := mul_le_mul_of_nonneg_left hτt hCδ
  exact hfint.bdd_mul hKslice.aestronglyMeasurable hKbound

/-- **Linearity of the Volterra operator on profile-finite data.** For measurable, profile-finite
`f`, `g` and `t ≥ 0`,
`volterraOp K k (fun τ => f τ − g τ) t = volterraOp K k f t − volterraOp K k g t`.

`integral_sub` needs both integrands integrable on the slice, which is exactly
`integrableOn_kernel_mul`; the algebra is then `mul_sub`.

Regime: `0 ≤ t`, `k ≠ 0`, `0 ≤ σ`, `0 ≤ λ`. **Not free** -- without integrability the two sides can
differ, since a Bochner integral of a non-integrable function is `0` by convention. -/
theorem volterraOp_sub {σ lam s : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k)
    {f g : ℝ → ℂ} (hfmeas : Measurable f) (hgmeas : Measurable g)
    (hf : MemLp (fun t => A σ lam s k t * ‖f t‖) 2 (volume.restrict (Set.Ioi 0)))
    (hg : MemLp (fun t => A σ lam s k t * ‖g t‖) 2 (volume.restrict (Set.Ioi 0)))
    {t : ℝ} (ht : 0 ≤ t) :
    volterraOp K k (fun τ => f τ - g τ) t = volterraOp K k f t - volterraOp K k g t := by
  have hfint := integrableOn_kernel_mul hσ hlam hKb hk hKmeas hfmeas hf ht
  have hgint := integrableOn_kernel_mul hσ hlam hKb hk hKmeas hgmeas hg ht
  simp only [volterraOp_def]
  rw [← integral_sub hfint hgint]
  refine integral_congr_ae (ae_of_all _ (fun τ => ?_))
  simp only [mul_sub]

/-! ## Uniqueness -/

/-- **Uniqueness of the profile-finite solution** (the D-1 deliverable). Inside the smallness
window `ε₀ < 1`, two measurable profile-finite functions that both satisfy `eq:volterra` a.e. with
the **same** source agree a.e.

The source cancels on subtracting, so the difference `u` satisfies `u = T_K u` a.e.; the per-step
contraction gives `‖A·‖u‖‖₂ ≤ ε₀·‖A·‖u‖‖₂`; `ennreal_absorb_le` at `Y = 0` forces
`‖A·‖u‖‖₂ = 0`; and `A ≥ 1 > 0` turns that into `u = 0` a.e.

Regime: `ε₀ < 1` is **essential** -- it is what makes `(1−ε₀)⁻¹` finite, and at `ε₀ ≥ 1` the
Volterra equation genuinely can have several solutions. Profile finiteness of **both** is equally
essential: it is what makes the left-hand side finite, so that the absorption is not `∞ ≤ ∞`, and
what makes `volterraOp` linear in the first place. Parameters `0 ≤ σ`, `0 ≤ λ`, `0 ≤ s < 1`. -/
theorem volterraSolution_unique {σ lam s : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    {k : LatticeVec d} (hk : k ≠ 0) (hKmeas : Measurable fun r => K r k)
    (heps : eps0 σ lam s K < 1)
    {ρ₁ ρ₂ H : ℝ → ℂ} (hρ₁meas : Measurable ρ₁) (hρ₂meas : Measurable ρ₂)
    (hρ₁ : MemLp (fun t => A σ lam s k t * ‖ρ₁ t‖) 2 (volume.restrict (Set.Ioi 0)))
    (hρ₂ : MemLp (fun t => A σ lam s k t * ‖ρ₂ t‖) 2 (volume.restrict (Set.Ioi 0)))
    (h₁ : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ρ₁ t = H t + volterraOp K k ρ₁ t)
    (h₂ : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ρ₂ t = H t + volterraOp K k ρ₂ t) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ρ₁ t = ρ₂ t := by
  set μ := volume.restrict (Set.Ioi (0 : ℝ)) with hμ
  set u : ℝ → ℂ := fun t => ρ₁ t - ρ₂ t with hu
  have humeas : Measurable u := hρ₁meas.sub hρ₂meas
  -- the difference is profile-finite
  have huMem : MemLp (fun t => A σ lam s k t * ‖u t‖) 2 μ := by
    have hsum : MemLp (fun t => A σ lam s k t * ‖ρ₁ t‖ + A σ lam s k t * ‖ρ₂ t‖) 2 μ :=
      hρ₁.add hρ₂
    refine hsum.mono' ?_ (ae_of_all _ (fun t => ?_))
    · exact ((continuous_A hσ hs0 k).aestronglyMeasurable).mul humeas.norm.aestronglyMeasurable
    · have hA : 0 ≤ A σ lam s k t := A_nonneg σ lam s k t
      have htri : ‖u t‖ ≤ ‖ρ₁ t‖ + ‖ρ₂ t‖ := norm_sub_le _ _
      rw [Real.norm_of_nonneg (mul_nonneg hA (norm_nonneg _))]
      calc A σ lam s k t * ‖u t‖
          ≤ A σ lam s k t * (‖ρ₁ t‖ + ‖ρ₂ t‖) := mul_le_mul_of_nonneg_left htri hA
        _ = A σ lam s k t * ‖ρ₁ t‖ + A σ lam s k t * ‖ρ₂ t‖ := by ring
  -- the source cancels: `u = T_K u` a.e.
  have hfix : ∀ᵐ t ∂μ, u t = volterraOp K k u t := by
    have hpos : ∀ᵐ t ∂μ, (0:ℝ) < t := by
      rw [hμ]; exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t ht => ht))
    filter_upwards [h₁, h₂, hpos] with t ht₁ ht₂ htpos
    have hlin := volterraOp_sub hσ hlam hKb hk hKmeas hρ₁meas hρ₂meas hρ₁ hρ₂ htpos.le
    change ρ₁ t - ρ₂ t = volterraOp K k (fun τ => ρ₁ τ - ρ₂ τ) t
    rw [hlin, ht₁, ht₂]
    ring
  -- the contraction, then absorption at `Y = 0`
  have hcontract :=
    eLpNorm_A_volterraOp_le hσ hlam hs0 hs1 hKb hk hKmeas huMem
  have heq : eLpNorm (fun t => A σ lam s k t * ‖u t‖) 2 μ
      = eLpNorm (fun t => A σ lam s k t * ‖volterraOp K k u t‖) 2 μ := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [hfix] with t ht
    rw [ht]
  have hXle : eLpNorm (fun t => A σ lam s k t * ‖u t‖) 2 μ
      ≤ eps0 σ lam s K * eLpNorm (fun t => A σ lam s k t * ‖u t‖) 2 μ := by
    exact heq.trans_le hcontract
  have hzero : eLpNorm (fun t => A σ lam s k t * ‖u t‖) 2 μ = 0 := by
    have habs := ennreal_absorb_le (Y := 0) huMem.2.ne heps (by simpa using hXle)
    rw [mul_zero] at habs
    exact le_antisymm habs (zero_le _)
  -- `A ≥ 1 > 0` upgrades `A·‖u‖ = 0` a.e. to `u = 0` a.e.
  have hae : (fun t => A σ lam s k t * ‖u t‖) =ᵐ[μ] 0 :=
    (eLpNorm_eq_zero_iff
      (((continuous_A hσ hs0 k).aestronglyMeasurable).mul humeas.norm.aestronglyMeasurable)
      (by norm_num)).mp hzero
  filter_upwards [hae] with t ht
  have ht' : A σ lam s k t * ‖u t‖ = 0 := ht
  have h1 := one_le_A (s := s) hσ hlam k t
  have hnu : ‖u t‖ = 0 := by
    rcases mul_eq_zero.mp ht' with hA0 | hn
    · exact absurd hA0 (by linarith)
    · exact hn
  have hu0 : ρ₁ t - ρ₂ t = 0 := norm_eq_zero.mp hnu
  exact sub_eq_zero.mp hu0

/-- **Every profile-finite solution is the Neumann sum.** Inside the smallness window, a measurable
profile-finite `ρ` solving `eq:volterra` a.e. equals `rhoNeumann K k H` a.e.

Immediate from `volterraSolution_unique`, since `rhoNeumann` is itself such a solution
(`rhoNeumann_solves_volterra`, `memLp_A_rhoNeumann`). **This is the statement that converts every
"true of the constructed solution" result in the chain into "true of the solution".**

Regime: the smallness window `δ ≤ δ_β` with `0 < CintBeta` (which `memLp_A_rhoNeumann` and
`rhoNeumann_solves_volterra` both need, at `β = 0`), plus `ε₀ < 1`, `k ≠ 0`, and profile-finiteness
of `ρ` and of the source `H`. -/
theorem eq_rhoNeumann_of_solves {σ lam s : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    (hKmeasAll : ∀ k : LatticeVec d, Measurable fun r => K r k)
    (hCpos : 0 < CintBeta σ lam s 0 Cstar astar)
    (hδ : δ ≤ deltaBeta σ lam s 0 Cstar astar)
    (heps : eps0 σ lam s K < 1)
    {k : LatticeVec d} (hk : k ≠ 0)
    {ρ H : ℝ → ℂ} (hρmeas : Measurable ρ) (hHmeas : Measurable H)
    (hρ : MemLp (fun t => A σ lam s k t * ‖ρ t‖) 2 (volume.restrict (Set.Ioi 0)))
    (hH : MemLp (fun t => A σ lam s k t * ‖H t‖) 2 (volume.restrict (Set.Ioi 0)))
    (hvolt : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ρ t = H t + volterraOp K k ρ t) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ρ t = rhoNeumann K k H t := by
  have hNmeas : Measurable (rhoNeumann K k H) :=
    measurable_rhoNeumann hKmeasAll hHmeas k
  have hNmem : MemLp (fun t => A σ lam s k t * ‖rhoNeumann K k H t‖) 2
      (volume.restrict (Set.Ioi 0)) :=
    memLp_A_rhoNeumann hσ le_rfl hlam hs0 hs1 hKb hKmeasAll hCpos hδ hk hHmeas hH
  have hNsolves := rhoNeumann_solves_volterra hσ le_rfl hlam hs0 hs1 hKb hKmeasAll hCpos hδ hk
    hHmeas hH
  exact volterraSolution_unique hσ hlam hs0 hs1 hKb hk (hKmeasAll k) heps
    hρmeas hNmeas hρ hNmem hvolt hNsolves

/-! ## The arbitrary-solution capstones

`XnormSq` and `Xnorm` see only the a.e.-class of each mode, so uniqueness transports every bound
proved for `rhoNeumann` to an arbitrary profile-finite solution. -/

/-- The squared `X`-norm depends only on the per-mode a.e.-classes. Termwise `eLpNorm_congr_ae`
under `tsum_congr`; only the nonzero modes are summed, which is exactly where uniqueness applies. -/
theorem XnormSq_congr_ae {σ lam s : ℝ} {ρ ρ' : LatticeVec d → ℝ → ℂ}
    (h : ∀ k : LatticeVec d, k ≠ 0 →
      ρ k =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] ρ' k) :
    XnormSq σ lam s ρ = XnormSq σ lam s ρ' := by
  simp only [XnormSq_def]
  refine tsum_congr (fun k => ?_)
  have hk : eLpNorm (fun t => A σ lam s k.1 t * ‖ρ k.1 t‖) 2
        (volume.restrict (Set.Ioi 0))
      = eLpNorm (fun t => A σ lam s k.1 t * ‖ρ' k.1 t‖) 2
        (volume.restrict (Set.Ioi 0)) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [h k.1 k.2] with t ht
    rw [ht]
  rw [hk]

/-- The `X`-norm depends only on the per-mode a.e.-classes. -/
theorem Xnorm_congr_ae {σ lam s : ℝ} {ρ ρ' : LatticeVec d → ℝ → ℂ}
    (h : ∀ k : LatticeVec d, k ≠ 0 →
      ρ k =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] ρ' k) :
    Xnorm σ lam s ρ = Xnorm σ lam s ρ' := by
  simp only [Xnorm_def, XnormSq_congr_ae h]

/-- **`eq:main-density` for an arbitrary profile-finite solution.** Under the `K_VP` smallness
package, *any* per-mode measurable, profile-finite family `ρ` solving `eq:volterra` at every nonzero
mode satisfies `‖ρ‖_X ≤ 2·‖H‖_X` — not merely the constructed Neumann sum.

Route: `eq_rhoNeumann_of_solves` identifies `ρ k` with `rhoNeumann (K_VP α θ δ) k (H k)` a.e. at
each nonzero mode; `Xnorm_congr_ae` transports the norm; `K_VP_rhoNeumann_Xnorm_bound` gives the
bound.

Regime: the smallness window `δ ≤ deltaBeta σ lam s 0 |α| (θ/2)` with `α ≠ 0`, `0 < θ`, `0 ≤ δ`, and
`‖H‖_X < ⊤`. **The profile-finiteness hypothesis `hρ` is the one place this is narrower than Paper
B**, which quantifies over solutions with no finiteness assumption at all; see the module page's
`divergence:`. -/
theorem K_VP_arbitrary_Xnorm_bound {α θ δ σ lam s : ℝ}
    (halpha : α ≠ 0) (htheta : 0 < θ) (hdelta0 : 0 ≤ δ)
    (hsigma : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hdelta : δ ≤ deltaBeta σ lam s 0 |α| (θ / 2))
    {ρ H : LatticeVec d → ℝ → ℂ}
    (hρmeas : ∀ k : LatticeVec d, Measurable (ρ k))
    (hHmeas : ∀ k : LatticeVec d, Measurable (H k))
    (hρ : ∀ k : LatticeVec d, k ≠ 0 →
      MemLp (fun t => A σ lam s k t * ‖ρ k t‖) 2 (volume.restrict (Set.Ioi 0)))
    (hX : Xnorm σ lam s H < ⊤)
    (hvolt : ∀ k : LatticeVec d, k ≠ 0 →
      ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ρ k t = H k t + volterraOp (K_VP α θ δ) k (ρ k) t) :
    Xnorm σ lam s ρ ≤ 2 * Xnorm σ lam s H := by
  have hKb := K_VP_modelKernelBound (d := d) (α := α) hdelta0 htheta
  have hKmeas := measurable_K_VP_slice (d := d) α θ δ
  have hCpos := cintBeta_pos_beta0 halpha htheta hsigma hlam hs0 hs1
  have heps := (K_VP_eps0_le_half (d := d) halpha htheta hdelta0 hsigma hlam hs0 hs1 hdelta).2
  have hEq : ∀ k : LatticeVec d, k ≠ 0 →
      ρ k =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] rhoNeumann (K_VP α θ δ) k (H k) := by
    intro k hk
    exact eq_rhoNeumann_of_solves hsigma hlam hs0 hs1 hKb hKmeas hCpos hdelta heps hk
      (hρmeas k) (hHmeas k) (hρ k hk)
      (memLp_A_H_of_Xnorm_lt_top hsigma hs0 hX hHmeas hk) (hvolt k hk)
  rw [Xnorm_congr_ae hEq]
  exact K_VP_rhoNeumann_Xnorm_bound halpha htheta hdelta0 hsigma hlam hs0 hs1 hdelta hHmeas hX

end Volterra
