import LandauDamping.Volterra.DensityDecayTransfer

/-!
# Gaussian kernel -- the model Vlasov-Poisson kernel and its smallness package

Instantiates the abstract density-decay transfer at the **concrete** model VP kernel
`K_VP α θ δ t k = -α·δ·t·exp(-(θ/2·|k|²·t²))`, and discharges the two hypotheses every
downstream bound needs: the `ModelKernelBound` (`prop:KVP-model-bound`) and the smallness
`ε₀ ≤ 1/2 < 1` inside the window `δ ≤ δ₀` (`cor:eps0-small-package`), together with the
amplification bound `(1−ε₀)⁻¹ ≤ 2`.

The intervening content is the strict positivity of the integral-finiteness constant
`CintBeta` at `β = 0` (`prop:CintBeta-pos-beta0`), which is what makes the smallness window
`δ₀ = 1/(2·CintBeta)` nonempty: integrability of the moment integrand
(`lem:Cint-integrable`), then strict positivity of its integral
(`lem:Cint-integral-pos`), then positivity of `CintBeta` itself.

## Migration notes -- the velocity-frequency type

As in the six `DensityDecayTransfer` modules, the source's `latticeFreqSq k` is
`CylinderFourier.latticeNorm k ^ 2` (`latticeNorm_sq`) -- the same real number. Here that
re-typing is **load-bearing rather than cosmetic**: `K_VP`'s exponential argument must match
`ModelKernelBound`'s right-hand side *literally*, because `K_VP_modelKernelBound` closes by
`le_of_eq`. Both are therefore spelled `-(θ / 2 * latticeNorm k ^ 2 * t ^ 2)` with
`astar = θ / 2`, and the two exponents are syntactically identical. Changing the spelling of
either one alone would break that proof.

## The first section collapses -- four source declarations dropped

Per the Stage-1 rule *declaration parity is not a goal; an honest reuse index is*, the
source's `L1` section (`lem:lfsq-basic`) is not carried over: it re-proved in the `Volterra`
namespace what the base already has.

| dropped | replaced by |
|---|---|
| `latticeFreqSq_nonneg` | degenerate under `latticeNorm_sq`; `sq_nonneg` inline |
| `one_le_latticeFreqSq` | `CylinderFourier.one_le_latticeNorm_sq` |
| `one_le_sqrt_latticeFreqSq` | `CylinderFourier.one_le_latticeNorm` |
| `latticeFreqSq_time_scaling` | nothing -- source: "OPTIONAL, no downstream consumer" |

So this module declares **9** of the source's 13. That is a deliberate decision, not an
oversight; `lem:lfsq-basic` is recorded on the module page as covered by the base.

## Provenance and three corrected citations

Migrated from `PDE/HarmonicAnalysis/Volterra/GaussianKernel.lean` at TestProject tag
`phase4-volterra-split` (`adf5841`). Statements verbatim modulo the re-typing above.

**The source docstrings cite three tags that exist in no paper.** Resolved against
`Volterra_B123_All_Infrastructure.pedantic.tex` (the version of record) at tag
`phase4-tex-sources` (`07684c7`): `lem:model-kernel-bound`, `lem:Cint-pos` and
`lem:eps0-smallness` resolve nowhere. The declarations' `L<n>` work-order tags do translate,
to `prop:KVP-model-bound`, `prop:CintBeta-pos-beta0` and `cor:eps0-small-package`
respectively, and those are the labels used in the docstrings below and in the
`alignment:` rows. The `L<n>`/`D2` tags themselves are orchestrator work-order markers, not
labels, so they appear in no `label:` field.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped ENNReal BigOperators

namespace Volterra

variable {d : Nat}

/-! ## The model VP kernel `K_VP` and its `ModelKernelBound` (`def:KVP`, `prop:KVP-model-bound`)

The source's `L1` section is dropped here -- see the module docstring's table. Consumers
needing `1 ≤ |k|²` or `1 ≤ |k|` for `k ≠ 0` use `CylinderFourier.one_le_latticeNorm_sq` and
`CylinderFourier.one_le_latticeNorm` from the base directly. -/

/-- **Model VP kernel** (`def:KVP`)
`K_VP α θ δ t k = -α·δ·t·exp(-(θ/2·|k|²·t²))`, realified into `ℂ`.

The exponential argument is pinned to match `ModelKernelBound`'s right-hand side
`exp(-(astar · |k|² · t²))` **literally**, with `astar = θ/2` and the same
`latticeNorm k ^ 2` spelling: `K_VP_modelKernelBound` closes by `le_of_eq`, so the two
exponents must be syntactically identical, not merely equal.

Regime: all real `t` and all `k` (including `k = 0`); the sign conventions matter only
downstream, where `t ≥ 0` and `δ ≥ 0` turn the absolute values into the factors themselves. -/
noncomputable def K_VP (α θ δ : ℝ) : ℝ → LatticeVec d → ℂ :=
  fun t k => ((-α * δ * t * Real.exp (-(θ / 2 * latticeNorm k ^ 2 * t ^ 2)) : ℝ) : ℂ)

theorem K_VP_def (α θ δ : ℝ) (t : ℝ) (k : LatticeVec d) :
    K_VP α θ δ t k
      = ((-α * δ * t * Real.exp (-(θ / 2 * latticeNorm k ^ 2 * t ^ 2)) : ℝ) : ℂ) := rfl

/-- **`prop:KVP-model-bound`**: `K_VP α θ δ` satisfies the model Gaussian-in-time kernel bound
with constants `C* = |α|`, `a* = θ/2`, `δ`. The pointwise clause holds **with equality**:
`‖K_VP α θ δ t k‖ = |α|·δ·t·exp(-(θ/2·|k|²·t²))` for `t ≥ 0`, `δ ≥ 0`.

Regime: `0 ≤ δ` and `0 < θ` (the latter is what makes `a* = θ/2 > 0`, required by
`ModelKernelBound`); the pointwise clause is quantified over `t ≥ 0` and `k ≠ 0`, though
equality in fact holds at every `k`. -/
theorem K_VP_modelKernelBound {α θ δ : ℝ} (hδ : 0 ≤ δ) (hθ : 0 < θ) :
    ModelKernelBound (K_VP (d := d) α θ δ) |α| (θ / 2) δ := by
  refine ⟨abs_nonneg α, by linarith, hδ, ?_⟩
  intro t ht k hk
  have hE : (0 : ℝ) ≤ Real.exp (-(θ / 2 * latticeNorm k ^ 2 * t ^ 2)) := (Real.exp_pos _).le
  -- pointwise clause holds with equality `|α|·δ·t·exp(...) = |α|·δ·t·exp(...)`
  apply le_of_eq
  rw [K_VP_def, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg hδ, abs_of_nonneg ht, abs_of_nonneg hE]

/-! ## Integrability of the `β = 0` moment integrand (`lem:Cint-integrable`) -/

/-- **`lem:Cint-integrable`**: for `0 < a`, `0 ≤ σ`, `0 ≤ lam`, `0 ≤ s < 1`, the `β = 0`
`CintBeta` integrand `u ↦ u·e^{-(a·u²)}·(1+u²)^{σ/2}·e^{lam·u^s}` is integrable on `(0,∞)`.

This is the Part A moment lemma
`OneDimIntegralEstimates.integrableOn_mul_exp_neg_mul_sq_one_add_sq_rpow_mul_exp_rpow`
specialized at `n = σ`; the only difference is the exponent form `-a·u²` (Part A) versus the
`CintBeta` form `-(a·u²)`, reconciled by `neg_mul`.

Regime: `(0, ∞)`, `0 < a` (Gaussian decay is what gives integrability at `+∞`), `0 ≤ σ`,
`0 ≤ lam`, `0 ≤ s < 1` -- the sub-Gaussian growth `e^{lam·u^s}` must lose to `e^{-a u²}`,
which needs `s < 2`; `s < 1` is inherited verbatim and is stronger than required. -/
theorem cint_integrand_integrableOn {a σ lam s : ℝ}
    (ha : 0 < a) (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    IntegrableOn
      (fun u => u * Real.exp (-(a * u ^ 2)) * (1 + u ^ 2) ^ (σ / 2) * Real.exp (lam * u ^ s))
      (Set.Ioi 0) := by
  have h := OneDimIntegralEstimates.integrableOn_mul_exp_neg_mul_sq_one_add_sq_rpow_mul_exp_rpow
    (a := a) (n := σ) (lam := lam) (s := s) ha hσ hlam hs0 hs1
  simpa only [neg_mul] using h

/-! ## Strict positivity of the `β = 0` integral (`lem:Cint-integral-pos`) -/

/-- **`lem:Cint-integral-pos`**: for `0 < a`, `0 ≤ σ`, `0 ≤ lam`, `0 ≤ s < 1`, the `β = 0`
integral `I = ∫_{(0,∞)} u·e^{-(a·u²)}·(1+u²)^{σ/2}·e^{lam·u^s} du` is strictly positive.

The integrand `g` is strictly positive on `(0,∞)` (each factor is: `u > 0`, both exponentials
are positive, and `(1+u²)^{σ/2} > 0` since its base is). With integrability
(`cint_integrand_integrableOn`) and a.e. nonnegativity,
`setIntegral_pos_iff_support_of_nonneg_ae` reduces `0 < I` to
`0 < volume (support g ∩ (0,∞))`; since `g > 0` on `(0,∞)`, the support contains `(0,∞)`,
whose volume is `∞`.

Regime: as `cint_integrand_integrableOn`. This delivers the **qualitative** `0 < I` only --
the source's explicit lower bound `I ≥ ½·e^{-a}` is one quantitative route and is not needed
by anything downstream, which wants exactly the nonemptiness of the smallness window. -/
theorem cint_integral_pos {a σ lam s : ℝ}
    (ha : 0 < a) (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 < ∫ u in Set.Ioi 0,
      u * Real.exp (-(a * u ^ 2)) * (1 + u ^ 2) ^ (σ / 2) * Real.exp (lam * u ^ s) := by
  set g : ℝ → ℝ := fun u =>
    u * Real.exp (-(a * u ^ 2)) * (1 + u ^ 2) ^ (σ / 2) * Real.exp (lam * u ^ s) with hg
  -- `g` is strictly positive on `(0,∞)`.
  have hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < g u := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hu
    have hr : (0 : ℝ) < (1 + u ^ 2) ^ (σ / 2) := Real.rpow_pos_of_pos (by positivity) _
    have he1 : (0 : ℝ) < Real.exp (-(a * u ^ 2)) := Real.exp_pos _
    have he2 : (0 : ℝ) < Real.exp (lam * u ^ s) := Real.exp_pos _
    simp only [hg]
    positivity
  -- a.e. nonnegativity on the restricted measure, plus integrability.
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] g :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu => (hpos u hu).le
  have hint : IntegrableOn g (Set.Ioi 0) :=
    cint_integrand_integrableOn ha hσ hlam hs0 hs1
  -- Reduce strict positivity of the integral to positivity of the support measure.
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  -- `(0,∞) ⊆ support g ∩ (0,∞)`, and `volume (0,∞) = ∞ > 0`.
  have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support g ∩ Set.Ioi 0 :=
    fun u hu => ⟨Function.mem_support.2 (hpos u hu).ne', hu⟩
  have hmono : volume (Set.Ioi (0 : ℝ)) ≤ volume (Function.support g ∩ Set.Ioi 0) :=
    measure_mono hsub
  rw [Real.volume_Ioi] at hmono
  exact lt_of_lt_of_le ENNReal.zero_lt_top hmono

/-! ## Strict positivity of `CintBeta` at `β = 0` (`prop:CintBeta-pos-beta0`) -/

/-- **`prop:CintBeta-pos-beta0`**: at `β = 0` with `C* = |α|`, `a* = θ/2`, the
integral-finiteness constant `CintBeta σ lam s 0 |α| (θ/2)` is strictly positive.

Unfolding `CintBeta` gives `|α| · 2^(σ/2) · I`, where the integral exponent `(σ+0)/2` reduces
to `σ/2` by `add_zero`, so the integral is exactly `cint_integral_pos`'s `I` at `a = θ/2 > 0`.
Positivity is then `mul_pos` of `|α| > 0` (`abs_pos`), `2^(σ/2) > 0` and `I > 0`.

Regime: `α ≠ 0` is essential and is the only place nonvanishing of the coupling is used --
at `α = 0` the kernel is identically zero, `CintBeta = 0`, and the smallness window
`δ₀ = 1/(2·CintBeta)` degenerates. Also `0 < θ`, `0 ≤ σ`, `0 ≤ lam`, `0 ≤ s < 1`. -/
theorem cintBeta_pos_beta0 {α θ σ lam s : ℝ}
    (hα : α ≠ 0) (hθ : 0 < θ) (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 < CintBeta σ lam s 0 |α| (θ / 2) := by
  unfold CintBeta
  -- the `(σ+0)/2` exponent reduces to `σ/2`, matching the integrand above exactly.
  simp only [add_zero]
  have hα' : (0 : ℝ) < |α| := abs_pos.mpr hα
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (σ / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hI : (0 : ℝ) < ∫ u in Set.Ioi 0,
      u * Real.exp (-(θ / 2 * u ^ 2)) * (1 + u ^ 2) ^ (σ / 2) * Real.exp (lam * u ^ s) :=
    cint_integral_pos (by linarith) hσ hlam hs0 hs1
  exact mul_pos (mul_pos hα' h2) hI

/-! ## The `K_VP` smallness package (`cor:eps0-small-package`) -/

/-- **Measurability of the `K_VP` per-mode slice**: for each lattice vector `k`, the map
`r ↦ K_VP α θ δ r k` is measurable. It is in fact continuous -- `Complex.ofReal` of a product
of continuous real factors (`r`, and a Gaussian `exp(-(θ/2·|k|²·r²))`) -- since
`latticeNorm k ^ 2` is a constant in `r`.

Regime: every `α, θ, δ` and every `k`, with no sign or nonvanishing hypotheses. -/
theorem measurable_K_VP_slice (α θ δ : ℝ) (k : LatticeVec d) :
    Measurable fun r => K_VP (d := d) α θ δ r k := by
  have hc : Continuous fun r : ℝ => K_VP (d := d) α θ δ r k := by
    simp only [K_VP]
    fun_prop
  exact hc.measurable

/-- **`cor:eps0-small-package`**: under the smallness threshold
`δ ≤ δ₀ := deltaBeta σ lam s 0 |α| (θ/2)`, the model VP kernel `K_VP α θ δ` has mode-uniform
Volterra constant `ε₀ ≤ 1/2`, and in particular `ε₀ < 1`.

Applies the transfer machinery at `β = 0`, `C* = |α|`, `a* = θ/2`: `K_VP_modelKernelBound`
supplies `hKb`, `cintBeta_pos_beta0` supplies `0 < CintBeta`, and `measurable_K_VP_slice`
supplies per-mode measurability. Then `epsBeta_le_half` gives `ε_β ≤ ofReal(1/2)`, chained
through `eps0_le_epsBeta` to `ε₀ ≤ ofReal(1/2)`; the strict bound `ε₀ < 1` comes from
`eps0_lt_one` on the same hypothesis bundle, **not** weakened from `≤ 1/2`.

Regime: the window `δ ≤ δ₀` with `0 ≤ δ`, `α ≠ 0`, `0 < θ`, `0 ≤ σ`, `0 ≤ lam`, `0 ≤ s < 1`.
This is the conjunction the whole Gaussian development rests on: it is what lets every
`eps0 … < 1` hypothesis downstream be discharged for a concrete kernel. -/
theorem K_VP_eps0_le_half {α θ δ σ lam s : ℝ}
    (hα : α ≠ 0) (hθ : 0 < θ) (hδ0 : 0 ≤ δ) (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hδ : δ ≤ deltaBeta σ lam s 0 |α| (θ / 2)) :
    eps0 σ lam s (K_VP (d := d) α θ δ) ≤ ENNReal.ofReal (1 / 2)
      ∧ eps0 σ lam s (K_VP (d := d) α θ δ) < 1 := by
  have hKmeas : ∀ k : LatticeVec d, Measurable fun r => K_VP (d := d) α θ δ r k :=
    measurable_K_VP_slice α θ δ
  have hKb : ModelKernelBound (K_VP (d := d) α θ δ) |α| (θ / 2) δ :=
    K_VP_modelKernelBound hδ0 hθ
  have hCpos : 0 < CintBeta σ lam s 0 |α| (θ / 2) :=
    cintBeta_pos_beta0 hα hθ hσ hlam hs0 hs1
  refine ⟨?_, ?_⟩
  · exact le_trans (eps0_le_epsBeta le_rfl _)
      (epsBeta_le_half hσ le_rfl hlam hs0 hs1 hKb hKmeas hCpos hδ)
  · exact eps0_lt_one hσ le_rfl hlam hs0 hs1 hKb hKmeas hCpos hδ

/-- **The Neumann amplification factor for `K_VP` is at most `2`**: inside the smallness
window, `(1−ε₀)⁻¹ ≤ 2`. Since `ε₀ ≤ 1/2 = 2⁻¹` in `ℝ≥0∞`, `1 − ε₀ ≥ 1 − 2⁻¹ = 2⁻¹`, so
antitone inversion gives `(1−ε₀)⁻¹ ≤ (2⁻¹)⁻¹ = 2`.

Regime: identical to `K_VP_eps0_le_half`. The arithmetic is entirely in `ℝ≥0∞`, where the
truncated subtraction is exact because `ε₀ ≤ 2⁻¹ < 1`. This is the constant that turns every
`(1−ε₀)⁻¹` in the transfer estimates into the explicit `2` of the Gaussian capstone. -/
theorem K_VP_inv_one_sub_eps0_le_two {α θ δ σ lam s : ℝ}
    (hα : α ≠ 0) (hθ : 0 < θ) (hδ0 : 0 ≤ δ) (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hδ : δ ≤ deltaBeta σ lam s 0 |α| (θ / 2)) :
    (1 - eps0 σ lam s (K_VP (d := d) α θ δ))⁻¹ ≤ 2 := by
  have he : eps0 σ lam s (K_VP (d := d) α θ δ) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have h := (K_VP_eps0_le_half (d := d) hα hθ hδ0 hσ hlam hs0 hs1 hδ).1
    rwa [show ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]] at h
  have hhalf : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
    rw [← two_mul]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hlow : (2 : ℝ≥0∞)⁻¹ ≤ 1 - eps0 σ lam s (K_VP (d := d) α θ δ) := by
    calc (2 : ℝ≥0∞)⁻¹ = 1 - 2⁻¹ := by
            rw [← hhalf, ENNReal.add_sub_cancel_right (by norm_num)]
      _ ≤ 1 - eps0 σ lam s (K_VP (d := d) α θ δ) := tsub_le_tsub_left he 1
  calc (1 - eps0 σ lam s (K_VP (d := d) α θ δ))⁻¹
      ≤ ((2 : ℝ≥0∞)⁻¹)⁻¹ := ENNReal.inv_le_inv' hlow
    _ = 2 := inv_inv 2

end Volterra
