import LandauDamping.Volterra.GaussianKernel

/-!
# Gaussian kernel -- the constructed-solution `X`-norm bound

Turns the abstract transfer into a statement about the **constructed** Neumann solution, and
then into the explicit `‖ρ_N‖_X ≤ 2·‖H‖_X` for the model VP kernel.

Two jobs, in sequence:

* **`X`-norm bookkeeping** (`lem:finite-tsum-summand` → `lem:cancel-lattice-weight` →
  `prop:Xnorm-finite-to-per-mode` → `prop:Xnorm-finite-to-MemLp`): unpack a finite *global*
  `X`-norm into the *per-mode* `MemLp` package that Part A's transfer estimates take as a
  hypothesis. This is pure plumbing, but it is the plumbing that makes the abstract surface
  usable -- without it every consumer would have to assume per-mode membership by hand.
* **the capstone** (`thm:rhoNeumann-Xnorm-bound`): instantiate `Xnorm_volterraSolution_le` at
  `ρ := ρ_N` and discharge all four of its `ρ`-specific hypotheses, then specialize to `K_VP`
  and replace `(1−ε₀)⁻¹` by the explicit `2`.

## This is where the `partial` rows of the abstract chain become `proved`

`DecayTransfer` and `SummaryExport` record their transfer estimates as `status: partial`,
because they assume the a-priori profile finiteness `A·‖ρ‖ ∈ L²` that Paper A instead derives
from the Neumann representation. **That divergence closes here.** At `ρ = ρ_N` the hypothesis is
supplied by `memLp_A_rhoNeumann`, and the Volterra identity by `rhoNeumann_solves_volterra`, so
`rhoNeumann_Xnorm_bound` and `K_VP_rhoNeumann_Xnorm_bound` are unconditional in that respect
and their rows are `proved`. This is the "first branch" of B123 §B2's *Scope choice*; the
alternative (a uniqueness theorem identifying an arbitrary solution with `ρ_N`) remains
unformalized, which is why Paper B's arbitrary-solution `eq:main-density` is still recorded
`not-formalized` on this page.

## The principal risk: global measurability of `ρ_N`

`Xnorm_volterraSolution_le` wants `Measurable (ρ k)` **everywhere**, but the chain only had
a.e. strong measurability, inside `memLp_A_rhoNeumann`. Mathlib has no `Measurable.tsum` for
normed-space-valued series, so `measurable_rhoNeumann` builds the genuine `Measurable` by hand
via the unconditional-summability set and an indicator. It carries no paper label -- the papers
never raise the question -- and it is the one declaration here doing real work rather than
bookkeeping.

## Migration notes -- the velocity-frequency type

As in the modules before it, the source's `Real.sqrt (latticeFreqSq k)` is `latticeNorm k`
(`latticeNorm_sq`), the same real number. Two consequences:

* `cancel_lattice_weight` is stated with the weight `ENNReal.ofReal (latticeNorm k)`, which is
  exactly the weight this repo's `XnormSq` carries, so it composes with `XnormSq_def` with no
  bridging step;
* its `1 ≤ weight` step is `CylinderFourier.one_le_latticeNorm hk` from the base, replacing the
  source's own `one_le_sqrt_latticeFreqSq` -- one of the four declarations the `GaussianKernel`
  collapse dropped, so this is where that reuse is cashed in.

The source's second import, `Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable`
(for `StronglyMeasurable.measurableSet_exists_tendsto`), is subsumed by the wholesale
`import Mathlib` at the head of the `DensityDecayTransfer` chain and is not repeated.

## Provenance and a fourth corrected citation

Migrated from `PDE/HarmonicAnalysis/Volterra/GaussianMain.lean` at TestProject tag
`phase4-volterra-split` (`adf5841`). All 7 declarations carried over under their own names;
statements verbatim modulo the re-typing above.

`K_VP_rhoNeumann_Xnorm_bound`'s source docstring cites **`cor:K_VP-B1-smallness`, which
resolves nowhere** -- the fourth such stale citation in this slice, after the three corrected
in `GaussianKernel`. Resolved against `Volterra_B123_All_Infrastructure.pedantic.tex` at tag
`phase4-tex-sources` (`07684c7`): the "in particular ... `≤ 2‖H‖_X`" claim is the **second
clause** of `thm:rhoNeumann-Xnorm-bound` (line 509–513), conditioned there on
`cor:eps0-small-package`. So that theorem's two clauses map to this module's two capstones --
the abstract `(1−ε₀)⁻¹` bound to `rhoNeumann_Xnorm_bound` and the explicit `2` to
`K_VP_rhoNeumann_Xnorm_bound` -- and both rows carry the same label against different
declarations.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped ENNReal BigOperators

namespace Volterra

variable {d : Nat}

/-! ## A summand of a finite `ENNReal` tsum is finite (`lem:finite-tsum-summand`) -/

/-- If the `ENNReal`-valued tsum `∑' i, a i` is finite, then every individual summand `a k0`
is finite.

Regime: a **fully general** index type `I` and no hypotheses beyond finiteness of the sum --
deliberately so, since it is applied at the subtype index `{k // k ≠ 0}` that `XnormSq` uses.
In `ℝ≥0∞` this needs no summability side condition: `a k0 ≤ ∑' i, a i` always. -/
theorem tsum_summand_ne_top {I : Type*} {a : I → ℝ≥0∞} (h : tsum a ≠ ⊤) (k0 : I) :
    a k0 ≠ ⊤ :=
  ne_top_of_le_ne_top h (ENNReal.le_tsum k0)

/-! ## Cancelling a positive lattice weight preserves finiteness
(`lem:cancel-lattice-weight`) -/

/-- For a nonzero lattice vector `k`, the separation weight `ENNReal.ofReal (|k|)` is `≥ 1`
(`CylinderFourier.one_le_latticeNorm`), so finiteness of the weighted quantity `weight * B`
gives finiteness of the unweighted `B`: `B ≤ weight * B` by `le_mul_of_one_le_left`, and
finiteness is downward closed.

Regime: `k ≠ 0` is essential and is exactly what gives `1 ≤ |k|` -- at `k = 0` the weight is
`0` and the implication fails in the strongest possible way (`0 * B = 0 ≠ ⊤` for every `B`,
including `B = ⊤`). Any `B : ℝ≥0∞`. -/
theorem cancel_lattice_weight {k : LatticeVec d} (hk : k ≠ 0) {B : ℝ≥0∞}
    (h : ENNReal.ofReal (latticeNorm k) * B ≠ ⊤) : B ≠ ⊤ := by
  have hw : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (latticeNorm k) :=
    ENNReal.one_le_ofReal.mpr (one_le_latticeNorm hk)
  have hle : B ≤ ENNReal.ofReal (latticeNorm k) * B :=
    le_mul_of_one_le_left bot_le hw
  exact ne_top_of_le_ne_top h hle

/-! ## Finite `X`-norm gives a per-mode finite `eLpNorm`
(`prop:Xnorm-finite-to-per-mode`) -/

/-- **`prop:Xnorm-finite-to-per-mode`**: if the mixed `ℓ²_k` `X`-norm of the Fourier family `H`
is finite, then at every nonzero mode `k` the per-mode weighted `L²` seminorm
`‖A(·,k)·‖H(·,k)‖‖_{L²(0,∞)}` is finite.

`Xnorm = XnormSq^{1/2}`, so `Xnorm < ⊤` forces `XnormSq < ⊤` (an `rpow` at a positive exponent
preserves `⊤`). Unfolding `XnormSq` as a tsum over `{k ≠ 0}`, `tsum_summand_ne_top` extracts
the summand at the subtype index `⟨k, hk⟩`, `cancel_lattice_weight` drops the `|k|` weight, and
`a² = ⊤ → a = ⊤` finishes.

Regime: all nonzero modes, `(0, ∞)`, exponent `2`; no sign hypotheses on the parameters, since
every step is `ℝ≥0∞` order arithmetic. -/
theorem eLpNorm_A_H_lt_top_of_Xnorm_lt_top {σ lam s : ℝ} {H : LatticeVec d → ℝ → ℂ}
    (hX : Xnorm σ lam s H < ⊤) {k : LatticeVec d} (hk : k ≠ 0) :
    eLpNorm (fun t => A σ lam s k t * ‖H k t‖) 2 (volume.restrict (Set.Ioi 0)) < ⊤ := by
  -- `Xnorm < ⊤` forces `XnormSq < ⊤`.
  have hXsq : XnormSq σ lam s H ≠ ⊤ := by
    intro htop
    rw [Xnorm_def, htop, ENNReal.top_rpow_of_pos (by norm_num)] at hX
    exact (lt_irrefl _ hX)
  -- Unfold the squared norm as a tsum over `{k ≠ 0}`.
  rw [XnormSq_def] at hXsq
  -- the summand at the subtype index `⟨k, hk⟩` is finite.
  have hsummand := tsum_summand_ne_top hXsq ⟨k, hk⟩
  -- cancel the positive lattice weight.
  have hsq := cancel_lattice_weight hk hsummand
  -- A square is `⊤` only if its base is, so the `eLpNorm` itself is finite.
  rw [lt_top_iff_ne_top]
  intro htop
  rw [htop] at hsq
  exact hsq (ENNReal.top_pow (by norm_num))

/-! ## Finite `X`-norm gives a per-mode weighted `MemLp 2` package
(`prop:Xnorm-finite-to-MemLp`) -/

/-- **`prop:Xnorm-finite-to-MemLp`**: if the `X`-norm of `H` is finite and each mode `H k` is
measurable, then at every nonzero mode the weighted profile `t ↦ A(t,k)·‖H(k,t)‖` lies in
`L²(0,∞)`.

`MemLp` packages `AEStronglyMeasurable` with a finite `eLpNorm`: measurability from
`continuous_A hσ hs0 k` times `(hHmeas k).norm`, finiteness from
`eLpNorm_A_H_lt_top_of_Xnorm_lt_top`.

Regime: all nonzero modes, `(0, ∞)`, exponent `2`; `0 ≤ σ` and `0 ≤ s` are needed only for the
continuity of `A`. **This is the declaration the whole abstract surface is waiting for** -- it
converts the one global hypothesis a user can actually check (`‖H‖_X < ∞`) into the per-mode
packages every transfer estimate assumes. -/
theorem memLp_A_H_of_Xnorm_lt_top {σ lam s : ℝ} (hσ : 0 ≤ σ) (hs0 : 0 ≤ s)
    {H : LatticeVec d → ℝ → ℂ} (hX : Xnorm σ lam s H < ⊤)
    (hHmeas : ∀ k, Measurable (H k)) {k : LatticeVec d} (hk : k ≠ 0) :
    MemLp (fun t => A σ lam s k t * ‖H k t‖) 2 (volume.restrict (Set.Ioi 0)) :=
  ⟨(continuous_A hσ hs0 k).aestronglyMeasurable.mul (hHmeas k).norm.aestronglyMeasurable,
    eLpNorm_A_H_lt_top_of_Xnorm_lt_top hX hk⟩

/-! ## Global measurability of the Neumann profile (the principal risk) -/

/-- **Global (everywhere) measurability of the Neumann profile**
`ρ_N = ∑' n, (volterraOp K k)^[n] H`.

This supplies the `hρmeas : ∀ k, Measurable (ρ k)` binder of `Xnorm_volterraSolution_le`, which
the chain otherwise only had on the restricted measure (a.e., inside `memLp_A_rhoNeumann`).
Mathlib has no `Measurable.tsum` for normed-space-valued series, so the genuine `Measurable` is
built by hand:

* each iterate is measurable (`measurable_volterraOp_iterate`), hence so is every finite
  partial sum over a `Finset ℕ`;
* the **unconditional-summability set**
  `S = {t | ∃ c, Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, …) atTop (𝓝 c)}` is definitionally
  `{t | Summable …}`, and is measurable by
  `StronglyMeasurable.measurableSet_exists_tendsto` (`ℂ` is completely metrizable and
  `Finset ℕ` is a countable index with countably generated `atTop`);
* the sequential partial-sum limit is strongly measurable by `StronglyMeasurable.limUnder`;
* `ρ_N = S.indicator (that limit)` **everywhere** -- on `S` the partial sums converge to the
  `tsum`, and off `S` both sides vanish (`tsum_eq_zero_of_not_summable`).

Regime: every kernel `K` with measurable per-mode slices, every measurable `H`, every `k`
(including `k = 0`) -- no smallness, no parameter signs, no a.e. qualifier. The strength of the
conclusion is the point: it is `Measurable`, not `AEStronglyMeasurable`. -/
theorem measurable_rhoNeumann {K : ℝ → LatticeVec d → ℂ}
    (hKmeas : ∀ k, Measurable fun r => K r k) {H : ℝ → ℂ} (hHmeas : Measurable H)
    (k : LatticeVec d) : Measurable (rhoNeumann K k H) := by
  classical
  -- every iterate is measurable
  have hgmeas : ∀ n : ℕ, Measurable ((volterraOp K k)^[n] H) :=
    fun n => measurable_volterraOp_iterate (hKmeas k) hHmeas n
  -- the unconditional-summability set (= `{t | Summable …}`) is measurable
  have hSet : MeasurableSet
      {t : ℝ | ∃ c, Filter.Tendsto
        (fun s : Finset ℕ => ∑ n ∈ s, (volterraOp K k)^[n] H t) Filter.atTop (nhds c)} := by
    refine MeasureTheory.StronglyMeasurable.measurableSet_exists_tendsto
      (f := fun (s : Finset ℕ) (t : ℝ) => ∑ n ∈ s, (volterraOp K k)^[n] H t) (fun s => ?_)
    exact (Finset.measurable_sum s (fun n _ => hgmeas n)).stronglyMeasurable
  -- the sequential partial-sum limit is strongly measurable
  have hLim : MeasureTheory.StronglyMeasurable
      (fun t => Filter.limUnder Filter.atTop
        (fun N : ℕ => ∑ n ∈ Finset.range N, (volterraOp K k)^[n] H t)) := by
    refine MeasureTheory.StronglyMeasurable.limUnder
      (f := fun (N : ℕ) (t : ℝ) => ∑ n ∈ Finset.range N, (volterraOp K k)^[n] H t) (fun N => ?_)
    exact (Finset.measurable_sum (Finset.range N) (fun n _ => hgmeas n)).stronglyMeasurable
  -- `ρ_N` is the indicator of the summability set applied to that limit (pointwise everywhere)
  have hEq : rhoNeumann K k H
      = Set.indicator
          {t : ℝ | ∃ c, Filter.Tendsto
            (fun s : Finset ℕ => ∑ n ∈ s, (volterraOp K k)^[n] H t) Filter.atTop (nhds c)}
          (fun t => Filter.limUnder Filter.atTop
            (fun N : ℕ => ∑ n ∈ Finset.range N, (volterraOp K k)^[n] H t)) := by
    funext t
    rw [rhoNeumann_def]
    by_cases ht : Summable (fun n => (volterraOp K k)^[n] H t)
    · have htmem : t ∈ {t : ℝ | ∃ c, Filter.Tendsto
          (fun s : Finset ℕ => ∑ n ∈ s, (volterraOp K k)^[n] H t) Filter.atTop (nhds c)} :=
        ⟨_, ht.hasSum⟩
      rw [Set.indicator_of_mem htmem]
      exact (ht.hasSum.tendsto_sum_nat.limUnder_eq).symm
    · have htnmem : t ∉ {t : ℝ | ∃ c, Filter.Tendsto
          (fun s : Finset ℕ => ∑ n ∈ s, (volterraOp K k)^[n] H t) Filter.atTop (nhds c)} :=
        fun h => ht h
      rw [Set.indicator_of_notMem htnmem, tsum_eq_zero_of_not_summable ht]
  rw [hEq]
  exact hLim.measurable.indicator hSet

/-! ## The constructed-solution `X`-norm bound (`thm:rhoNeumann-Xnorm-bound`, first clause) -/

/-- **`X`-norm bound for the constructed Neumann solution**, i.e. the first clause of
`thm:rhoNeumann-Xnorm-bound`: instantiating the abstract `Xnorm_volterraSolution_le` at
`ρ := fun k => ρ_N(K,k,H k)` gives `‖ρ_N‖_X ≤ (1−ε₀)⁻¹·‖H‖_X`.

All four `ρ`-specific inputs of the abstract surface are discharged at the instantiation:

* `hρmeas` from `measurable_rhoNeumann`;
* `hρ` (`A·‖ρ_N‖ ∈ L²`) from `memLp_A_rhoNeumann` at `β = 0`, fed the per-mode `hH`;
* `hH` (`A·‖H‖ ∈ L²`) from `memLp_A_H_of_Xnorm_lt_top`;
* `hvolt` (the a.e. Volterra equation) from `rhoNeumann_solves_volterra` at `β = 0`.

Regime: all nonzero modes, `(0, ∞)`, exponent `2`; `0 ≤ σ`, `0 ≤ λ`, `0 ≤ s < 1`, `ε₀ < 1`,
and -- this is where they enter -- the positivity/window inputs `0 < CintBeta … 0 …` and
`δ ≤ deltaBeta … 0 …`, both required by `memLp_A_rhoNeumann` and
`rhoNeumann_solves_volterra` at `β = 0`. The abstract constant `(1−ε₀)⁻¹` is preserved
verbatim; nothing about it is specialized here. -/
theorem rhoNeumann_Xnorm_bound {σ lam s : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    {K : ℝ → LatticeVec d → ℂ} {Cstar astar δ : ℝ} (hKb : ModelKernelBound K Cstar astar δ)
    (hKmeas : ∀ k : LatticeVec d, Measurable fun r => K r k)
    (hCpos : 0 < CintBeta σ lam s 0 Cstar astar)
    (hδ : δ ≤ deltaBeta σ lam s 0 Cstar astar)
    (heps : eps0 σ lam s K < 1)
    {H : LatticeVec d → ℝ → ℂ} (hHmeas : ∀ k, Measurable (H k))
    (hX : Xnorm σ lam s H < ⊤) :
    Xnorm σ lam s (fun k => rhoNeumann K k (H k))
      ≤ (1 - eps0 σ lam s K)⁻¹ * Xnorm σ lam s H :=
  Xnorm_volterraSolution_le (ρ := fun k => rhoNeumann K k (H k))
    hσ hlam hs0 hs1 hKb hKmeas heps
    (fun k => measurable_rhoNeumann hKmeas (hHmeas k) k)
    (fun k hk => memLp_A_rhoNeumann hσ le_rfl hlam hs0 hs1 hKb hKmeas hCpos hδ hk (hHmeas k)
      (memLp_A_H_of_Xnorm_lt_top hσ hs0 hX hHmeas hk))
    (fun _k hk => memLp_A_H_of_Xnorm_lt_top hσ hs0 hX hHmeas hk)
    (fun k hk => rhoNeumann_solves_volterra hσ le_rfl hlam hs0 hs1 hKb hKmeas hCpos hδ hk
      (hHmeas k) (memLp_A_H_of_Xnorm_lt_top hσ hs0 hX hHmeas hk))

/-! ## The explicit `≤ 2‖H‖_X` for the model VP kernel
(`thm:rhoNeumann-Xnorm-bound`, second clause) -/

/-- **The capstone**: `‖ρ_N(K_VP, ·, H)‖_X ≤ 2·‖H‖_X`, i.e. the "in particular" clause of
`thm:rhoNeumann-Xnorm-bound` under the `β = 0` Gaussian smallness package.

Specializes `rhoNeumann_Xnorm_bound` at `K := K_VP α θ δ` with `C* = |α|`, `a* = θ/2`, `β = 0`,
then replaces the abstract amplification factor `(1−ε₀)⁻¹` by the explicit `2`. The
`K`-specific inputs are discharged entirely by the `GaussianKernel` facts:

* `hKb` from `K_VP_modelKernelBound`,
* `hKmeas` from `measurable_K_VP_slice`,
* `hCpos` from `cintBeta_pos_beta0` (at `Cstar = |α|`, `astar = θ/2`, `β = 0`),
* `hδ` from the threshold hypothesis,
* `heps` from the strict half of `K_VP_eps0_le_half`;

and the factor is bounded via `K_VP_inv_one_sub_eps0_le_two` and `mul_le_mul_right'`.

Regime: the smallness window `δ ≤ deltaBeta σ lam s 0 |α| (θ/2)` with `0 ≤ δ`, `α ≠ 0`,
`0 < θ`, `0 ≤ σ`, `0 ≤ λ`, `0 ≤ s < 1`, and `‖H‖_X < ∞` with per-mode measurable `H`. Every
constant is now explicit and mode-free: this is the statement Part B consumes. Note it is a
bound on the **constructed** `ρ_N`, not on an arbitrary Volterra solution -- see the module
page's `eq:main-density` row. -/
theorem K_VP_rhoNeumann_Xnorm_bound {α θ δ σ lam s : ℝ}
    (halpha : α ≠ 0) (htheta : 0 < θ) (hdelta0 : 0 ≤ δ)
    (hsigma : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hdelta : δ ≤ deltaBeta σ lam s 0 |α| (θ / 2))
    {H : LatticeVec d → ℝ → ℂ} (hHmeas : ∀ k, Measurable (H k))
    (hX : Xnorm σ lam s H < ⊤) :
    Xnorm σ lam s (fun k => rhoNeumann (K_VP α θ δ) k (H k)) ≤ 2 * Xnorm σ lam s H := by
  have hbound := rhoNeumann_Xnorm_bound (d := d) hsigma hlam hs0 hs1
    (K_VP_modelKernelBound hdelta0 htheta)
    (measurable_K_VP_slice α θ δ)
    (cintBeta_pos_beta0 halpha htheta hsigma hlam hs0 hs1)
    hdelta
    (K_VP_eps0_le_half halpha htheta hdelta0 hsigma hlam hs0 hs1 hdelta).2
    hHmeas hX
  exact le_trans hbound
    (mul_le_mul_right'
      (K_VP_inv_one_sub_eps0_le_two halpha htheta hdelta0 hsigma hlam hs0 hs1 hdelta) _)

end Volterra
