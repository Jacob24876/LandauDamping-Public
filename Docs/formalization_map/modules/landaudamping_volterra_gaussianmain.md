---
module_path: LandauDamping/Volterra/GaussianMain.lean
import_path: LandauDamping.Volterra.GaussianMain
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: production
source: volterra-b123-infra
alignment:
  - label: lem:finite-tsum-summand
    declaration: tsum_summand_ne_top
    status: proved
    divergence: stated for a fully general index type rather than the paper's
      lattice index, so it applies at the {k // k ≠ 0} subtype XnormSq uses; this
      is more general than the source result, not less.
  - label: lem:cancel-lattice-weight
    declaration: cancel_lattice_weight
    status: proved
  - label: prop:Xnorm-finite-to-per-mode
    declaration: eLpNorm_A_H_lt_top_of_Xnorm_lt_top
    status: proved
  - label: prop:Xnorm-finite-to-MemLp
    declaration: memLp_A_H_of_Xnorm_lt_top
    status: proved
  - label: thm:rhoNeumann-Xnorm-bound
    declaration: rhoNeumann_Xnorm_bound
    status: proved
  - label: thm:rhoNeumann-Xnorm-bound
    declaration: K_VP_rhoNeumann_Xnorm_bound
    status: proved
    divergence: the theorem's second clause, "in particular ... ‖ρ_Neu‖_X ≤ 2‖H‖_X"
      under the β = 0 Gaussian smallness package, carried as its own declaration
      rather than bundled with the abstract (1−ε₀)⁻¹ bound above.
tags:
  - volterra
  - density-decay
  - gaussian-kernel
  - x-norm
  - neumann-series
  - measurability
  - vlasov-poisson
  - capstone
  - landau-damping
---

# Gaussian kernel — the constructed-solution `X`-norm bound

The capstone of Stage 3's `X`-norm development. Two jobs: convert a finite **global** `X`-norm
into the **per-mode** `MemLp` packages Part A's estimates take as hypotheses, then instantiate
the abstract transfer at the constructed Neumann solution and specialize to `K_VP`.

## Where the chain's `partial` rows become `proved`

`DecayTransfer` and `SummaryExport` record their transfer estimates as `partial`, because they
assume the a-priori profile finiteness `A·‖ρ‖ ∈ L²` that Paper A instead *derives* from the
Neumann representation. **That divergence closes here.** At `ρ = ρ_N` the hypothesis is supplied
by `memLp_A_rhoNeumann` and the Volterra identity by `rhoNeumann_solves_volterra`, so both
capstones on this page are `proved` — nothing about the solution is assumed.

This is the first of the two branches B123 §B2 *Scope choice* offers. The other — a uniqueness
theorem identifying an arbitrary solution with `ρ_N` a.e. — remains unformalized, which is why
Paper B's arbitrary-solution `eq:main-density` is still a `not-formalized` row here.

## Main theorems

- `tsum_summand_ne_top` — **`lem:finite-tsum-summand`**: a summand of a finite `ℝ≥0∞` tsum is
  finite. Stated over a **fully general** index type, deliberately, so it applies at the
  `{k // k ≠ 0}` subtype index. In `ℝ≥0∞` no summability side condition is needed.
- `cancel_lattice_weight` — **`lem:cancel-lattice-weight`**: since `ENNReal.ofReal (|k|) ≥ 1` for
  `k ≠ 0`, finiteness of `weight * B` gives finiteness of `B`. **`k ≠ 0` is essential in the
  strongest way**: at `k = 0` the weight is `0`, and `0 * B = 0 ≠ ⊤` even for `B = ⊤`.
- `eLpNorm_A_H_lt_top_of_Xnorm_lt_top` — **`prop:Xnorm-finite-to-per-mode`**: `‖H‖_X < ⊤` gives a
  finite per-mode `L²` seminorm at every nonzero mode. `Xnorm = XnormSq^{1/2}` forces
  `XnormSq < ⊤`; then extract the summand, cancel the weight, and use `a² = ⊤ → a = ⊤`.
- `memLp_A_H_of_Xnorm_lt_top` — **`prop:Xnorm-finite-to-MemLp`**: the same hypothesis gives the
  full per-mode `MemLp` package, measurability from `continuous_A` times `(hHmeas k).norm`.
  **This is the declaration the abstract surface was waiting for** — it converts the one global
  hypothesis a user can actually check into the per-mode packages every transfer estimate
  assumes.
- `measurable_rhoNeumann` — **global (everywhere) measurability of the Neumann profile**, and the
  one declaration here doing real work rather than bookkeeping. See the section below.
- `rhoNeumann_Xnorm_bound` — **`thm:rhoNeumann-Xnorm-bound`, first clause**:
  `‖ρ_N‖_X ≤ (1−ε₀)⁻¹·‖H‖_X`, by instantiating `Xnorm_volterraSolution_le` at `ρ := ρ_N` and
  discharging all four of its `ρ`-specific inputs. This is where the positivity/window inputs
  `0 < CintBeta … 0 …` and `δ ≤ deltaBeta … 0 …` enter — both `memLp_A_rhoNeumann` and
  `rhoNeumann_solves_volterra` need them at `β = 0`.
- `K_VP_rhoNeumann_Xnorm_bound` — **the capstone**, i.e. the theorem's second clause:
  `‖ρ_N(K_VP,·,H)‖_X ≤ 2·‖H‖_X`. Specializes the above at `K := K_VP α θ δ` with `C* = |α|`,
  `a* = θ/2`, `β = 0`, discharging every `K`-specific input from `GaussianKernel`, then replaces
  `(1−ε₀)⁻¹` by `2`. Every constant is now explicit and mode-free.

## The principal risk: global measurability of `ρ_N`

`Xnorm_volterraSolution_le` wants `Measurable (ρ k)` **everywhere**, while the chain only had
a.e. strong measurability, inside `memLp_A_rhoNeumann`. Mathlib has no `Measurable.tsum` for
normed-space-valued series, so `measurable_rhoNeumann` builds the genuine `Measurable` by hand:
each iterate is measurable, hence every finite partial sum; the unconditional-summability set
is definitionally `{t | Summable …}` and measurable by
`StronglyMeasurable.measurableSet_exists_tendsto`; the sequential partial-sum limit is strongly
measurable by `StronglyMeasurable.limUnder`; and `ρ_N` is the indicator of that set applied to
that limit, **pointwise everywhere** — on the set the partial sums converge to the `tsum`, off it
both sides vanish.

It carries **no `alignment:` row**: the papers never raise the question. B123's proof of
`thm:rhoNeumann-Xnorm-bound` says only "Part A's Neumann construction supplies … the per-mode
`MemLp` membership … and the almost-everywhere Volterra equation", which is the a.e. statement;
the everywhere-measurability the Lean binder demands is an artifact of how the abstract theorem
was stated, and satisfying it is Lean-side work with no counterpart in the source.

## Downstream users

`GaussianSummation` consumes `memLp_A_H_of_Xnorm_lt_top` (to discharge the per-mode conversion),
`measurable_rhoNeumann` and `K_VP_rhoNeumann_Xnorm_bound` (to bound the summation in terms of
the input family `H` rather than the solution).

## Compatibility notes

- Imports `LandauDamping.Volterra.GaussianKernel`, hence transitively the whole abstract chain.
- **The source's second import is not repeated.**
  `Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable` (for
  `StronglyMeasurable.measurableSet_exists_tendsto`) is subsumed by the wholesale
  `import Mathlib` at the head of the `DensityDecayTransfer` chain.
- **Velocity-frequency re-typing**, as in the modules before it: the source's
  `Real.sqrt (latticeFreqSq k)` is `latticeNorm k` (`latticeNorm_sq`), the same real number.
  Two consequences here, both simplifications: `cancel_lattice_weight` is stated with the weight
  `ENNReal.ofReal (latticeNorm k)`, which is *exactly* the weight this repo's `XnormSq` carries,
  so it composes with `XnormSq_def` with no bridging step; and its `1 ≤ weight` step is
  `CylinderFourier.one_le_latticeNorm` from the base, replacing the source's own
  `one_le_sqrt_latticeFreqSq` — one of the four declarations the `GaussianKernel` collapse
  dropped, so this is where that reuse is cashed in.
- **`thm:rhoNeumann-Xnorm-bound` is recorded across two rows, one per clause.** The theorem
  (tex lines 494–514) states the abstract `(1−ε₀)⁻¹` bound for any kernel meeting Part A's model
  bound, then adds "In particular, under the beta-zero Gaussian smallness package of Packet B1
  (Corollary `cor:eps0-small-package`, giving `ε₀ ≤ 1/2`), `‖ρ_Neu‖_X ≤ 2‖H‖_X`". Those are this
  module's two capstones. The Stage-3 blueprint assigned the label to
  `K_VP_rhoNeumann_Xnorm_bound` in its capstone section and to `rhoNeumann_Xnorm_bound` via its
  `L12` translation table; **both assignments are correct**, for different clauses, and the
  apparent conflict dissolves on reading the statement.
- **A fourth stale source citation, corrected.** `K_VP_rhoNeumann_Xnorm_bound`'s source docstring
  cites `cor:K_VP-B1-smallness`, which **resolves nowhere** — after the three corrected in
  `GaussianKernel`. Resolved by attempting to open the label in
  `Volterra_B123_All_Infrastructure.pedantic.tex` at TestProject tag `phase4-tex-sources`
  (`07684c7`); the claim it names is the second clause of `thm:rhoNeumann-Xnorm-bound`, as above.
- **No rows for `measurable_rhoNeumann`.** See the section above: it has no source counterpart.
- **One deprecation warning, left in place deliberately.**
  `K_VP_rhoNeumann_Xnorm_bound` closes with `mul_le_mul_right'`, which this Mathlib deprecates in
  favour of `mul_le_mul_left`. Retained verbatim so the port stays byte-faithful and any
  regression bisects to the move rather than an edit; queued for the mechanical cleanup commit
  alongside the whitespace warnings in `DecayTransfer`/`SummaryExport`.
- **Verbatim port** of `PDE/HarmonicAnalysis/Volterra/GaussianMain.lean` at TestProject tag
  `phase4-volterra-split` (`adf5841`). All 7 source declarations carried over under their own
  names; nothing restated, reordered or reproved.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **Paper B's `eq:main-density` is no longer this page's gap — it moved to
  [`Volterra/Uniqueness`](landaudamping_volterra_uniqueness.md).** The bound here is still for the
  constructed `ρ_N`; what changed is that `Uniqueness` now proves there is only *one* profile-finite
  solution, so `K_VP_arbitrary_Xnorm_bound` carries the label at `status: partial` (the remaining
  distance being that Paper B assumes no finiteness of `ρ` at all). That was debt **D-1** of the
  staging plan's register, and it took the uniqueness route of B123 §B2 rather than the a-priori
  `MemLp` one.
- The `mul_le_mul_right'` deprecation above.
