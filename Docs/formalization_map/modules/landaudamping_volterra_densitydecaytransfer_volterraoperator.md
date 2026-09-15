---
module_path: LandauDamping/Volterra/DensityDecayTransfer/VolterraOperator.lean
import_path: LandauDamping.Volterra.DensityDecayTransfer.VolterraOperator
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: production
source: volterra-density-decay-a
alignment:
  - label: eq:TK
    declaration: volterraOp
    status: proved
  - label: cor:picard
    declaration: eLpNorm_A_volterraOp_iterate_le
    status: partial
    divergence: the Lean per-term geometric bound is stated at the fixed exponent
      p = 2 and for a single fixed mode k, not for the paper's general mixed norm
      L^p_t ℓ^q_k(w); the constant ε₀ⁿ is k-free so the ℓ^q_k(w) form follows by
      taking ℓ^q_k of both sides, exactly as the paper's own proof does, but that
      step is not formalized.
tags:
  - volterra
  - density-decay
  - causal-kernel
  - volterra-operator
  - neumann-iterates
  - weighted-l2
  - absorption
  - eLpNorm
  - landau-damping
---

# Density-decay transfer — the causal Volterra operator and its iterates

The per-mode causal operator `T_K` of `eq:TK` and the geometric per-term half of
`cor:picard`. Defines `volterraOp`, proves the **non-absorbing** per-step weighted
`L²` bound `‖A·‖T_K F‖‖₂ ≤ ε₀·‖A·‖F‖‖₂`, then measurability, `MemLp` and the
geometric `eLpNorm` bound for the iterates `(T_K)^[n]`, `ε₀ < 1`, and the closed form
of `∑' n, ε₀ⁿ`.

The genuine content is the per-step bound, and it has two halves. The pointwise
Bochner domination

    A(t,k)·‖(T_K F)(t)‖ ≤ ∫_{(0,t]} K0maj(t−τ,k)·(A(τ,k)·‖F τ‖) dτ

converts the *weighted* operator into an *unweighted* causal convolution against the
majorant kernel `K0maj(·,k)` — this is where `eq:K0-control` is spent, and where the
`A(τ,k) > 0` division of `eq:A-ratio` is discharged. At that point
`AnalysisBase`'s `volterra_absorption_Lp` at `p = 2` supplies
`‖·‖₂ ≤ ‖K0maj(·,k)‖₁·‖A·‖F‖‖₂`, and a single `le_iSup` replaces the per-mode kernel
mass by the mode-uniform `ε₀`. Everything after that is induction on `n` plus `ℝ≥0∞`
geometric algebra: no further analysis enters the module.

The bound is used *without* absorption, which is the point: it consumes no finiteness
of the solution profile, and that is what breaks the apparent circularity between
`cor:picard` (which supplies the finiteness the absorbed transfer needs) and
`lem:general-transfer` (whose proof supplies this per-step bound).

## Main definitions

- `volterraOp` — **`eq:TK`, the per-mode causal Volterra operator**
  `volterraOp K k f t = ∫_{(0,t]} K(t−τ,k)·f(τ) dτ`. Spelled in exactly the
  causal-integral form `AnalysisBase.HarmonicAnalysis.ConvolutionLp`'s
  `volterra_absorption_Lp` consumes, so the absorption engine plugs in with no domain
  rewriting. Total in `t`: the integral over `Set.Ioc 0 t` is `0` for `t ≤ 0`, so the
  forward-time reading is imposed by the consumers, not by the definition.

## Main theorems

- `volterraOp_def` — the `rfl` display lemma.
- `memLp_K0maj_one` — **the unweighted `L¹` kernel-mass membership**
  `K0maj(·,k) ∈ L¹(Ioi 0)` for `k ≠ 0`. `ε₀` is built from the *unweighted* `K0maj`
  whereas `KernelNorms` only landed `L¹` for the weighted `Kβmaj`, so this is the
  missing helper feeding `volterra_absorption_Lp`: dominate `K0maj ≤ Kβmaj` at
  `β = 0` by the integrable `Kβmaj(·,k)` (`Integrable.mono'`), with measurability from
  `measurable_K0maj`.
- `K0maj_le_const` — **finite-interval boundedness.** For `0 ≤ r ≤ t` and `k ≠ 0`,
  `K0maj(r,k) ≤ 2^(σ/2)·(1+(|k|t)²)^(σ/2)·exp(λ(|k|t)^s)·(C*·δ·t)`: the Gaussian model
  bound gives `‖K r k‖ ≤ C*·δ·t` (drop `exp(-a*|k|²r²) ≤ 1`, then `r ≤ t`) and the
  weight prefactors are monotone in `r` on `[0,t]`. The bound grows linearly in `t` and
  is useless on `(0,∞)` — its whole job is to supply finite-interval integrability of
  the upper Bochner integrand below.
- `volterraOp_weighted_pointwise_le` — **the pointwise Bochner domination**, step (i)
  of the per-step bound: for `t ≥ 0`,
  `A(t,k)·‖(T_K F)(t)‖ ≤ ∫_{(0,t]} K0maj(t−τ,k)·(A(τ,k)·‖F τ‖) dτ`. Uses
  `norm_integral_le_integral_norm`, then `eq:K0-control` in the divided form
  `A(t)·‖K(t−τ,k)‖ ≤ K0maj(t−τ,k)·A(τ)`, then `integral_mono_of_nonneg` — whose upper
  integrand is integrable on the **finite** interval `(0,t]` by `Integrable.bdd_mul`
  (`K0maj(t−·,k)` bounded by `K0maj_le_const`, `A·‖F‖` in `L²` hence `L¹` on a bounded
  set).
- `eLpNorm_A_volterraOp_le` — **the non-absorbing per-step weighted `L²` bound**
  `‖A·‖T_K F‖‖_{L²(0,∞)} ≤ ε₀·‖A·‖F‖‖_{L²(0,∞)}` for `k ≠ 0` and profile-finite `F`.
  `eLpNorm` monotonicity against the pointwise domination, then
  `volterra_absorption_Lp` at `p = 2` with kernel `K0maj(·,k)` and data `A·‖F‖`, then
  `le_iSup` at `⟨k,hk⟩` to replace `‖K0maj(·,k)‖₁` by `ε₀`.
- `continuous_A` — continuity of the on-line weight `A σ lam s k` for `0 ≤ σ`,
  `0 ≤ s`: `CylinderFourier.continuous_mixedBracket` composed with the continuous line
  `t ↦ t • latticeToEuclidean k`, then the `rpow`/`exp` combination. Supplies the
  strong measurability of `A` for the `MemLp` exports.
- `aestronglyMeasurable_volterraOp` — strong measurability of the causal output on
  `(0,∞)`: write the variable-domain causal integral as the full-line integral of the
  jointly measurable indicator `1_{τ ≤ t}·K(t−τ,k)·F(τ)` and apply
  `AEStronglyMeasurable.integral_prod_right'`.
- `memLp_A_volterraOp` — **the single-step output `MemLp`** `A·‖T_K F‖ ∈ L²(0,∞)` for
  `k ≠ 0`, `F` measurable and profile-finite. Strong measurability from
  `continuous_A` × `aestronglyMeasurable_volterraOp`; finiteness by `MemLp.mono'`
  against the `volterra_absorption_Lp` causal output.
- `measurable_volterraOp` — the same indicator argument landing in
  `StronglyMeasurable` via `StronglyMeasurable.integral_prod_right'`, hence a genuine
  `Measurable (volterraOp K k F)` on all of `ℝ`. Needed because the induction below
  must feed `memLp_A_volterraOp` an iterate that is not measurable a priori.
- `measurable_volterraOp_iterate` — every iterate `(volterraOp K k)^[n] H` is
  measurable, by iterating `measurable_volterraOp`.
- `memLp_A_volterraOp_iterate` — the weighted profile `A·‖(T_K)^[n] H‖` of every
  iterate is in `L²(0,∞)`, by induction on `n` over `memLp_A_volterraOp` carrying the
  iterate measurability.
- `eLpNorm_A_volterraOp_iterate_le` — **`cor:picard`'s per-term geometric bound** at
  `p = 2`, per mode: `‖A·‖(T_K)^[n] H‖‖₂ ≤ ε₀ⁿ·‖A·‖H‖‖₂`. Induction on `n`: base case
  reflexivity after `Function.iterate_zero`/`pow_zero`, step by
  `eLpNorm_A_volterraOp_le` (with the iterate's profile `MemLp`) chained with the
  inductive bound and `pow_succ` in `ℝ≥0∞`.
- `eps0_lt_one` — **`ε₀ < 1`**, the contraction hypothesis: `eps0_le_epsBeta` chained
  with `KernelNorms`' `epsBeta_lt_one`, inside the smallness window
  `δ ≤ δ_β = 1/(2·CintBeta)` with `0 < CintBeta`.
- `tsum_eps0_pow` — the closed-form geometric `tsum` `∑' n, ε₀ⁿ = (1−ε₀)⁻¹` in `ℝ≥0∞`.
  Unconditional: no smallness is needed, because at `ε₀ ≥ 1` both sides are `∞`.
  Recorded as the named input to the Neumann-series sum.

## Mathematical role

Turns the pointwise kernel control of `Basic` and the smallness of `KernelNorms` into
an honest operator statement: `T_K` contracts the weighted `L²(0,∞)` profile with ratio
`ε₀ < 1` at every nonzero mode, uniformly in `k`. The iterate bound plus
`∑ ε₀ⁿ = (1−ε₀)⁻¹` is precisely what `NeumannSeries` needs to sum the Neumann series and
what the transfer estimates downstream absorb against.

## Downstream users

`NeumannSeries` consumes `volterraOp`, `continuous_A`,
`measurable_volterraOp_iterate`, `eLpNorm_A_volterraOp_iterate_le`, `eps0_lt_one` and
`tsum_eps0_pow` to build `rhoNeumann` and prove its a-priori `L²` finiteness; the
transfer slices after it consume `eLpNorm_A_volterraOp_le` for the absorbed
`eq:Lp-transfer` bound.

## Compatibility notes

- Imports only `LandauDamping.Volterra.DensityDecayTransfer.KernelNorms` (hence
  transitively `Mathlib`, `AnalysisBase`'s `PeriodicBox` / `ConvolutionLp` /
  `FrequencyLine` / `VelocityMoments`, and
  `LandauDamping.Base.OneDimBracketIntegral`).
- `volterra_absorption_Lp` resolves to
  `AnalysisBase.HarmonicAnalysis.ConvolutionLp`'s declaration of that name — it lives
  in `namespace Volterra` there too, so the unqualified reference from this module's
  `namespace Volterra` is the base's and **not** a local re-derivation. It is
  byte-identical to the source's, which is why `ConvolutionLp` was not migrated.
- **Velocity-frequency re-typing.** As in `Basic.lean` and `KernelNorms.lean`:
  `latticeVecToX k` is `CylinderFourier.latticeToEuclidean k`, `sgWeight` is
  `CylinderFourier.sobolevGevreyWeight` (and `sgWeight_def` is
  `sobolevGevreyWeight_apply`), and `latticeFreqSq k` is
  `CylinderFourier.latticeNorm k ^ 2` (`latticeNorm_sq`) — so the source's
  `Real.sqrt (latticeFreqSq k)`, the separation magnitude `|k|` in `K0maj_le_const`,
  is spelled `latticeNorm k`. Same real number; statements verbatim modulo that
  re-typing.
- **Two proof-body differences, neither touching a statement.**
  `K0maj_le_const`'s Gaussian-factor step drops the source's `latticeFreqSq_nonneg k`
  for `sq_nonneg _` (`latticeNorm k ^ 2` is already a square); and `continuous_A` is
  `CylinderFourier.continuous_mixedBracket` composed with
  `t ↦ t • latticeToEuclidean k`, rather than the source's rewrite of the on-line
  bracket to `Real.sqrt (1 + (1+t²)·latticeFreqSq k)` followed by
  `Real.continuous_sqrt` — that rewrite existed only to expose a `√` the base already
  supplies, and it read coordinates off the sup-normed `X d`.
- **One binder rename.** `volterraOp_weighted_pointwise_le`'s time hypothesis is
  `(_ht : 0 ≤ t)` rather than the source's `(ht : 0 ≤ t)`. The hypothesis is retained
  with the same type and position; only the binder name changed, because the proof
  never uses it and this repo's linter set treats an unused named binder as a
  diagnostic. This is the source's own convention for such hypotheses (compare
  `volterra_slice_gate` in `NeumannSeries`).
- **`cor:picard` is recorded across two pages.** Its per-term geometric bound is here
  (`eLpNorm_A_volterraOp_iterate_le`); its absolute-convergence clause is on the
  `NeumannSeries` page (`eLpNorm_A_rhoNeumann_le`). Both rows carry the same
  `divergence:` note about the fixed `p = 2` and the missing `ℓ^q_k(w)` layer.
- **No row for `eps0_lt_one`**, by the same rule `KernelNorms` applied to `eps0_le`:
  it is the `ε₀` repackaging of an already-recorded `ε_β` statement
  (`lem:eps-small` → `epsBeta_lt_one`), not a separate labelled result.
  `memLp_K0maj_one`, `K0maj_le_const`, `volterraOp_weighted_pointwise_le`,
  `eLpNorm_A_volterraOp_le`, the three measurability lemmas and `tsum_eps0_pow` are
  unlabelled infrastructure: the paper proves the per-step Young bound inside
  `lem:general-transfer`'s proof and never states it, and the measurability and
  finite-interval facts are Lean bookkeeping with no paper counterpart.
- **Verbatim port** of
  `PDE/HarmonicAnalysis/Volterra/DensityDecayTransfer/VolterraOperator.lean` at
  TestProject tag `phase4-volterra-split` (`adf5841`) — the byte-exact third slice of
  the 2,269-line `DensityDecayTransfer.lean`. All 15 declarations carried over under
  their own names; nothing restated, reordered or reproved.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The `ℓ^q_k(w)` layer of `cor:picard` is not formalized (see the `divergence:` on the
  `cor:picard` row). It is a one-line consequence of the `k`-freeness of `ε₀ⁿ`; the
  `ℓ²_k` instance the development actually needs lands in the `X`-norm summation of
  the summary-export slice.
