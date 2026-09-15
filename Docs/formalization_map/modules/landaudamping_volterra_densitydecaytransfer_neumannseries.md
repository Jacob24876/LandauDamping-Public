---
module_path: LandauDamping/Volterra/DensityDecayTransfer/NeumannSeries.lean
import_path: LandauDamping.Volterra.DensityDecayTransfer.NeumannSeries
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: production
source: volterra-density-decay-a
alignment:
  - label: cor:picard
    declaration: eLpNorm_A_rhoNeumann_le
    status: partial
    divergence: the Lean absolute-convergence bound is stated at the fixed exponent
      p = 2 and for a single fixed mode k, not for the paper's general mixed norm
      L^p_t ℓ^q_k(w); the constant (1−ε₀)⁻¹ is k-free so the ℓ^q_k(w) form follows by
      taking ℓ^q_k of both sides, exactly as the paper's own proof does, but that
      step is not formalized.
  - label: eq:volterra
    declaration: rhoNeumann_solves_volterra
    status: proved
tags:
  - volterra
  - density-decay
  - neumann-series
  - countable-minkowski
  - weighted-l2
  - summability
  - tsum
  - eLpNorm
  - landau-damping
---

# Density-decay transfer — the Neumann sum and `eq:volterra`

The representation-fixing node. Builds the Neumann sum `ρ_N = ∑' n, (T_K)^[n] H` of
`cor:picard`, proves its a-priori weighted `L²` finiteness with constant `(1−ε₀)⁻¹`,
and proves that it satisfies `eq:volterra` for a.e. `t > 0`. Everything downstream that
speaks of "the" solution of the per-mode Volterra equation is either this constructed
object or an arbitrary function *hypothesised* to satisfy the same identity.

## The countable `L²` Minkowski input

Summing the iterate decomposition in norm needs the countable triangle inequality
`‖∑' n, f n‖₂ ≤ ∑' n, ‖f n‖₂`, which Mathlib does not have (its only countable variant
is `private` and Cauchy-specific). It lives in
[`LandauDamping/Base/CountableMinkowskiL2.lean`](landaudamping_base_countableminkowskil2.md)
as `MeasureTheory.eLpNorm_two_tsum_le`, together with the six declarations it is built
from. That content is domain-agnostic — arbitrary measure space, arbitrary
`NormedAddCommGroup` — so it is quarantined under `Base/` as a D1 promotion candidate
rather than kept here, where no other consumer could have found it. This module already
`open MeasureTheory`, so the call sites read unqualified and the split changed no proof.

## Main definitions

- `rhoNeumann` — **the Neumann series** `ρ_N(t) = ∑' n, (T_K)^[n] H t`, i.e.
  `cor:picard`'s `ρ = ∑_{n≥0} T_K^n H`. Defined at every real `t`; where the series
  fails to converge the `tsum` is `0` by Mathlib's convention, so the object is only
  meaningful on the a.e.-summability set that `ae_summable_iterate` supplies.

## Main theorems

- `one_le_A` — the on-line weight is `≥ 1` for `σ, λ ≥ 0`, at every real `t` and every
  `k` (including `k = 0`). The sign hypotheses are essential; nothing is assumed of `s`.
- `rhoNeumann_def` — the `rfl` display lemma.
- `eLpNorm_A_mul_eq` — the bookkeeping identity `‖(↑A)·g‖₂ = ‖A·‖g‖‖₂`, which lets the
  `ℂ`-valued Minkowski toolkit be applied to the real profiles the transfer estimates
  are phrased in. Any measure, all parameters; uses only `A ≥ 0`.
- `eLpNorm_A_rhoNeumann_le` — **`cor:picard`'s absolute-convergence clause** at
  `p = 2`, per mode: `‖A·‖ρ_N‖‖₂ ≤ (1−ε₀)⁻¹·‖A·‖H‖‖₂`. Countable `L²` Minkowski over
  the iterate decomposition, then the geometric iterate bound, then
  `∑ ε₀ⁿ = (1−ε₀)⁻¹`. No smallness hypothesis is needed for the inequality itself — at
  `ε₀ ≥ 1` the right side is `∞`.
- `ae_summable_iterate` — **a.e. summability of the iterate series.** From
  `∫⁻ (∑' n, ‖A·(T_K)^[n]H‖ₑ)² < ∞` (finite by the previous bound) one gets
  `∑' n, ‖·‖ₑ < ∞` a.e., hence absolute — and so genuine — summability of
  `n ↦ (T_K)^[n] H t` for a.e. `t`. The smallness window `δ ≤ δ_β` with
  `0 < CintBeta` is essential here: it is what makes `(1−ε₀)⁻¹ ≠ ∞`.
- `memLp_A_rhoNeumann` — `A·‖ρ_N‖ ∈ L²(0,∞)`. Strong measurability of `ρ_N` from a.e.
  convergence of the partial sums (`ae_summable_iterate` +
  `aestronglyMeasurable_of_tendsto_ae`); finiteness from `eLpNorm_A_rhoNeumann_le`
  together with `(1−ε₀)⁻¹ < ∞`.
- `volterra_slice_gate` — **the per-slice summability gate** for the `integral_tsum`
  interchange: `∑' n ∫⁻_{(0,t]} ‖K(t−·,k)·(T_K)^[n]H‖ₑ ≠ ∞`. The kernel is bounded by
  `C*·δ·t` on `(0,t]`; the iterate `L¹` mass is controlled by Cauchy–Schwarz
  (`eLpNorm_le_eLpNorm_mul_rpow_measure_univ`) by `ε₀ⁿ·‖A·‖H‖‖₂·|(0,t]|^{1/2}`; and
  `∑ ε₀ⁿ < ∞`. Works one **bounded** slice at a time — the `|(0,t]|^{1/2}` factor is
  finite only because the interval is bounded, so it does not extend to `(0,∞)`.
- `volterraOp_rhoNeumann_eq` — **the integral–`tsum` interchange**
  `T_K ρ_N = ∑' n, (T_K)^[n+1] H`, pointwise at each `t ≥ 0`, by `integral_tsum`
  justified by the slice gate.
- `rhoNeumann_solves_volterra` — **`eq:volterra`, satisfied by the Neumann sum**: for
  a.e. `t > 0`, `ρ_N(t) = H(t) + (T_K ρ_N)(t)`. The interchange plus the reindex
  `∑' a (n+1) = (∑' a n) − a 0` (`Summable.tsum_eq_zero_add`, available a.e. by
  `ae_summable_iterate`) and `a 0 = H`.

## Mathematical role

Supplies existence for the abstract Volterra equation the whole of Part A is written
against: at every nonzero mode, inside the smallness window, the Neumann sum is a
weighted-`L²` solution of `eq:volterra` with the transfer constant `(1−ε₀)⁻¹` already in
hand. The transfer slices downstream then take the Volterra identity as a *hypothesis*
on an arbitrary `ρ`; this module is what certifies that hypothesis is not vacuous.

## Downstream users

`DecayTransfer` and `SummaryExport` (Stage 3 slice 3) consume `one_le_A` and
`eLpNorm_A_mul_eq` as bookkeeping, and
`rhoNeumann` / `rhoNeumann_solves_volterra` / `memLp_A_rhoNeumann` wherever the abstract
solution hypothesis must be discharged by a concrete object — in particular for the
Gaussian-kernel capstone of slice 4, which bounds the *constructed* `rhoNeumann`.

## Compatibility notes

- Imports `LandauDamping.Base.CountableMinkowskiL2` and
  `LandauDamping.Volterra.DensityDecayTransfer.VolterraOperator` (hence transitively
  `Mathlib`, `AnalysisBase`'s `PeriodicBox` / `ConvolutionLp` / `FrequencyLine` /
  `VelocityMoments`, and `LandauDamping.Base.OneDimBracketIntegral`).
- **The seven-declaration Minkowski toolkit was split out to
  `LandauDamping/Base/CountableMinkowskiL2.lean`** (`ENNReal.sq_iSup_of_monotone` and
  `MeasureTheory.{enormPartial, sqEnormPartial, normPartial, lintegral_sqEnormPartial_le,
  lintegral_sq_tsum_enorm_le, eLpNorm_two_tsum_le}`). It is domain-agnostic — arbitrary
  measure space, arbitrary `NormedAddCommGroup` — so keeping it inside `namespace Volterra`
  would have hidden reusable content behind a domain name and forfeited the D1 promotion.
  The blueprint's file table assigned it to this module; that was corrected. Statements,
  proofs and `maxHeartbeats` guards moved verbatim, and because the six measure-theoretic
  ones landed in `namespace MeasureTheory` (which this module already `open`s) **no call
  site changed**.
- **Velocity-frequency re-typing.** As in `Basic.lean`, `KernelNorms.lean` and
  `VolterraOperator.lean`: `latticeVecToX k` is
  `CylinderFourier.latticeToEuclidean k`, `sgWeight_def` is
  `sobolevGevreyWeight_apply`, and `latticeFreqSq k` is
  `CylinderFourier.latticeNorm k ^ 2` (`latticeNorm_sq`). Same real number; statements
  verbatim modulo that re-typing.
- **One proof-body difference, not touching a statement.** `volterra_slice_gate`'s
  Gaussian-factor step drops the source's `latticeFreqSq_nonneg k` for `sq_nonneg _`
  (`latticeNorm k ^ 2` is already a square).
- **`eq:volterra` collides across papers.** The row here is Paper A's
  `\label{eq:volterra}` — the abstract per-mode scalar equation
  `ρ̂(t,k) = H(t,k) + ∫₀^t K(t−τ,k)ρ̂(τ,k)dτ` with arbitrary measurable `H` and `K`.
  Paper B's identically-named label is a different (Vlasov–Poisson-specific) display and
  is **not** what this row cites.
- **The identity holds a.e., not everywhere.** `rhoNeumann_solves_volterra` is stated
  for a.e. `t` on `(0,∞)`, because the reindex of the series needs the summability that
  `ae_summable_iterate` only delivers a.e. The paper writes the equation pointwise; on
  the `L²` profiles both sides are only determined up to null sets, so this is the
  faithful measure-theoretic reading rather than a weakening.
- **`cor:picard` is recorded across two pages.** Its per-term geometric bound is on the
  `VolterraOperator` page (`eLpNorm_A_volterraOp_iterate_le`); its
  absolute-convergence clause is here (`eLpNorm_A_rhoNeumann_le`). Both rows carry the
  same `divergence:` note about the fixed `p = 2` and the missing `ℓ^q_k(w)` layer.
- **No rows for `ae_summable_iterate` / `memLp_A_rhoNeumann` /
  `volterra_slice_gate` / `volterraOp_rhoNeumann_eq`.** The paper's `cor:picard` proof
  says only "the series converges absolutely and its sum solves `(I−T_K)ρ=H`"; the
  measurability, the a.e. summability and the two interchange gates are the Lean
  content of that half-sentence and have no separate labelled statement. Recording them
  against `cor:picard` a second time would inflate the correspondence table without
  adding fidelity information.
- **Verbatim port** of
  `PDE/HarmonicAnalysis/Volterra/DensityDecayTransfer/NeumannSeries.lean` at TestProject
  tag `phase4-volterra-split` (`adf5841`) — the byte-exact fourth slice of the
  2,269-line `DensityDecayTransfer.lean`. All 17 source declarations carried over under
  their own names, **10 here and 7 in `Base/CountableMinkowskiL2.lean`**; nothing
  restated, reordered or reproved. All nine `set_option maxHeartbeats 1000000 in` guards
  of the source are retained (six here, three there), each now carrying the explanatory
  comment this repo's `linter.style.maxHeartbeats` requires — that linter is active under
  `lake build` but **not** under the bare `lean` invocation `check_scratch.py` uses, so a
  `check_scratch`-clean file can still warn under `lake build`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The countable-`L²` Minkowski toolkit now lives under `Base/` and is queued for D1
  promotion there; see
  [`landaudamping_base_countableminkowskil2.md`](landaudamping_base_countableminkowskil2.md).
  Nothing further is owed by this module.
- The `ℓ^q_k(w)` layer of `cor:picard` is not formalized (see the `divergence:` on the
  `cor:picard` row); the `ℓ²_k` instance the development needs lands in the `X`-norm
  summation of the summary-export slice.
