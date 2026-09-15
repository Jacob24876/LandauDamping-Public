---
module_path: LandauDamping/Volterra/GaussianSummation.lean
import_path: LandauDamping.Volterra.GaussianSummation
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: production
source: volterra-b123-infra
alignment:
  - label: lem:power-weight-comparison
    declaration: norm_rpow_two_a_sub_one_le
    status: proved
  - label: prop:L1-summation
    declaration: l1_summation
    status: proved
    divergence: stated in ℝ≥0∞ and therefore total — the paper's implicit
      finiteness assumptions are absent, and at ‖ρ‖_X = ∞ the bound holds
      degenerately; this is more general than the source statement, not less.
  - label: cor:L1-from-X
    declaration: l1_summation_cSigma
    status: proved
    divergence: proved with ‖ρ‖_X itself on the right, rather than the paper's
      C_X‖H‖_X — i.e. the corollary before the Packet-B2 bound is chained in; the
      chaining is the next declaration.
  - label: cor:L1-from-X
    declaration: l1_summation_K_VP
    status: proved
    divergence: the corollary's closing clause, "for the closed-form Gaussian
      kernel with the Packet B1 smallness threshold, C_X ≤ 2", instantiated at the
      constructed Neumann density so the bound reads c_σ·(2‖H‖_X).
  - label: cor:L1
    source: volterra-density-decay-b
    status: not-formalized
    divergence: >
      The enclosing corollary of `eq:cor-L1`, added at Stage 8 slice 2 by the
      enclosing-label test; same status and same reason as the row below, which is
      its display. Recorded separately so a reader looking for Paper B's corollary
      by its own label finds it rather than concluding it was never considered. The
      Neumann-density instance IS proved (`l1_summation_K_VP`); what is missing is
      the transport to an arbitrary solution, which needs `integral_congr_ae` per
      mode where `eq:main-density` needed only `eLpNorm_congr_ae`.
  - label: eq:cor-L1
    source: volterra-density-decay-b
    status: not-formalized
    divergence: Paper B derives this from its arbitrary-solution thm:main and adds
      the physical specialization f_eq = δ·M, neither of which the Lean models; the
      Lean proves the same inequality for the constructed Neumann density instead,
      so closing it needs the same uniqueness theorem eq:main-density needs.
tags:
  - volterra
  - density-decay
  - gaussian-kernel
  - l1-summation
  - mixed-norm
  - x-norm
  - enn-real
  - vlasov-poisson
  - landau-damping
---

# Gaussian kernel — the `ℓ²_k`-weighted `L¹`-in-time summation

The last module of Stage 3, and the one Part B consumes. Sums the per-mode `L¹`-in-time bounds
against a lattice weight `|k|^{2a}`:
`(∑_{k≠0} |k|^{2a}·(∫₀^∞ e^{λ⟨k,kt⟩^s}|ρ̂|)²)^{1/2} ≤ c_σ·‖ρ‖_X`, then removes its hypothesis
using Part A and finally instantiates at the constructed Neumann density for `K_VP`.

Four statements do the work — a power-weight comparison, an unconditional `L²` bridge, the
per-mode summand bound, and the summation — after which the two corollaries only *remove*
hypotheses.

## Everything is stated in `ℝ≥0∞`, and that is the design

`l1_summation` and both corollaries are **total**: no summability or finiteness side conditions.
At `‖ρ‖_X = ∞` the right side is `⊤` and the bound holds degenerately. That is what lets
`ofReal_setIntegral_sq_le_eLpNorm_sq` be stated with *no* integrability hypothesis — if
`g ∉ L²(μ)` its right side is `⊤`. The alternative, carrying `MemLp` premises through the
summation, would force every consumer to establish per-mode membership before it could even
state the bound. This is why the module's rows read `proved` with a *generalizing* divergence
rather than `partial`.

## The admissible weight range is inherited, not chosen

`a ≤ 1` is exactly what `lem:power-weight-comparison` needs, and it is sharp for the method: the
collapse is `|k|^{2a}·|k|⁻¹ = |k|^{2a-1} ≤ |k|`, which needs `2a-1 ≤ 1`. The `|k|⁻¹` being
cancelled is the Cauchy–Schwarz gain from Part A's `eq:L2-L1-mode-alpha0`, so the range comes
from that conversion. Paper A's `lem:density-conversion-63`(b) records the same range as
`m(k) = |k|^a`, `M(k) = 1` for `a ≤ 1`.

## Main theorems

- `norm_rpow_two_a_sub_one_le` — **`lem:power-weight-comparison`**: for `a ≤ 1` and `k ≠ 0`,
  `|k|^(2a-1) ≤ |k|`. **Both hypotheses are essential**: with a base `< 1` the `rpow` exponent
  monotonicity reverses, and `k ≠ 0` is what gives `1 ≤ |k|`.
- `ofReal_setIntegral_sq_le_eLpNorm_sq` — the **unconditional `L²` bridge**
  `ENNReal.ofReal (∫ g²) ≤ ‖g‖_{L²(μ)}²`, for **any** measurable space, measure and real `g`.
  No integrability or measurability hypothesis. Reusable, and nothing about it is
  domain-specific.
- `l1_summand_le` — the **per-mode summand bound**: squaring the per-mode conversion turns
  `|k|^{-1/2}` into `|k|⁻¹`, the weight collapse gives `≤ |k|`, and the bridge replaces the real
  `∫ (A·‖ρ‖)²` by the `eLpNorm` square. Result: `c_σ²` times the `XnormSq` summand at `k`, with
  no finiteness hypothesis on `ρ`.
- `l1_summation` — **`prop:L1-summation`**: sum the previous bound with
  `ENNReal.tsum_le_tsum`, pull the `k`-free constant out with `ENNReal.tsum_mul_left`, take the
  monotone `(·)^{1/2}` and split. **The constant survives the summation unchanged precisely
  because it is `k`-free** — that is the whole content of "thin" summation.
- `l1_summation_cSigma` — **`cor:L1-from-X`**: `hper` is no longer a hypothesis. Discharged by
  Part A's `exp_mul_volterraSolution_setIntegral_le`, whose right-hand side has exactly this
  shape with constant `cSigma σ`; its `MemLp` premise comes from `GaussianMain`'s
  `memLp_A_H_of_Xnorm_lt_top`, i.e. from `‖ρ‖_X < ⊤`. Note `1/2 < σ` here is strictly stronger
  than the `0 ≤ σ` the summation alone needs — the Part A conversion forces it.
- `l1_summation_K_VP` — **the fully discharged form**, and the end of the chain: chaining the
  above at `ρ := ρ_N(K_VP α θ δ, ·, H)` with `K_VP_rhoNeumann_Xnorm_bound` gives, in terms of the
  **original input family** `H`, `≤ c_σ·(2·‖H‖_X)`. Both facts about `ρ_N` are supplied rather
  than assumed: measurability from `measurable_rhoNeumann`, and `‖ρ_N‖_X < ⊤` from the capstone
  plus `ENNReal.mul_lt_top`.

## Mathematical role

This is the Stage-3 deliverable in the form Part B wants: a weighted `ℓ²_k` sum of per-mode
`L¹`-in-time densities, bounded by the initial data's `X`-norm with a completely explicit,
mode-free constant `c_σ·2`, for the concrete Vlasov–Poisson kernel. Every hypothesis that can be
discharged has been; what remains (`α ≠ 0`, `0 < θ`, `1/2 < σ`, `a ≤ 1`, the smallness window,
and `‖H‖_X < ∞`) are conditions on the *data*, not on the solution.

## Downstream users

None yet in this repo — this is the top of the Volterra chain. Stage 8's public surface
(`Book/MainResults.lean`) is the intended consumer, and the frontier packets P10–P13 are stated
against this shape.

## Compatibility notes

- Imports `LandauDamping.Volterra.GaussianMain`, hence transitively `GaussianKernel` and the
  whole abstract chain (so `cSigma`, `exp_mul_volterraSolution_setIntegral_le`, `Xnorm`,
  `XnormSq_def`, `memLp_A_H_of_Xnorm_lt_top`, `measurable_rhoNeumann` and
  `K_VP_rhoNeumann_Xnorm_bound` all resolve).
- **Velocity-frequency re-typing**, as throughout: `Real.sqrt (latticeFreqSq k)` is
  `latticeNorm k` (`latticeNorm_sq`) and `latticeVecToX k` is `latticeToEuclidean k`. Two places
  where it simplifies rather than merely translates:
  the source's doubly-nested `Real.sqrt (Real.sqrt (latticeFreqSq k))⁻¹` becomes the single
  `Real.sqrt (latticeNorm k)⁻¹`, which is **exactly** the right-hand side shape of this repo's
  `exp_mul_volterraSolution_setIntegral_le`, so `l1_summation_cSigma` discharges `hper` by direct
  application with no bridging rewrite; and the post-collapse weight
  `ENNReal.ofReal (latticeNorm k)` is literally the weight `XnormSq` carries, so `XnormSq_def`
  composes with `ENNReal.tsum_le_tsum` with no intermediate step.
- The folded `lem:freq-ge-one` (`1 ≤ |k|`) is `CylinderFourier.one_le_latticeNorm` from the base —
  the second place the `GaussianKernel` collapse's dropped declarations are cashed in.
- **`cor:L1-from-X` is recorded across two rows.** The corollary states the bound assuming
  Packet B2's `‖ρ‖_X ≤ C_X‖H‖_X`, then adds "For the closed-form Gaussian kernel with the
  Packet B1 smallness threshold, `C_X ≤ 2`". `l1_summation_cSigma` is the first with `‖ρ‖_X`
  itself on the right; `l1_summation_K_VP` is the second, at `C_X = 2`. Same label, different
  declarations.
- **No rows for `ofReal_setIntegral_sq_le_eLpNorm_sq` or `l1_summand_le`.** The first is a
  domain-free `ℝ≥0∞`/`L²` identification with no counterpart in any paper. The second is the
  inline per-mode step of `prop:L1-summation`'s own proof, with no label of its own; recording it
  against that proposition a second time would inflate the correspondence table without adding
  fidelity information, as with `NeumannSeries`' interchange gates.
- **Paper B's `eq:cor-L1` is `not-formalized`, and for the same reason as `eq:main-density`.**
  Paper B's `cor:L1` (tex lines 370–378) derives the inequality from its arbitrary-solution
  `thm:main` and additionally specializes to the physical `f_eq = δ·M`. The Lean proves the same
  inequality for the *constructed* `ρ_N` and models no equilibrium profile, so the gap is the
  arbitrary-vs-constructed one recorded on the `GaussianMain` page, not a separate estimate.
- **One `unused variable` warning, deliberate.** `l1_summand_le` carries `hC : 0 ≤ C_σ`, which the
  proof never uses — the two places nonnegativity is needed reach for `sq_nonneg C_σ` instead.
  Retained verbatim so the port and the source have identical signatures; queued for the
  mechanical cleanup commit rather than silently dropped, since removing a binder changes the
  declaration's type.
- **Verbatim port** of `PDE/HarmonicAnalysis/Volterra/GaussianSummation.lean` at TestProject tag
  `phase4-volterra-split` (`adf5841`). All 6 source declarations carried over under their own
  names; nothing restated, reordered or reproved.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`eq:cor-L1` and `eq:main-density` close together or not at all** — both need a uniqueness
  theorem identifying an arbitrary Volterra solution with `ρ_N` a.e. That is the single most
  valuable piece of Volterra work left, and it would convert every `partial`/`not-formalized`
  row across the Stage-3 pages at once.
- The unused `hC` binder above.
