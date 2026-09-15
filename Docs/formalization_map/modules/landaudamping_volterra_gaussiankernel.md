---
module_path: LandauDamping/Volterra/GaussianKernel.lean
import_path: LandauDamping.Volterra.GaussianKernel
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: production
source: volterra-b123-infra
alignment:
  - label: def:KVP
    declaration: K_VP
    status: proved
  - label: prop:KVP-model-bound
    declaration: K_VP_modelKernelBound
    status: proved
    divergence: the paper asks only for the inequality; the Lean proves the
      pointwise clause with equality, which is strictly more informative and is
      what makes the le_of_eq proof possible.
  - label: lem:Cint-integrable
    declaration: cint_integrand_integrableOn
    status: proved
  - label: lem:Cint-integral-pos
    declaration: cint_integral_pos
    status: proved
    divergence: same statement (0 < I), reached by a different route — the Lean
      argues via the measure of the support, where the paper restricts to (0,1)
      and exhibits the explicit lower bound ½·e^{-a_*}; that quantitative bound
      is a step of the paper's proof, not part of its claim, and nothing
      downstream uses it.
  - label: prop:CintBeta-pos-beta0
    declaration: cintBeta_pos_beta0
    status: proved
  - label: cor:eps0-small-package
    declaration: K_VP_eps0_le_half
    status: proved
  - label: cor:eps0-small-package
    declaration: K_VP_inv_one_sub_eps0_le_two
    status: proved
    divergence: the corollary's closing clause "Consequently (1−ε₀)⁻¹ ≤ 2",
      carried as its own declaration rather than bundled into the conjunction
      above.
tags:
  - volterra
  - density-decay
  - gaussian-kernel
  - vlasov-poisson
  - model-kernel
  - smallness
  - enn-real
  - landau-damping
---

# Gaussian kernel — the model VP kernel and its smallness package

Where the abstract density-decay transfer meets a **concrete** kernel. Defines
`K_VP α θ δ t k = -α·δ·t·exp(-(θ/2·|k|²·t²))` and discharges the two hypotheses every
downstream estimate carries: the `ModelKernelBound`, and the smallness `ε₀ ≤ 1/2 < 1` inside
the window `δ ≤ δ₀`.

The intervening work is showing that window is **nonempty**: `δ₀ = 1/(2·CintBeta)`, so the
whole construction is vacuous unless `CintBeta > 0`. That is `prop:CintBeta-pos-beta0`, reached
through integrability of the moment integrand and then strict positivity of its integral.

## Main definitions

- `K_VP` — the **model VP kernel** (`def:KVP`), realified into `ℂ`. Its exponential argument is
  pinned to `-(θ / 2 * latticeNorm k ^ 2 * t ^ 2)`, which is *syntactically* the right-hand side
  of `ModelKernelBound` at `astar = θ/2`. That is not stylistic: see the compatibility note.

## Main theorems

- `K_VP_def` — the `rfl` display lemma.
- `K_VP_modelKernelBound` — **`prop:KVP-model-bound`**: `K_VP α θ δ` satisfies the model
  Gaussian-in-time kernel bound with `C* = |α|`, `a* = θ/2`, `δ`. The pointwise clause holds
  **with equality** for `t ≥ 0`, `δ ≥ 0`, so the proof is `le_of_eq` plus absolute-value
  bookkeeping. `0 < θ` is needed only to supply `ModelKernelBound`'s `0 < astar`.
- `cint_integrand_integrableOn` — **`lem:Cint-integrable`**: the `β = 0` moment integrand
  `u ↦ u·e^{-(a·u²)}·(1+u²)^{σ/2}·e^{lam·u^s}` is integrable on `(0,∞)`. This is Part A's
  moment lemma at `n = σ`, modulo `neg_mul` reconciling `-a·u²` with `-(a·u²)`.
- `cint_integral_pos` — **`lem:Cint-integral-pos`**: that integral is strictly positive. The
  integrand is positive on `(0,∞)`, so `setIntegral_pos_iff_support_of_nonneg_ae` reduces the
  claim to the support having positive measure, and the support contains `(0,∞)`.
- `cintBeta_pos_beta0` — **`prop:CintBeta-pos-beta0`**: `0 < CintBeta σ lam s 0 |α| (θ/2)`.
  Unfolding gives `|α|·2^(σ/2)·I` with the `(σ+0)/2` exponent reducing to `σ/2` by `add_zero`,
  so the integral is exactly the previous lemma's. **`α ≠ 0` is essential and is the only place
  nonvanishing of the coupling is used** — at `α = 0` the kernel vanishes, `CintBeta = 0`, and
  the smallness window degenerates.
- `measurable_K_VP_slice` — per-mode measurability of `r ↦ K_VP α θ δ r k`, via continuity
  (`latticeNorm k ^ 2` is constant in `r`). No hypotheses.
- `K_VP_eps0_le_half` — **`cor:eps0-small-package`**: for `δ ≤ δ₀`, `ε₀ ≤ 1/2` **and**
  `ε₀ < 1`. The strict bound comes from `eps0_lt_one` on the same hypothesis bundle, **not**
  weakened out of `≤ 1/2`. This is the conjunction that lets every abstract `ε₀ < 1` hypothesis
  downstream be discharged for a concrete kernel.
- `K_VP_inv_one_sub_eps0_le_two` — the corollary's closing clause `(1−ε₀)⁻¹ ≤ 2`, by antitone
  `ℝ≥0∞` inversion. This is the constant that turns every `(1−ε₀)⁻¹` in the transfer estimates
  into the explicit `2` of the capstone.

## Mathematical role

Everything upstream is abstract: `ModelKernelBound` and `ε₀ < 1` are hypotheses, and nothing
guarantees any kernel satisfies them. This module is the existence proof. After it, the
Vlasov–Poisson kernel is a *legal* input to the whole Part A chain, with explicit constants
`C* = |α|`, `a* = θ/2` and an explicit amplification factor `2`.

## Downstream users

`GaussianMain` consumes `K_VP_modelKernelBound`, `measurable_K_VP_slice`,
`cintBeta_pos_beta0`, `K_VP_eps0_le_half` and `K_VP_inv_one_sub_eps0_le_two` to build the
capstone `K_VP_rhoNeumann_Xnorm_bound`; `GaussianSummation` reuses the same facts through it.

## Compatibility notes

- Imports `LandauDamping.Volterra.DensityDecayTransfer`, the aggregator over the six-module
  abstract chain (hence transitively `Mathlib`, `AnalysisBase`'s `PeriodicBox` / `ConvolutionLp`
  / `FrequencyLine` / `VelocityMoments`, and `LandauDamping.Base.{OneDimBracketIntegral,
  CountableMinkowskiL2}`).
- **The `latticeNorm k ^ 2` re-typing is load-bearing here, not cosmetic.** As elsewhere in the
  chain the source's `latticeFreqSq k` becomes `CylinderFourier.latticeNorm k ^ 2`
  (`latticeNorm_sq`) — the same real number. But `K_VP_modelKernelBound` closes by `le_of_eq`,
  so `K_VP`'s exponential argument and `ModelKernelBound`'s right-hand side must agree
  *syntactically*, not merely extensionally. Both are spelled
  `-(θ / 2 * latticeNorm k ^ 2 * t ^ 2)`. Respelling either alone would break that proof; the
  blueprint flagged this and it is the one place in the slice where the re-typing could have
  silently failed.
- **The `L1` section collapses: four source declarations are deliberately not carried over.**
  Per the Stage-1 rule *declaration parity is not a goal; an honest reuse index is* — the source
  re-proved in `namespace Volterra` what the base already had.
  `latticeFreqSq_nonneg` is degenerate under `latticeNorm_sq` (`sq_nonneg` inline);
  `one_le_latticeFreqSq` is `CylinderFourier.one_le_latticeNorm_sq`;
  `one_le_sqrt_latticeFreqSq` is `CylinderFourier.one_le_latticeNorm`; and
  `latticeFreqSq_time_scaling` the source itself marks "OPTIONAL … no downstream consumer in
  `packet_001`". So this module declares **9** of the source's 13. The two reuse substitutions
  are cashed in later — `one_le_latticeNorm` is what `GaussianMain`'s `cancel_lattice_weight`
  and `GaussianSummation`'s `norm_rpow_two_a_sub_one_le` call.
- **`lem:lfsq-basic` carries no `alignment:` row, by necessity rather than choice.** It *is*
  formalized — as `CylinderFourier.one_le_latticeNorm_sq` / `one_le_latticeNorm` in
  `AnalysisBase` — but those declarations live in a different repository and so appear on no
  module page here, and the schema requires `declaration:` to name something a page actually
  declares. A `not-formalized` row would be false; a row naming a base declaration would fail
  `formalization_index check`. It is therefore recorded here in prose. Worth revisiting if the
  fidelity record ever spans both repos.
- **Three source docstring citations resolve nowhere and were corrected.** The source cites
  `lem:model-kernel-bound`, `lem:Cint-pos` and `lem:eps0-smallness`; **none of the three exists
  in any of the four Volterra papers.** Resolved by attempting to open each label in
  `Volterra_B123_All_Infrastructure.pedantic.tex` (the version of record per `sources.txt`) at
  TestProject tag `phase4-tex-sources` (`07684c7`). The declarations' `L3`/`L6`/`L7`
  work-order tags do translate, via the Stage-3 blueprint's table, to `prop:KVP-model-bound`,
  `prop:CintBeta-pos-beta0` and `cor:eps0-small-package`, all three of which resolve. Those are
  the labels used in the rows above and in the corrected docstrings.
- **`cor:eps0-small-package` is recorded across two rows.** Its main clause (`ε₀ ≤ 1/2` and
  `ε₀ < 1`) is `K_VP_eps0_le_half`; its closing "Consequently `(1−ε₀)⁻¹ ≤ 2`" (tex line 318) is
  `K_VP_inv_one_sub_eps0_le_two`. Same label, different declarations, so duplicate detection —
  which keys on `(source, label, declaration)` — treats them as distinct, exactly as with
  `cor:picard` across two pages in slice 2.
- **`lem:Cint-integral-pos` is `proved`, not `partial`, despite a weaker-looking proof.** The
  paper's *statement* is only `0 < I`; its explicit `½·e^{-a_*}` lower bound appears inside the
  proof as one route to it (tex lines 260–275). The Lean proves the stated claim by a different
  route and nothing downstream consumes the quantitative bound, so this is a proof-body
  difference, not a narrowing.
- **Verbatim port** of `PDE/HarmonicAnalysis/Volterra/GaussianKernel.lean` at TestProject tag
  `phase4-volterra-split` (`adf5841`). Statements verbatim modulo the re-typing and the four
  dropped declarations above; no statement restated, reordered or reproved.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- Nothing is owed by this module. The `lem:lfsq-basic` row is blocked only on the
  cross-repository question noted above, not on any missing mathematics.
