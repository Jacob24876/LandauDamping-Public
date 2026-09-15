---
module_path: LandauDamping/Volterra/DensityDecayTransfer/Basic.lean
import_path: LandauDamping.Volterra.DensityDecayTransfer.Basic
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: production
source: volterra-density-decay-a
alignment:
  - label: eq:A
    declaration: A
    status: proved
  - label: eq:kernel-bound
    declaration: ModelKernelBound
    status: proved
  - label: eq:A-ratio
    declaration: A_ratio_le
    status: proved
  - label: lem:increment
    declaration: A_ratio_le
    status: partial
    divergence: >
      The enclosing lemma of `eq:A-ratio`, added at Stage 8 slice 2 by the
      enclosing-label test: the display had a row and the result stating it did not.
      `partial` because the paper's lemma bundles **two** increment inequalities and
      only the ratio bound `eq:A-ratio` is formalized here; the other clause has no
      declaration and no consumer.
  - label: eq:K0-control
    declaration: K0maj_control
    status: proved
  - label: eq:time-weight-submult
    declaration: velocityBracket_time_weight_split
    status: proved
  - label: lem:peetre
    declaration: velocityBracket_time_weight_split
    status: partial
    divergence: >
      The enclosing lemma of `eq:time-weight-submult`, added at Stage 8 slice 2 by
      the enclosing-label test. `partial` because the paper states Peetre first in
      the general form `⟨x+y⟩ ≤ √2·⟨x⟩⟨y⟩` on `ℝ^d` and then derives the
      time-weight consequence; only the consequence is formalized, the general
      inequality being an `AnalysisBase` bracket fact this module does not restate.
  - label: def:Cint-zero
    source: volterra-b123-infra
    declaration: CintBeta
    status: proved
tags:
  - volterra
  - density-decay
  - phase-mixing-weight
  - sobolev-gevrey
  - frequency-line
  - kernel-bound
  - eLpNorm
  - landau-damping
---

# Density-decay transfer — representations and pointwise control

The representation layer of the density-decay transfer chain: the on-line
phase-mixing weight `A` (`eq:A`), the model kernel-bound predicate
`ModelKernelBound` (`eq:kernel-bound`), the explicit majorant kernels
`K0maj`/`Kβmaj`, the mode-uniform `L¹` constants `eps0`/`epsBeta`, and the two
constants `CpBeta` (Peetre) and `CintBeta` (moment integral). On top of them, the
cheap structural facts (nonnegativity, continuity, measurability,
`K0maj ≤ Kβmaj` hence `eps0 ≤ epsBeta`) and the three packet-facing pointwise
bounds `A_ratio_le` (`eq:A-ratio`), `K0maj_control` (`eq:K0-control`) and
`velocityBracket_time_weight_split` (`eq:time-weight-submult`).

## Main definitions

- `A` — **the on-line phase-mixing weight** (`eq:A`):
  `A σ λ s k t = sobolevGevreyWeight σ λ s k (t • latticeToEuclidean k)`, i.e.
  `⟨k,kt⟩^σ·exp(λ⟨k,kt⟩^s)`. The on-line evaluation of the base's mixed
  Sobolev–Gevrey weight at the velocity frequency `η = kt`, so that
  `CylinderFourier.sobolevGevreyWeight_onLine_ratio_le` applies to it verbatim.
- `ModelKernelBound` — **the `eq:kernel-bound` predicate**: `0 ≤ C*`, `0 < a*`,
  `0 ≤ δ`, and `‖K t k‖ ≤ C*·δ·t·exp(-a*·|k|²·t²)` for all `t ≥ 0` and all `k ≠ 0`,
  with `|k|² = CylinderFourier.latticeNorm k ^ 2`. Carried as a hypothesis
  throughout, exactly as the paper's Part A does.
- `K0maj` — the **explicit** majorant kernel
  `2^(σ/2)·⟨kr⟩^σ·exp(λ·(|k|r)^s)·|K(r,k)|` (representation choice R3), with
  `⟨kr⟩ = velocityBracket (r • latticeToEuclidean k)`.
- `Kβmaj` — the weighted majorant `⟨kr⟩^β·K0maj(r,k)`.
- `eps0`, `epsBeta` — the mode-uniform `L¹(Ioi 0)` constants
  `⨆_{k≠0} ‖K0maj(·,k)‖_{L¹}` resp. `⨆_{k≠0} ‖Kβmaj(·,k)‖_{L¹}`, in the
  `eLpNorm _ 1 (volume.restrict (Ioi 0))` convention of
  `AnalysisBase.HarmonicAnalysis.ConvolutionLp`'s `volterra_absorption_Lp`.
- `CpBeta` — the Peetre / time-weight constant `2^(β/2)` of
  `eq:time-weight-submult`.
- `CintBeta` — **the moment-integral constant** (`def:Cint-zero`, B123):
  `C*·2^(σ/2)·∫_{u>0} u·exp(-a*u²)·(1+u²)^((σ+β)/2)·exp(λu^s) du`. B123's
  `def:Cint-zero` names `Volterra.CintBeta` explicitly and identifies its `β = 0`,
  `C* = |α|`, `a* = θ/2` instance with `|α|·2^(σ/2)·I_{σ,λ,s,θ/2}`; the Lean
  definition is the general-`β` version. Its finiteness is
  `OneDimIntegralEstimates.integrableOn_mul_exp_neg_mul_sq_one_add_sq_rpow_mul_exp_rpow`,
  consumed in `KernelNorms`. Kept strictly distinct from `CpBeta` (R4).

## Main theorems

- `A_def`, `K0maj_def`, `Kβmaj_def`, `CpBeta_def` — the `rfl` display lemmas, so no
  consumer has to `unfold`.
- `A_nonneg` — `0 ≤ A σ λ s k t`, from `sobolevGevreyWeight_nonneg`.
- `K0maj_nonneg`, `Kβmaj_nonneg` — nonnegativity of both majorant kernels
  (each factor is a nonnegative `rpow`, an `exp`, or a norm).
- `continuous_velocityBracket_onLine` — `r ↦ ⟨kr⟩` is continuous, as
  `CylinderFourier.continuous_velocityBracket` composed with
  `r ↦ r • latticeToEuclidean k`.
- `measurable_K0maj`, `measurable_Kβmaj` — measurability of the per-mode majorant
  slices `r ↦ K0maj σ λ s K r k` and `r ↦ Kβmaj σ λ s β K r k` for `0 ≤ s`, given a
  measurable kernel slice `r ↦ K r k`. The `eLpNorm`/`MemLp` prerequisites for
  `KernelNorms`.
- `K0maj_le_Kβmaj` — pointwise domination `K0maj ≤ Kβmaj` for `0 ≤ β`, since
  `⟨kr⟩^β ≥ 1`.
- `eps0_le_epsBeta` — `ε₀ ≤ ε_β` for `0 ≤ β`: the pointwise domination lifts through
  `eLpNorm_mono_real` and the `⨆_{k≠0}`.
- `A_ratio_le` — **`eq:A-ratio`.** For `σ,λ ≥ 0`, `0 ≤ s ≤ 1`, `0 ≤ τ ≤ t`, the
  on-line weight ratio is controlled by the time separation alone:
  `A(t,k)/A(τ,k) ≤ 2^(σ/2)·⟨k(t-τ)⟩^σ·exp(λ·(|k|(t-τ))^s)`, with **no surviving
  `exp(λ⟨k⟩^s)` factor at `t = τ`** — which is precisely why the resulting `L¹_t`
  kernel bound is uniform in `k` (`rmk:submult-fails`). A thin wrapper over
  `CylinderFourier.sobolevGevreyWeight_onLine_ratio_le` at `r = t-τ`, divided by
  `A(τ,k) > 0`.
- `K0maj_control` — **`eq:K0-control`.** For `0 ≤ τ ≤ t`,
  `(A(t,k)/A(τ,k))·|K(t-τ,k)| ≤ K0maj(t-τ,k)`: multiply `A_ratio_le` by
  `|K(t-τ,k)| ≥ 0`; the right-hand side is `K0maj` at `r = t-τ` on the nose.
  No hypothesis on `K` at all.
- `velocityBracket_time_weight_split` — **`eq:time-weight-submult`.** For `0 ≤ β`,
  `⟨kt⟩^β ≤ CpBeta·⟨k(t-τ)⟩^β·⟨kτ⟩^β` with `CpBeta = 2^(β/2)`; a re-export of
  `CylinderFourier.velocityBracket_onLine_time_weight_le` through `CpBeta_def`. The
  split is the algebraic identity `(t-τ)·k + τ·k = t·k`, so it holds for all real
  `τ, t`; the paper's `0 ≤ τ ≤ t` is carried only to document the intended
  forward-increment regime and is unused (hence the `_`-prefixed binders).

## Mathematical role

Fixes the representations the whole density-decay chain is stated in, and closes the
paper's pointwise inputs. Everything downstream — the `L¹` kernel-norm bounds
(`KernelNorms`), the Volterra operator and Neumann series, and the pointwise/`L²`/`L¹`
decay transfer — consumes `A`, `K0maj`/`Kβmaj`, `eps0`/`epsBeta`, `A_ratio_le` and
`K0maj_control` and never re-derives them.

## Representation choice (source R3), and why it strengthens

`K0maj`/`Kβmaj` are the **explicit** majorants, not the paper's
`sup_{τ≥0} A(τ+r,k)/A(τ,k)` form of `eq:K0`/`eq:Kbeta`; `eps0`/`epsBeta` are the
`⨆_{k≠0}` of *their* `L¹(Ioi 0)` norms rather than of the sup-form kernels'. The
explicit majorant dominates the paper's supremum — that domination *is* `A_ratio_le`,
and the paper itself makes it immediately after `def:kernel-norms` ("By
Lemma `lem:increment`, the supremum in `eq:K0` is finite and bounded by
`2^{σ/2}⟨kr⟩^σ e^{λ|kr|^s}`"). So every upper bound proved about `epsBeta` here or
downstream *implies* the corresponding bound for the paper's `ε_β`: the substitution
strengthens the conclusions and weakens no hypothesis. Because the four
representation definitions are therefore not literal transcriptions of `eq:K0` /
`eq:Kbeta` / `eq:epsilons`, **no `alignment:` row is claimed for them**; the labelled
statements that *are* carried verbatim (`eq:A`, `eq:kernel-bound`, `eq:A-ratio`,
`eq:K0-control`, `eq:time-weight-submult`) each get a row.

Two further labels deliberately *not* claimed, because the Lean here covers only part
of them and a `partial` row would be the wrong record for a faithful port:
`lem:increment` (whose parts (i)–(iii) live in `AnalysisBase`'s `FrequencyLine`
increment lemmas — only its consequence `eq:A-ratio` is restated here) and
`lem:peetre` (whose two-leg Peetre inequality `⟨x+y⟩ ≤ √2⟨x⟩⟨y⟩` is
`CylinderFourier.velocityBracket_add_le` in the base — only its consequence
`eq:time-weight-submult` is restated here).

## Downstream users

`LandauDamping/Volterra/DensityDecayTransfer/KernelNorms.lean` directly (all eight
definitions plus `measurable_Kβmaj`, `Kβmaj_nonneg`, `eps0_le_epsBeta`); the rest of
the `DensityDecayTransfer` chain transitively.

## Compatibility notes

- Imports `Mathlib`, `AnalysisBase.Geometry.PeriodicBox` (`LatticeVec`),
  `AnalysisBase.HarmonicAnalysis.ConvolutionLp` (the `volterra_absorption_Lp`
  convention `eps0`/`epsBeta` match),
  `AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.FrequencyLine` and
  `.VelocityMoments` (`velocityBracket_nonneg`), and
  `LandauDamping.Base.OneDimBracketIntegral` (head of the Stage-3 chain).
- **Velocity-frequency re-typing.** Every bracket carries its velocity-frequency slot
  in `EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)` rather than the source's
  sup-normed `PDEGeometry.X d = Fin d → ℝ`. Concretely: `latticeVecToX k` is
  `CylinderFourier.latticeToEuclidean k`, `sgWeight` is
  `CylinderFourier.sobolevGevreyWeight` (with `sgWeight_def` →
  `sobolevGevreyWeight_apply`, `sgWeight_nonneg` → `sobolevGevreyWeight_nonneg`,
  `sgWeight_onLine_ratio_le` → `sobolevGevreyWeight_onLine_ratio_le`), and
  `latticeFreqSq k` is `latticeNorm k ^ 2` — so the source's
  `Real.sqrt (latticeFreqSq k)` is spelled `latticeNorm k`, the same real number.
  This re-typing is *silent* if missed (the sup norm type-checks and computes a
  different real number), which is why every occurrence was replaced from the
  verified seam table rather than by name-matching.
- **Two proof-step differences, no statement change.**
  `continuous_velocityBracket_onLine` is now
  `CylinderFourier.continuous_velocityBracket` composed with
  `r ↦ r • latticeToEuclidean k`, replacing the source's coordinatewise
  `unfold velocityBracket` + `continuous_finset_sum` (which read coordinates off the
  sup-normed `X d` and no longer type-checks); `A_ratio_le` routes through
  `sobolevGevreyWeight_apply` instead of `sgWeight_def`.
- `PeriodicBox.LatticeVec d = Fin d → ℤ` is byte-identical on both sides of the
  migration and is used unchanged.
- **Verbatim port** of
  `PDE/HarmonicAnalysis/Volterra/DensityDecayTransfer/Basic.lean` at TestProject tag
  `phase4-volterra-split` (`adf5841`) — itself the byte-exact first slice of the
  2,269-line `DensityDecayTransfer.lean`. Statements verbatim modulo the re-typing
  above; no statement restated, reordered or reproved.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `eq:K0`, `eq:Kbeta`, `eq:epsilons` and `def:kernel-norms` remain unclaimed by
  design (see *Representation choice* above): they describe the paper's sup-form
  kernels, which this development deliberately replaces by the dominating explicit
  majorants. Claiming them would require either a `partial` row per definition or
  restating the sup-form kernels, neither of which the Stage-3 migration authorizes.
