---
module_path: LandauDamping/Volterra/DensityDecayTransfer/KernelNorms.lean
import_path: LandauDamping.Volterra.DensityDecayTransfer.KernelNorms
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: production
source: volterra-density-decay-a
alignment:
  - label: eq:eps-beta
    declaration: epsBeta_le
    status: proved
  - label: lem:eps-small
    declaration: epsBeta_le_half
    status: proved
  - label: lem:eps-small
    declaration: epsBeta_lt_one
    status: proved
tags:
  - volterra
  - density-decay
  - kernel-norms
  - smallness
  - integrability
  - change-of-variables
  - eLpNorm
  - landau-damping
---

# Density-decay transfer — kernel-norm finiteness and smallness

The genuine analytic content of the kernel-norm milestone (`lem:eps-small`): the
per-mode weighted majorant `Kβmaj(·,k)` lies in `L¹(Ioi 0)` with norm
`≤ CintBeta·δ·|k|⁻²`, hence — using the integer quantization `|k| ≥ 1` — the
mode-uniform bound `ε_β ≤ CintBeta·δ` (`eq:eps-beta`), and then the smallness
thresholds `δ_β := 1/(2·CintBeta)`, `ε_β ≤ 1/2`, `ε_β < 1`, and the Peetre-adjusted
product `CpBeta·ε_β < 1`.

The mechanism throughout is the dilation `u = |k|·r`: the pointwise bound
`Kβmaj(r,k) ≤ C*·2^(σ/2)·δ·|k|⁻¹·(moment integrand)(|k|·r)` acquires a *second*
`|k|⁻¹` from the change of variables, giving the sharp `|k|⁻²` factor. The one
external input is R3b,
`OneDimIntegralEstimates.integrableOn_mul_exp_neg_mul_sq_one_add_sq_rpow_mul_exp_rpow`.

## Main definitions

- `momentIntegrand` — the 1-D moment integrand
  `u ↦ u·exp(-a*u²)·(1+u²)^((σ+β)/2)·exp(λu^s)`, whose `(0,∞)` integral is
  `CintBeta/(C*·2^(σ/2))`. Named so that the change of variables and the
  integrability input can be quoted against one function rather than an inline
  expression.
- `deltaBeta` — the smallness threshold `δ_β := 1/(2·CintBeta)` of `lem:eps-small`.

## Main theorems

- `momentIntegrand_def` — the `rfl` display lemma.
- `momentIntegrand_nonneg` — the moment integrand is nonnegative on `0 ≤ u`.
- `integrableOn_momentIntegrand` — **R3b consumption.** The moment integrand is
  integrable on `(0,∞)` for `0 ≤ σ+β`, `0 < a*`, `0 ≤ λ`, `0 ≤ s < 1`; a
  `neg_mul` realignment away from
  `OneDimIntegralEstimates.integrableOn_mul_exp_neg_mul_sq_one_add_sq_rpow_mul_exp_rpow`
  at `a := a*`, `n := σ+β`.
- `CintBeta_nonneg` — `0 ≤ CintBeta` for `0 ≤ C*`, from `setIntegral_nonneg` on the
  nonnegative moment integrand.
- `velocityBracket_onLine_rpow_half` — **the on-line separation bracket as a scaled
  bracket**: `⟨kr⟩^μ = (1 + (|k|·r)²)^(μ/2)` for *every* real `r` and `μ` and every
  `k`, from `CylinderFourier.velocityBracket_smul_latticeToEuclidean_sq`. A **local**
  declaration of this module (it was one in the source too), not a base export; it is
  what converts the bracket powers of `Kβmaj` into the moment integrand's
  `(1+u²)`-power.
- `Kβmaj_le_scaledMoment` — **the pointwise crux.** For `r > 0` and `k ≠ 0` under
  `ModelKernelBound`, `Kβmaj(r,k) ≤ C*·2^(σ/2)·δ·|k|⁻¹·(moment integrand)(|k|·r)`:
  merge the two bracket powers (`⟨kr⟩^β·⟨kr⟩^σ = ⟨kr⟩^(σ+β)`, `Real.rpow_add` on the
  positive bracket), rewrite them by `velocityBracket_onLine_rpow_half`, and insert
  the Gaussian kernel bound `‖K(r,k)‖ ≤ C*·δ·r·exp(-a*|k|²r²)` with
  `exp(-a*|k|²r²) = exp(-a*(|k|r)²)`.
- `scaledMoment_integrableOn` — the scaled majorant `r ↦ c·(moment
  integrand)(|k|·r)` is integrable on `(0,∞)` for `k ≠ 0`
  (`integrableOn_Ioi_comp_mul_left_iff` at the positive dilation `|k|`, then R3b).
- `scaledMoment_integral_eq` — **the exact scaled integral.** For `k ≠ 0`,
  `∫_{r>0} (C*·2^(σ/2)·δ·|k|⁻¹)·(moment integrand)(|k|·r) dr = CintBeta·δ·(|k|²)⁻¹`;
  an unconditional identity (`integral_comp_mul_left_Ioi` needs no integrability),
  and the place the second `|k|⁻¹` is produced.
- `Kβmaj_integrableOn` — `Kβmaj(·,k) ∈ L¹(Ioi 0)` for `k ≠ 0` under the model kernel
  bound, by `Integrable.mono'` against the scaled majorant.
- `Kβmaj_setIntegral_le` — **the `L¹`-norm bound with the sharp `|k|⁻²` factor**:
  `∫_{r>0} Kβmaj(·,k) ≤ CintBeta·δ·(|k|²)⁻¹` (`setIntegral_mono_on` +
  `scaledMoment_integral_eq`).
- `eLpNorm_Kβmaj_le` — **the per-mode `eLpNorm` bound**
  `‖Kβmaj(·,k)‖_{L¹(Ioi 0)} ≤ ofReal (CintBeta·δ)`, i.e. the `k`-free form: this is
  where `k ≠ 0` is spent, through `(|k|²)⁻¹ ≤ 1` from
  `CylinderFourier.one_le_latticeNorm_sq`. The `∫ → ∫⁻` transfer is
  `ofReal_integral_eq_lintegral_ofReal` on the nonnegative integrand.
- `epsBeta_le` — **`eq:eps-beta`.** `ε_β ≤ ofReal (CintBeta·δ)`: the mode-uniform
  weighted Volterra constant is bounded by the `k`-free integral constant times `δ`.
  `iSup_le` over the nonzero modes against `eLpNorm_Kβmaj_le`, given a measurable
  kernel slice at every mode.
- `eps0_le` — `ε₀ ≤ ofReal (CintBeta·δ)`, the monotone form: `eps0_le_epsBeta`
  chained with `epsBeta_le`.
- `epsBeta_le_half` — **`lem:eps-small`, the smallness clause.** For
  `0 < CintBeta` and `δ ≤ δ_β = 1/(2·CintBeta)`, `ε_β ≤ ofReal (1/2)`.
- `epsBeta_lt_one` — **`lem:eps-small`, the `< 1` clause.** `ε_β < 1` under the same
  threshold — the hypothesis the Neumann series downstream needs.
- `CpBeta_mul_epsBeta_lt_one` — `ofReal (CpBeta β) · ε_β < 1` under `δ ≤ δ*` with
  `CpBeta·CintBeta·δ* ≤ 1/2`. Note this is the **product** threshold, strictly
  stronger than `deltaBeta`, because the Peetre constant `CpBeta = 2^(β/2)` must be
  absorbed too; it is the smallness input to the pointwise absorption downstream.

## Mathematical role

Turns the standing model kernel bound `eq:kernel-bound` into the two numbers the rest
of the development runs on: the finiteness statement `ε_β ≤ CintBeta·δ` and the
smallness statements `ε_β ≤ 1/2 < 1` and `CpBeta·ε_β < 1`. The `|k|⁻²` factor is
sharp and is the reason the mode-uniform supremum is finite at all: without the
dilation's second `|k|⁻¹` the bound would carry a `|k|⁻¹` that the `⨆_{k≠0}` cannot
absorb.

## Downstream users

`VolterraOperator` / `NeumannSeries` (Stage 3 slice 2) consume `epsBeta_lt_one` and
`eps0_le` as the contraction hypothesis; the pointwise transfer slice consumes
`CpBeta_mul_epsBeta_lt_one`. `Kβmaj_integrableOn` and `eLpNorm_Kβmaj_le` are the
`MemLp`/`eLpNorm` prerequisites of the absorption step.

## Compatibility notes

- Imports only `LandauDamping.Volterra.DensityDecayTransfer.Basic` (hence
  transitively `Mathlib`, `AnalysisBase`'s `PeriodicBox` / `ConvolutionLp` /
  `FrequencyLine` / `VelocityMoments`, and
  `LandauDamping.Base.OneDimBracketIntegral`).
- **Velocity-frequency re-typing.** As in `Basic.lean`: `latticeVecToX k` is
  `CylinderFourier.latticeToEuclidean k`, and `latticeFreqSq k` is
  `CylinderFourier.latticeNorm k ^ 2` (`latticeNorm_sq`), so the source's
  `Real.sqrt (latticeFreqSq k)` is spelled `latticeNorm k` — the same real number.
  Statements verbatim modulo that re-typing.
- **The re-typing shortens three proofs rather than complicating them.** Every step
  in the source whose only job was to undo its own `Real.sqrt` disappears:
  `latticeFreqSq_nonneg` (degenerate — the base's `latticeNorm k ^ 2` is a square,
  so `sq_nonneg`/`positivity` covers it and no hypothesis is needed),
  `Real.sq_sqrt` in `velocityBracket_onLine_rpow_half` and
  `Kβmaj_le_scaledMoment`, and `Real.mul_self_sqrt` in `scaledMoment_integral_eq`
  (now `← mul_inv` + `← pow_two`). Correspondingly
  `MixedBracketGeometry.one_le_sqrt_latticeFreqSq` is
  `CylinderFourier.one_le_latticeNorm`,
  `MixedBracketGeometry.one_le_latticeFreqSq` is
  `CylinderFourier.one_le_latticeNorm_sq`, and
  `MixedBracketGeometry.velocityBracket_smul_latticeVecToX_sq` is
  `CylinderFourier.velocityBracket_smul_latticeToEuclidean_sq`.
- `velocityBracket_onLine_rpow_half` is a **local** declaration of this module, not a
  base symbol; it travels with the migration under its own name.
- `OneDimIntegralEstimates.integrableOn_mul_exp_neg_mul_sq_one_add_sq_rpow_mul_exp_rpow`
  resolves in `AnalysisBase.FunctionSpaces.OneDimIntegralEstimates` — same name, same
  namespace, same statement as the source's.
- **`lem:eps-small` carries two rows** (`epsBeta_le_half` and `epsBeta_lt_one`)
  because the paper's lemma states both `ε_β ≤ 1/2` and `< 1` in one breath and the
  Lean splits them; both are `proved`, neither is narrower. `eq:eps-beta`'s
  finiteness half (`C_β < ∞`) is `integrableOn_momentIntegrand` + the `ENNReal.ofReal`
  target of `epsBeta_le`, so the row's declaration is the inequality.
  `CpBeta_mul_epsBeta_lt_one` and `eps0_le` get no row: they are packaging corollaries
  for downstream milestones, with no separate labelled statement in the paper.
- **Verbatim port** of
  `PDE/HarmonicAnalysis/Volterra/DensityDecayTransfer/KernelNorms.lean` at
  TestProject tag `phase4-volterra-split` (`adf5841`) — the byte-exact second slice of
  the 2,269-line `DensityDecayTransfer.lean`. Nothing restated, reordered or reproved.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- B123's `lem:Cint-integrable` / `lem:Cint-integral-pos` are the `β = 0`
  specializations of `integrableOn_momentIntegrand` and of the positivity of
  `CintBeta`. They are deliberately **not** claimed here: the declarations that cite
  them (`L4`, `L5`) live in the Gaussian modules of Stage 3 slice 4, and that is where
  their rows belong.
