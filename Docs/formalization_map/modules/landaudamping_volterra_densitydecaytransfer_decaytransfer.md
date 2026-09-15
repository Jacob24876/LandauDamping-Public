---
module_path: LandauDamping/Volterra/DensityDecayTransfer/DecayTransfer.lean
import_path: LandauDamping.Volterra.DensityDecayTransfer.DecayTransfer
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: partial
source: volterra-density-decay-a
alignment:
  - label: lem:general-transfer
    declaration: eLpNorm_A_volterraSolution_le
    status: partial
    divergence: proved only at the fixed exponent p = 2 and for a single fixed mode
      k, not for the paper's every-1≤p≤∞ statement nor its ℓ^q_k(w) mixed-norm
      corollary; and the a-priori profile finiteness `A·‖ρ‖ ∈ L²` is an added
      hypothesis, where the paper's proof instead derives it from the Neumann
      iteration of cor:picard (its parenthetical at eq:Lp-transfer).
  - label: eq:Lp-transfer
    declaration: eLpNorm_A_mul_volterraSolution_le
    status: partial
    divergence: the paper's literal A·ρ̂ display, proved only at p = 2 for a fixed
      mode k, with the same added a-priori MemLp hypothesis on ρ as
      eLpNorm_A_volterraSolution_le, which the paper derives rather than assumes.
  - label: lem:pointwise-transfer
    declaration: A_mul_volterraSolution_pointwise_le
    status: partial
    divergence: the a-priori weighted sup bound R_k on ρ (`hR`) is an added
      hypothesis; the paper defines R_k as a supremum, assumes its finiteness only
      provisionally, and discharges it at the end of the proof from the Neumann
      representation of cor:picard — so the Lean holds only for those solutions of
      the Volterra equation that additionally satisfy that bound, a narrower class.
  - label: eq:rho-pointwise
    declaration: A_mul_volterraSolution_pointwise_le
    status: partial
    divergence: same added a-priori bound `hR` as the lemma it displays; the
      inequality itself, including the B_k numerator of rmk:numerator, is verbatim.
  - label: eq:rho-decay-final
    declaration: A_mul_volterraSolution_decay
    status: partial
    divergence: same added a-priori bound `hR`; the division by ⟨kt⟩^β is lossless,
      so nothing else separates it from the paper's display.
  - label: eq:summary-L1-pointwise
    declaration: A_mul_volterraSolution_setIntegral_le
    status: partial
    divergence: same added a-priori bound `hR` as the pointwise decay it integrates;
      the |k|⁻¹ Jacobian, the c_β constant and the β > 1 threshold are verbatim.
tags:
  - volterra
  - density-decay
  - decay-transfer
  - weighted-l2
  - pointwise-decay
  - absorption
  - geometric-iteration
  - eLpNorm
  - landau-damping
---

# Density-decay transfer — the three transfer estimates

## Why `status: partial` rather than `production`

Demoted at **Stage-8 slice 3**, on the `hR` half of this module and on nothing else.

The criterion (`scripts/check_page_status.py`) is that `production` means the module
assumes nothing, and that a hypothesis counts as *undischarged* only when the repo
contains no proof of it for any concrete instance. This module's two added
hypotheses land on opposite sides of that line, which is why it took a measurement
rather than a reading:

| hypothesis | rows | witness in this repo | verdict |
|---|---|---|---|
| `hρ` : `A·‖ρ‖ ∈ L²` | `lem:general-transfer`, `eq:Lp-transfer` | `NeumannSeries.memLp_A_rhoNeumann`, consumed with no `hρ` at `GaussianMain.K_VP_rhoNeumann_Xnorm_bound` | reusability — would not demote |
| `hR` : `⟨kt⟩^β·A·|ρ̂| ≤ R_k` | `lem:pointwise-transfer`, `eq:rho-pointwise`, `eq:rho-decay-final`, `eq:summary-L1-pointwise` | **none** | gap |

Nothing in this repo proves `hR` for any `ρ`, including `rhoNeumann` — the tail
argument on the partial sums that Paper A uses to discharge it is not formalized.
Two independent measurements agree that the pointwise chain is a dead end as it
stands:

- `grep` for `A_mul_volterraSolution_pointwise_le`, `A_mul_volterraSolution_decay`
  and `A_mul_volterraSolution_setIntegral_le` across `LandauDamping/` returns **no
  call site outside this file** (the two hits in `SummaryExport.lean` are prose in a
  documentation block, lines 283 and 285).
- No downstream theorem states the pointwise decay unconditionally, the way
  `K_VP_rhoNeumann_Xnorm_bound` states the `L²` transfer.

So four of the six rows are conditional on a hypothesis that is not merely unproved
but **not known to be satisfiable**: as written, the pointwise decay results could be
vacuous and nothing in the repo would show it. That is the `CarrierBridge` shape, and
it gets the `CarrierBridge` verdict.

**What this is not.** It is not the fixed exponent `p = 2`, not the single fixed mode
`k`, and not the missing `ℓ^q_k(w)` layer — those are scope, they leave the theorems
unconditional, and on their own they would have left this page `production` (they are
exactly what keeps `NeumannSeries` and `VolterraOperator` at `production`). It is also
not `hvolt`, `hKb` or `hεβ`, which Paper A states as standing hypotheses; transcribing
a source's hypothesis is never a demotion.

**What flips it back.** Either the tail argument that discharges `hR` for the Neumann
partial sums, or a consumer that instantiates the pointwise chain at a concrete `ρ`
and closes the hypothesis the way `GaussianMain` closes `hρ`. Registered as
`MATH-hR`; the `L²` half of the module needs nothing.

## Overview

The transfer node. Takes an **arbitrary** solution of the per-mode Volterra equation
`eq:volterra` — not only the Neumann sum constructed in `NeumannSeries` — and moves a
bound on the source `H` onto `ρ`, in three norms: weighted `L²` in time, weighted `L∞`
(pointwise decay), and `L¹` in time.

The `L²` and the `L∞` routes are genuinely different absorptions, and that is the
mathematical content of the module. The first absorbs inside `ℝ≥0∞` against the a-priori
finiteness of `‖A·‖ρ‖‖₂`; the second absorbs a geometric sequence of *sup* bounds. Both
are per mode, at fixed `p = 2` and `p = ∞` respectively.

## Main definitions

- `cBeta` — the **mode-free `L¹`-in-time constant** `c_β := ∫_{Ioi 0} (1+u²)^{-β/2} du`
  of `eq:summary-L1-pointwise`. Defined unconditionally, but finite only for `β > 1`;
  being `k`-free is the point — it leaves the explicit `|k|⁻¹` as the only frequency
  dependence in the `L¹_t` bound.

## Main theorems

- `ennreal_absorb_le` — **the `ℝ≥0∞` absorption algebra**: `X ≠ ∞`, `ε < 1` and
  `X ≤ Y + ε·X` give `X ≤ (1−ε)⁻¹·Y`. Both hypotheses are essential: `X = ∞` makes the
  truncated subtraction lossy and `ε ≥ 1` makes the rearrangement vacuous. No measure
  theory and nothing domain-specific — pure order arithmetic in `ℝ≥0∞`.
- `eLpNorm_A_volterraSolution_le` — **`lem:general-transfer` at `p = 2`**, per mode:
  `‖A·‖ρ‖‖₂ ≤ (1−ε₀)⁻¹·‖A·‖H‖‖₂`. Pointwise triangle inequality on `eq:volterra`,
  `eLpNorm` monotonicity, the non-absorbing per-step bound
  `eLpNorm_A_volterraOp_le` for the `ε₀·X` term, then `ennreal_absorb_le`. The Volterra
  identity is needed only a.e.
- `eLpNorm_A_mul_volterraSolution_le` — the same bound in the paper's literal `A·ρ̂`
  form (`eq:Lp-transfer`), obtained by rewriting both sides through
  `NeumannSeries`' `eLpNorm_A_mul_eq`.
- `A_mul_volterra_pointwise_step` — **the one-step weighted-`L∞` contraction, and the
  analytic heart of the pointwise route**: from a uniform sup bound `M` on
  `⟨kτ⟩^β·A(τ)·|ρ̂(τ)|` and the kernel mass `∫₀^∞ K_β(·,k) ≤ ε_β`, the Volterra equation
  gives `⟨kt⟩^β·A·|ρ̂| ≤ B_k + CpBeta·ε_β·M` at every `t ≥ 0`. Combines `eq:K0-control`
  (`K0maj_control`) with the Peetre time-weight split
  (`velocityBracket_time_weight_split`) to collapse the convolution integrand, and
  reflects the mass onto `(0,t]` via `intervalIntegral.integral_comp_sub_left`. Needs the
  Volterra identity *pointwise*, not a.e., because the conclusion is pointwise.
- `A_mul_volterraSolution_pointwise_le` — **`eq:rho-pointwise`**: iterate the one-step
  contraction from the a-priori bound `R_k` and pass to the limit of the geometric
  sequence `L + (CpBeta·ε_β)ⁿ·(R_k − L)`, `L = B_k/(1 − CpBeta·ε_β)`. The numerator stays
  `B_k` per `rmk:numerator`; `CpBeta` enters only the denominator. Note `CpBeta β · ε_β < 1`
  is the real hypothesis and is **not** implied by `ε_β < 1` alone.
- `A_mul_volterraSolution_decay` — **`eq:rho-decay-final`**, the divided form
  `A·|ρ̂| ≤ D_k·⟨kt⟩^{-β}`. Lossless, since `⟨kt⟩ > 0` always.
- `cBeta_def` / `cBeta_pos` — the `rfl` display lemma and positivity for `β > 1`. The
  threshold is exact: below it the Bochner integral of a non-integrable nonnegative
  function is `0` and positivity is false.
- `A_mul_volterraSolution_setIntegral_le` — **`eq:summary-L1-pointwise`**: integrating the
  decay in time under `u = |k|·t` yields
  `∫_{Ioi 0} A·‖ρ‖ ≤ (c_β/(1−CpBeta·ε_β))·|k|⁻¹·B_k`. The `|k|⁻¹` gain is exactly the
  Jacobian of that substitution, and `β > 1` is essential — it is `c_β`'s convergence
  threshold, and at `β ≤ 1` the conclusion is false.

## Mathematical role

This is where "the kernel is small" becomes "the density inherits the source's decay".
Everything upstream (`KernelNorms`, `VolterraOperator`) builds the smallness constants
`ε₀`, `ε_β`; everything downstream (`SummaryExport`, and the Gaussian capstone of slice 4)
consumes these three inequalities. Because the statements quantify over an arbitrary `ρ`
hypothesised to satisfy `eq:volterra`, they are reusable against any construction of a
solution — `NeumannSeries` is what certifies the hypothesis is not vacuous.

## Downstream users

`SummaryExport` consumes `eLpNorm_A_volterraSolution_le` for the `X`-norm summation and
`A_mul_volterraSolution_setIntegral_le` for the `L¹_t` route; slice 4's Gaussian-kernel
capstone instantiates the whole chain at the concrete VP kernel with `ρ = rhoNeumann`.

## Compatibility notes

- Imports `LandauDamping.Volterra.DensityDecayTransfer.NeumannSeries` (hence transitively
  `Mathlib`, `AnalysisBase`'s `PeriodicBox` / `ConvolutionLp` / `FrequencyLine` /
  `VelocityMoments`, and `LandauDamping.Base.{OneDimBracketIntegral, CountableMinkowskiL2}`).
- **Velocity-frequency re-typing**, as in `Basic`, `KernelNorms`, `VolterraOperator` and
  `NeumannSeries`: `latticeVecToX k` is `CylinderFourier.latticeToEuclidean k`,
  `sgWeight_def` is `sobolevGevreyWeight_apply`, and `latticeFreqSq k` is
  `CylinderFourier.latticeNorm k ^ 2` (`latticeNorm_sq`). In particular the source's
  `Real.sqrt (latticeFreqSq k)` — the separation magnitude `|k|` carrying the `L¹_t`
  Jacobian — is spelled `latticeNorm k`. Same real number; statements verbatim modulo the
  re-typing.
- **One proof-body difference, not touching a statement.** In
  `A_mul_volterraSolution_setIntegral_le` the source's `one_le_sqrt_latticeFreqSq hk`
  becomes `CylinderFourier.one_le_latticeNorm hk`, with no `Real.sqrt`-squaring step to
  undo.
- **The added a-priori hypotheses are the module's whole fidelity story, and there are
  two of them, not one.** The pointwise chain assumes `hR`
  (`⟨kt⟩^β·A·|ρ̂| ≤ R_k`); the `L²` pair assumes `hρ` (`A·‖ρ‖ ∈ L²`). Both are things the
  paper *derives* rather than assumes — `lem:pointwise-transfer`'s proof says "Assume first
  `R_k<∞`; finiteness is justified at the end" and closes it from `cor:picard`, and
  `lem:general-transfer`'s proof carries the parenthetical "the norm `‖Aρ̂‖_{L^p_t}` is
  finite for `p<∞` once `‖AH‖_{L^p_t}<∞`, by the Neumann iteration of
  Corollary~\ref{cor:picard}". Resolved against
  `Volterra_Density_Decay_A.tex` at TestProject tag `phase4-tex-sources` (`07684c7`),
  lemma bodies at lines 286–330 and 381–430. Hence every row here is `partial`. This
  **corrects the Stage-3 blueprint**, which listed the four `hvolt`-conditional theorems
  (including `eLpNorm_A_volterraSolution_le`) as uniformly `exact`: that call is right about
  `hvolt` and `hKb`, which the paper genuinely does treat as hypotheses, but `hρ` is the
  same species as `hR` and gets the same treatment.
- **`hvolt` itself is faithful, and is not what makes these rows `partial`.** Paper A is
  deliberately abstract: its §1 states the kernel bound (`eq:kernel-bound`) and the Volterra
  relation (`eq:volterra`) as standing hypotheses on arbitrary `H` and `K`. Assuming them in
  Lean is transcription, not weakening.
- **No rows for `ennreal_absorb_le`, `A_mul_volterra_pointwise_step`, `cBeta`, `cBeta_def`
  or `cBeta_pos`.** The first is domain-free `ℝ≥0∞` arithmetic. The second is the inline
  first display of `lem:pointwise-transfer`'s proof, with no label of its own — recording it
  against the lemma a second time would inflate the correspondence table without adding
  fidelity information, exactly as with `NeumannSeries`' interchange gates. The last three
  are this repo's required constant-plus-positivity idiom for the paper's `c_β`.
- **`lem:L1-from-pointwise` carries no row here.** Its standalone conversion
  (pointwise decay ⟹ `L¹_t` bound) is not a separate declaration; it is performed inline
  inside `A_mul_volterraSolution_setIntegral_le`, which proves the *combined* statement
  `thm:summary`(c1) — so the row is bound to `eq:summary-L1-pointwise`, the combined
  display, and not to the intermediate lemma.
- **`CpBeta` is the paper's `C_β = 2^{β/2}`** of `lem:peetre`, supplied by `KernelNorms`;
  the `∫₀^∞ K_β(·,k) ≤ ε_β` hypothesis is discharged there by `Kβmaj_setIntegral_le` /
  `CpBeta_mul_epsBeta_lt_one`.
- **Verbatim port** of
  `PDE/HarmonicAnalysis/Volterra/DensityDecayTransfer/DecayTransfer.lean` at TestProject
  tag `phase4-volterra-split` (`adf5841`) — the byte-exact fifth slice of the 2,269-line
  `DensityDecayTransfer.lean`. All 10 source declarations carried over under their own
  names; nothing restated, reordered or reproved. The source's `maxHeartbeats` guard on the
  induction step is retained, carrying the explanatory comment this repo's
  `linter.style.maxHeartbeats` requires.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`hρ` is discharged; `hR` is not, and that is what makes this page `partial`
  (`MATH-hR`).** `NeumannSeries.memLp_A_rhoNeumann` *is* `hρ` at `ρ = rhoNeumann`, and
  `GaussianMain.K_VP_rhoNeumann_Xnorm_bound` already states the `L²` conclusion with no
  `hρ` in sight — so the `L²` pair owes nothing. `hR` has no witness anywhere in the repo
  and the three theorems carrying it have no call sites; closing it needs Paper A's tail
  argument on the Neumann partial sums, which is **new mathematics, not bookkeeping**. The
  earlier note here said both were "closable without new mathematics"; that was right about
  `hρ` and wrong about `hR`, and the difference is exactly the page-status verdict.
- The `ℓ^q_k(w)` mixed-norm layer and general `1 ≤ p ≤ ∞` of `lem:general-transfer` remain
  unformalized (see the `divergence:` rows). The `ℓ²_k` instance the development actually
  needs lands in `SummaryExport`'s `X`-norm summation.
