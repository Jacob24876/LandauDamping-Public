---
module_path: LandauDamping/Echo/Row.lean
import_path: LandauDamping.Echo.Row
namespace: LandauDamping.Echo
dependency_layer: HarmonicAnalysis
status: production
source: p06pre-b-echo-resonance-sum
alignment:
  - label: thm:pre-b-echo
    declaration: echo_row_bound
    status: proved
tags:
  - echo-resonance
  - schur-test
  - gevrey
  - row-bound
  - landau-damping
---

# The row bound (M010)

Fifth submodule (in dependency order) of the ten-way split of the former
single-file `PDE/HarmonicAnalysis/EchoResonanceSum.lean` (9,020 lines, 261
declarations; **mechanical move only**, no statement or proof text altered).
Assembles the resonant **row** mass deliverable `echo_row_bound` (`lemma_011`,
M010): row reductions, the per-`ℓ` majorant and `∫⁻` bridge, the diagonal and
off-resonant row contributions, the small-time branch, and the final
window-split assembly.

## Main definitions

- `rowMajorant` — the per-`ℓ` **row majorant** of the concrete kernel on the resonant window: `2^b · (‖k‖/‖ℓ‖) · (t−τ) · exp(-(c·λ_∞)·⟨k−ℓ, kt−ℓτ⟩ˢ) · gain`, with the gain **kept** (the resonant core M010.c needs it).
- `colWeightedTailConst` — **`Cw_col(β)`** — the `ℓ`-uniform column weighted lattice tail constant (M005.a): `Sw_s(β) + S_s(β)`.

## Main theorems

- `kernelE_Sch` — the `ℝ≥0∞` kernel of `Sch` is just `ENNReal.ofReal` of `Sch` (definitional).
- `kernelE_Sch_eq_zero_of_lt` — off the support `τ ≤ t` the `ℝ≥0∞` kernel vanishes.
- `rowSum_Sch_eq` — **(M002 row window-additivity bridge.)** the full Schur row mass splits as the non-resonant window `[0,t/2]` plus the resonant window `[t/2,t]`.
- `colSum_Sch_eq` — **(M002 column window-additivity bridge.)** the full Schur column mass splits as the resonant window `[τ,2τ]` plus the non-resonant window `[2τ,∞)`.
- `jbr_ratio_le_two_pow` — **(R0b)** on the resonant window `τ ∈ [t/2,t]` the `⟨t⟩^b/⟨τ⟩^b` time-weight ratio is `≤ 2^b`.
- `amp_le_ratio` — **(R0c)** the amplitude factor `amp k ℓ` is `≤ ‖k‖/‖ℓ‖` (discrete Cauchy–Schwarz, then division by `‖ℓ‖² > 0`).
- `exp_neg_lam_le_lamInf` — **(λ-reduction)** replacing the time-dependent rate `λ(τ)` by the floor `λ_∞` weakens the decay, fixing the abstract rate `β = c·λ_∞`.
- `rowMajorant_nonneg` — the row majorant is nonnegative on the resonant window (there `t − τ ≥ 0`).
- `continuous_rowMajorant` — the row majorant is continuous in `τ` (input to `IntegrableOn`).
- `Sch_le_row_majorant` — **(Majorant)** the concrete kernel is dominated by `rowMajorant` on the resonant window, assembling R0b, R0c and the λ-reduction.
- `kernelE_setLIntegral_le_ofReal` — **(∫⁻ bridge)** the `ℝ≥0∞ ↔ ℝ` seam: the resonant-window `lintegral` of the concrete kernel is bounded by `ofReal` of the ordinary integral of the row majorant.
- `row_window_split` — **(Window split)** the resonant window is the disjoint measurable union of its resonant core (`Res`) and off-resonant part (`RegionO`).
- `one_le_rmag_kvec` — for a nonzero lattice mode `k`, the Euclidean length `rmag (kvec k) ≥ 1`.
- `colWeightedTailConst_nonneg` — the column weighted tail constant `Cw_col` is nonnegative.
- `colWeightedTail_le` — **`ℓ`-uniform column weighted tail bound (M005.a).** dividing the `ℓ`-dependent shifted weighted tail majorant by the transposed amplitude's `1/|ℓ|` prefactor gives a bound independent of `ℓ`.
- `kernelE_setLIntegral_le_ofReal_of_subset` — **(∫⁻ bridge, subset form)** the same `∫⁻` bridge, restricted to any measurable `S ⊆ [t/2,t]`.
- `echo_row_diag_le` — **(Diagonal `ℓ = k` row contribution.)** for `t ≥ 1` the full resonant-window mass of the diagonal kernel is bounded by `2^b · echoConstD (c·λ_∞) s`.
- `echo_row_regionO_le` — **(Off-resonant row contribution.)** for `t ≥ 1`, summing over `ℓ` the off-resonant part `[t/2,t] ∩ RegionO` of each per-`ℓ` kernel mass is bounded by `2^b · (C/8) · echoLatConstD (c·λ_∞/2) s`.
- `echo_row_DO_le` — **(M010.b deliverable.)** the combined diagonal + off-resonant row contribution.
- `echo_row_core_le` — **(Resonant-core row contribution, M010.c.)** for `t ≥ 1`, the sum over `ℓ` of the resonant-window slice `[t/2,t] ∩ Res` of each per-`ℓ` kernel mass is bounded by `2^b · C_⋆ · d · (S1_s(c''))^d`.
- `gain_le_one_fallback` — **(Gain drop, small-time.)** the gain `exp((λ(t) − λ(τ))·Aˢ) ≤ 1` on the resonant window for **every** `0 ≤ t` (not just `t ≥ 1`).
- `exists_regionO_sup_bound_pow1` — **Region-O exp-beats-poly sup constant, power 1 (small-time).** the profile `y ↦ y·e^{−γ(y/100)ˢ}` is bounded on `[0,∞)`.
- `rowMajorant_le_dropGain` — **(Gain-dropped row majorant.)** on the resonant window (`0 ≤ t`) the row majorant is `≤` its gain-free part, via the always-valid `gain_le_one_fallback`.
- `echoRowSum_split` — **(Row window decomposition.)** `echoRowSum` splits as the sum of the resonant-core and off-resonant window masses.
- `echo_row_smalltime_le` — **(Small-time row bound, `0 < t < 1`.)** `echoRowSum` is bounded by an absolute constant, via the window split, the gain-dropped majorant, and the always-valid resonance geometry.
- `echo_row_bound` — **(M010 deliverable, `lemma_011`.)** the resonant **row** mass `echoRowSum` is bounded by an absolute constant, uniformly in `t ≥ 0` and the nonzero mode `k`.

## Mathematical role

Delivers the row half of the packet's headline estimate: the window split
(`t ≥ 1`) into resonant core + off-resonant contributions, combined with the
small-time fallback (`0 ≤ t < 1`, via the always-valid gain-drop), gives the
uniform bound `echo_row_bound` on `echoRowSum`. This is the row-mass half of
the Schur-test hypothesis pair (row bound + column bound, M011) that the shell
feeds to `SchurTest.schur_test_l2`.

## Downstream users

`ColumnSetup` (imports this module for the shared `rowMajorant`/`∫⁻`-bridge
scaffolding and `one_le_rmag_kvec`), and downstream the shell's Schur-bound
assembly, which consumes `echo_row_bound` directly as the row half of the
Schur hypothesis pair.

## Compatibility notes

Imports `AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.FrequencyLine`
and `LandauDamping.Echo.ResonantCore`. Every bracket in this module is either
the **drift** bracket `mixedBracket (k − ℓ) (kt − ℓτ)` or the **on-line gain**
bracket `mixedBracket k (kt)`; both carry the velocity-frequency argument in
`EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)` (the source typed it in the
**sup**-normed `PDEGeometry.X d = Fin d → ℝ`). Statements are verbatim modulo
that re-typing. Proof-step differences: `sqrt_etaFreqSq_le_mixedBracket` +
`rmag_modeVel` becomes `mul_latticeNorm_le_mixedBracket_onLine`;
`simp only [rmag, kvec]` unfolding to `√(∑ᵢ kᵢ²)` becomes
`CylinderFourier.latticeNorm_eq_sqrt_sum`; `(… : Fin d → ℝ)` ascriptions on the
drift vector become `(… : EuclideanSpace ℝ (Fin d))`. The gain bracket
`mixedBracket k.val (modeVel t k)` **is** `AnalysisBase`'s on-line bracket
`mixedBracket k (t • latticeToEuclidean k)` (by `rfl`), so
`SourceNormalized/FrequencyLine`'s `B(t,k)` API applies to it directly;
`mul_latticeNorm_le_mixedBracket_onLine` is the one place the row estimate
actually needs it (the amplitude/threshold hypothesis `|k|·t ≤ A` of
`scalar_echo_bound`). No numeric constants diverge from the pre-migration
source in this file; the `202/100` amplitude-comparability bound consumed here
(via `amplitude_comparability`) is defined and already corrected in `Defs.lean`.

This is a **verbatim port** of `PDE/HarmonicAnalysis/EchoResonanceSum/Row.lean`
at TestProject tag `phase4-echo-split` (`fb9f5ff`): statements verbatim modulo
the velocity-frequency re-typing above; proofs verbatim except where the norm
instance discharges a coordinate computation.

## Deferred tasks

None. Mechanical split only — no `sorry`/`admit`/`axiom`, no statement or
proof text altered from the original monolith.
