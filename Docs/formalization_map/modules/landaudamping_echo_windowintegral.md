---
module_path: LandauDamping/Echo/WindowIntegral.lean
import_path: LandauDamping.Echo.WindowIntegral
namespace: LandauDamping.Echo
dependency_layer: HarmonicAnalysis
status: production
source: p06pre-b-echo-resonance-sum
alignment:
  - label: lem:P06-nonres
    declaration: nonres_row_bound
    source: p06-echo-schur-kernel
    status: proved
    divergence: >
      Per-row `source:` override, added at Stage 8 slice 1. This row inherited the
      page's `p06pre-b-echo-resonance-sum`, but `lem:P06-nonres` exists only in the
      parent packet `P06_echo_schur_kernel_corrected_detailed.tex` -- the label is
      right and the attribution was wrong. The same label is attributed correctly on
      the `GainDecay` page, which is what made it a one-row slug error rather than a
      wrong correspondence. Found by the corpus-wide label sweep
      (`scripts/check_labels.py`); the statement itself is unchanged and stays
      `proved`.
  - label: lem:pre-b-echo-col
    declaration: echo_col_bound
    status: proved
tags:
  - echo-resonance
  - schur-test
  - gevrey
  - lintegral
  - landau-damping
---

# Window integrals and the column deliverable (M005.m, M011.j, M011.k)

The non-parallel per-mode window integral bound on the `gramDet ≥ 1` branch,
the `τ`-uniform far-tail integral bound, and the column deliverable bounding
`echoColSum`. Split from the former single-file
`PDE/HarmonicAnalysis/EchoResonanceSum.lean` (9,020 lines, 261 declarations);
**mechanical move only** — no statement or proof text was altered. Assembles
the non-resonant row bound `nonres_row_bound` (all `t ≥ 0`) and the legacy
far-tail column deliverable `echo_col_bound` (`[2τ,∞)`, M011.k).

## Main definitions

- `echoColGainRateDip` — the dip-evaluated gain rate `G₁·2^{−a/2}` (a definite positive real) of the column far tail `t ∈ [2τ,∞)`: the rate of `echo_col_gain_le_dip`, obtained from `echoColGainRate` by eliminating `τ` via `⟨τ⟩^a ≤ ⟨t⟩^a` on `2τ ≤ t`.

## Main theorems

- `resColMajorantG_window_integral_nonpar` — **non-parallel per-mode window integral bound (M005.m).** On the `ℓ ∦ k` branch (`gramDet k ℓ ≥ 1`) and `τ ≥ 1`, the gain-retaining resonant column majorant is integrable on `[τ,2τ]` and its integral is bounded by `(|k|/|ℓ|)·exp(−(cλ_∞/2)|k−ℓ|ˢ)·C` for a definite nonnegative constant `C`, uniform in `τ, k, ℓ`. Route: the drift `kt−ℓτ` decomposes exactly into an affine wing `A(t) = |k|·|t−t₁|` and a `t`-independent perpendicular scale `B = τ·√(gramDet k ℓ)/|k|` (`rmag(kt−ℓτ)² = A(t)² + B²`), the gain is dropped (`gain_le_one_fallback`), and the residual `B`-factor is tamed by the Gevrey sup bound `exists_regionO_sup_bound_pow1`.
- `nonResRow_smalltime_le` — **(per-`t` non-resonant small-time row bound.)** The load-bearing per-`t` lemma behind `nonres_row_bound_small`: for a fixed `0 < t ≤ 1` and a `RegionO` sup constant `C_O`, the non-resonant row mass is bounded by the absolute constant `(Ares + AO)·echoLatConstD`, exactly as the resonant `echo_row_smalltime_le`. Splits the window `[0,t/2]` into `Res` (amplitude comparability) and `RegionO` (velocity-slot floor).
- `nonres_row_bound_small` — **non-resonant row bound, small-time branch `0 ≤ t ≤ 1` (M004.e, `lemma_001` half).** `nonResRowSum P s c t k` is bounded by an absolute constant, uniformly in `t` and `k`; `t = 0` is trivial (the window `[0,0]` is null), and `0 < t ≤ 1` is supplied by `nonResRow_smalltime_le`.
- `nonres_row_bound` — **non-resonant row bound, all `t ≥ 0` (`lemma_001`, `lem:P06-nonres`).** `nonResRowSum P s c t k` is bounded by a single absolute constant `C`, uniformly in `t ≥ 0` and `k`, combining `nonres_row_bound_large` (`t ≥ 1`, M004.d) and `nonres_row_bound_small` (`0 ≤ t ≤ 1`, M004.e) by `max`. Consumed by M006 as `C_nr` in `rowSum_Sch_eq = nonResRowSum + echoRowSum`.
- `echoColGainRateDip_pos` — `echoColGainRateDip` is positive.
- `echo_col_gain_le_dip` — **`lemma_009` dip corollary (M011.h).** Eliminating `τ` from the gain majorant: on `2τ ≤ t`, `t ≥ 1`, the gain is bounded by the pure `t`-power decay `exp(−G₁·2^{−a/2}·t^{s−a})` (`s − a > 0`), the `τ`-uniform ingredient M011.j evaluates at the dip.
- `rpow_mul_exp_neg_rpow_bounded` — **(M011.j exp-beats-poly helper.)** For real exponents `p, q > 0` and rate `D > 0`, `t ↦ t^p · exp(−D·t^q)` is bounded on `[1,∞)` by a finite nonnegative constant, via `GevreyScalarInequalities.self_le_const_mul_exp_rpow`.
- `resCol_interiorDip_bounded` — **(M005.r1 — CORRECTED constrained-interior 2-parameter exp-beats-poly helper.)** The interior-dip profile `(m/K)·exp(−D·K^s·τ^{s−a−1}·m)` on the constrained region `m ∈ [τ/K, τ]` is bounded by a `(τ,K,m)`-uniform constant; the abstract touch-5 form without the two-sided `m`-constraint was numerically false (dropped a `1/K` factor), so this is the faithful constrained-interior statement.
- `continuous_echoColMajorantG` — **continuity of the column majorant in the output time `t`** (for the domination-based integrability argument in the far-tail bound); every factor is a continuous function of `t`.
- `echoColMajorantG_tail_integral_bound` — **(M011.j deliverable — τ-uniform far-tail integral bound.)** A definite finite nonnegative constant `C`, uniform in `τ ≥ 0` and the modes `k, ℓ`, such that the gain-retaining column majorant `echoColMajorantG` is integrable on the far tail `[2τ,∞)` and its integral is dominated by `(|k|/|ℓ|)·exp(−(cλ_∞/2)|k−ℓ|ˢ)·C`. Combines the gain's exp-beats-poly domination of `⟨t⟩^b·(t−τ)` (via `echo_col_gain_le_dip` + `rpow_mul_exp_neg_rpow_bounded`) with the drift's translation-invariant Gevrey profile at the dip `t₀ = τ|ℓ|/|k|` (via `rmag_modeVel_sub_ge`, integrating to the finite `echoConstM`).
- `latMag_sub_eq_rmag_kvec_sub` — `latMag (k − ℓ) = rmag (kvec k − kvec ℓ)`: the integer lattice magnitude of the mode difference equals the real Euclidean magnitude of the coordinate difference, via additivity of `latticeToEuclidean` on the difference (`CylinderFourier.latticeToEuclidean_apply`).
- `echo_col_bound` — **(M011.k deliverable, column half.)** The far-tail **column** mass `echoColSum` is bounded by an absolute constant, uniformly in `τ ≥ 0` and the nonzero inner mode `ℓ`. Per-mode: the far-tail `∫⁻` is `≤ ofReal` of the far-tail integral of `echoColMajorantG` (`kernelE_colG_setLIntegral_le_ofReal`), `τ`-uniformly bounded by `echoColMajorantG_tail_integral_bound` (M011.j); summing over `k` via the lattice shift `j = k − ℓ`, the amplitude `|k|/|ℓ| ≤ |j| + 1` is absorbed into half the Gevrey rate, giving the finite Euclidean tail `echoLatConstD (c·λ_∞/4) s`.

## Mathematical role

Closes the column half of the packet's headline over the legacy `[2τ,∞)`
far-tail domain: the τ-uniform far-tail bound (M011.j) plus the resonant-core
/ off-resonant `k`-sum assembly gives `echo_col_bound` (M011.k), the column
counterpart to `Row`'s `echo_row_bound`. Alongside it, this module closes the
non-resonant row bound `nonres_row_bound` (`lem:P06-nonres`) for all `t ≥ 0`
by combining the large-time branch built in `GainDecay` with the small-time
branch (`nonResRow_smalltime_le`) proved here. The non-parallel window
integral bound (M005.m) is the large-`τ`, `gramDet ≥ 1` crux feeding the
dichotomy assembly downstream in `ColumnResonant`.

## Downstream users

The shell's `echo_schur_bounds` consumes `echo_col_bound` directly (combined
with `echo_row_bound` from `Row`); M006 consumes `nonres_row_bound` as `C_nr`
in `rowSum_Sch_eq = nonResRowSum + echoRowSum`. `ColumnResonant` and
`ColumnWindowSplit` consume the non-parallel window integral bound
(`resColMajorantG_window_integral_nonpar`) and the dip corollary
(`echo_col_gain_le_dip`).

## Compatibility notes

- Imports `LandauDamping.Echo.GainDecay` (hence transitively `Defs`,
  `ExponentAlgebra`, `ScalarEcho`, `ResonantCore`, `Row`, `ColumnSetup`).
- **Velocity-frequency re-typing.** As in `Echo/GainDecay.lean`, every bracket
  carries its velocity-frequency slot in `EuclideanSpace ℝ (Fin d) = WithLp 2
  (Fin d → ℝ)` rather than the source's sup-normed `PDEGeometry.X d = Fin d →
  ℝ`. Statements are verbatim modulo that re-typing. Two proof-step
  differences: `GevreyScalarInequalities.self_le_const_mul_exp_rpow` now
  resolves in `AnalysisBase.FunctionSpaces.GevreyScalarInequalities` (same
  name, imported transitively through `Echo/ExponentAlgebra.lean`); and
  `latMag_sub_eq_rmag_kvec_sub`, which the source proved by unfolding
  `PeriodicBoxIntegrationByParts.latticeFreqSq` into a coordinate sum, is now
  the statement that `latticeToEuclidean` is additive on the mode difference,
  after which both sides are the *same* norm.
- The `τ`-uniform far-tail bound `echoColMajorantG_tail_integral_bound`
  estimates the **drift** bracket `⟨k−ℓ, kt−ℓτ⟩`, which is not of the
  on-line form `⟨k, t•k⟩`, so no `FrequencyLine`/`mixedBracket_onLine_*`
  lemma applies to it; its gain factor is consumed wholesale through
  `echo_col_gain_le_dip` rather than re-estimated.
- A pre-existing harmless unused-`hd` lint sits on `echo_col_bound` and on
  `nonres_row_bound` (kept in the dependency list per the plan's
  allowed-unused convention).
- No numeric divergence from the pre-migration TestProject page was found:
  all constants (`gramDet k ℓ ≥ 1`, the `[τ,2τ]`/`[2τ,∞)` windows, the
  `echoColGainRateDip = echoColGainRate · 2^{−a/2}` rate) carry over unchanged.
- This is a **verbatim port** of
  `PDE/HarmonicAnalysis/EchoResonanceSum/WindowIntegral.lean` at TestProject
  tag `phase4-echo-split` (`fb9f5ff`): statements verbatim modulo the
  velocity-frequency re-typing above.

## Deferred tasks

None. Mechanical split only — no `sorry`/`admit`/`axiom`, no statement or
proof text altered from the original monolith.
