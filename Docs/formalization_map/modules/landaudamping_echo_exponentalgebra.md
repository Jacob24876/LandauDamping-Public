---
module_path: LandauDamping/Echo/ExponentAlgebra.lean
import_path: LandauDamping.Echo.ExponentAlgebra
namespace: LandauDamping.Echo
dependency_layer: HarmonicAnalysis
status: production
source: p06pre-b-echo-resonance-sum
alignment:
  - label: eq:threshold
    declaration: echo_threshold_nonpos
    status: proved
  - label: lem:pre-b-poly-conv
    declaration: exp_neg_latMag_rpow_le
    status: proved
tags:
  - echo-resonance
  - gevrey
  - lattice-tail
  - rpow
  - landau-damping
---

# Exponent algebra and Gevrey adapters (M002–M004)

Second submodule in the `LandauDamping/Echo/` chain (imports `Defs`). Pins the
exponent/threshold algebra behind the `s > 1/3` regularity range (M002), then
the Gevrey scalar-integral adapters (M003, import-form gap A) and the
exponential lattice-tail adapters (M004, import-form gap B) that the rest of
the packet consumes, plus the non-resonant weighted lattice-tail helpers
(M003).

## Main definitions

- `echoConstD` — **Region-D constant `C_D`** — the finite value `∫_{[0,∞)} u · exp(-β·u^s) du`.
- `echoConstM` — **Region-M constant `C_M`** — the finite value `∫_ℝ exp(-β·|w|^s) dw`.
- `colPolyExpConst` — **(M011.i.b) general-degree Region-D constant `C_D(n)`** — `∫_{[0,∞)} uⁿ·exp(-β·uˢ) du`.
- `latMag` — Euclidean magnitude `|m| = √(∑ⱼ mⱼ²)` of a lattice mode, a named abbreviation of `CylinderFourier.latticeNorm`.
- `echoLatConst1` — **`S1_s(β)`** — the 1-D exponential lattice tail constant.
- `echoLatConstD` — **`S_s(β)`** — the d-D (Euclidean) exponential lattice tail constant.
- `latMagWeightedTail` — **`Sw_s(β)`** — the `|m|`-weighted d-D lattice tail constant `∑'_{m:ℤ^d} |m|·e^{-β|m|ˢ}`.

## Main theorems

- `echo_sub_pos` — **(i)** positivity of the base gap: `0 < s − a`.
- `echo_sub_lt_one` — **(i)** upper bound `s − a < 1`.
- `echoAlpha_mul_sub` — bookkeeping cancellation `α · (s − a) = 1`.
- `one_lt_echoAlpha` — **(i)** the poly-conversion exponent exceeds `1`: `1 < α`.
- `echo_threshold_nonpos` — **(ii) M002 threshold**: the regularity threshold `(1−s)·α − 2 ≤ 0`, i.e. `s ≥ (1+2a)/3` (strict under `a < (3s−1)/2`).
- `echo_kappa_rpow_le_one` — **(ii)** the `κ`-power carrying the threshold is `≤ 1` for `κ ≥ 1`.
- `echo_rpow_id_exponent` — **(iii)** `rpow` identity `(1 + a − s)·α = α − 1`.
- `rpow_shift_cancel` — **(iii)** `rpow` cancellation `t^{β−1}·(n t)^{1−β} = n^{1−β}` for `t, n > 0`.
- `integrableOn_Ioi_rpow_mul_exp_neg_rpow` — **base Gevrey integral adapter (M003).** For `β > 0`, `0 < s`, `σ > -1`, `u ↦ u^σ · exp(-β·u^s)` is integrable on `(0, ∞)` (change of variables `v = u^s` reducing to the Mathlib Gamma-type integral).
- `integrableOn_Ici_id_mul_exp_neg_rpow` — **(i)** Region-D integrand `u ↦ u · exp(-β·u^s)` is integrable on `[0,∞)`.
- `integrableOn_Ioi_exp_neg_rpow_abs` — **(ii, `Ioi` half)** Region-M integrand `w ↦ exp(-β·|w|^s)` is integrable on `(0,∞)`.
- `integrable_exp_neg_rpow_abs` — **(ii)** Region-M integrand is integrable on `ℝ`, via the measure-preserving reflection `w ↦ -w`.
- `echoConstD_nonneg` — the Region-D constant is nonnegative.
- `echoConstM_nonneg` — the Region-M constant is nonnegative.
- `integrableOn_Ici_pow_mul_exp_neg_rpow` — **(M011.i.a)** general-degree Region-D integrand `u ↦ uⁿ·exp(-β·uˢ)` is integrable on `[0,∞)`.
- `colPolyExpConst_nonneg` — the general-degree Region-D constant is nonnegative.
- `integral_Ici_pow_mul_exp_neg_rpow_le` — **(M011.i.b)** the half-line Gevrey monomial integral is bounded by `colPolyExpConst n β s`.
- `integrable_sub_pow_mul_exp_neg_scaled_rpow` — **(M011.i scaled/shifted variant)** `t ↦ (t − t₀)ⁿ·exp(-β·(a·|t − t₀|)ˢ)` is integrable over `ℝ`.
- `resCol_drift_scaling` — **(M005.q) drift scaling/integrability helper.** The half-line drift integral `∫_{[0,∞)} u·exp(-β·(K·u)ˢ) du` scales like `K⁻²`, `≤ echoConstD β s / K²` for `K ≥ 1`.
- `resCol_gain_scaling` — **(M005.r2) gain scaling/integrability helper.** The half-line window integral `∫_{[0,∞)} exp(-β·(K·u)ˢ) du` scales like `K⁻¹`, `≤ echoConstM β s / (2K)` for `K ≥ 1`.
- `latMag_nonneg` — `latMag` is nonnegative.
- `sq_latMag` — `latMag m ^ 2 = ∑ⱼ mⱼ²`.
- `latticeBracket_eq` — the lattice bracket in the `√(1 + |m|²)` form.
- `exp_neg_latMag_rpow_le` — **comparison bound (M004 GAP-B core).** For `β > 0`, `0 < s ≤ 1`, any `q > 0`, the Gevrey exponential lattice profile is dominated by a constant multiple of the polynomial bracket tail `⟨m⟩^(-(2q))`.
- `summable_exp_neg_latMag_rpow` — d-D exponential lattice tail is summable (`S_s(β) < ∞`), by comparison to the polynomial tail at `q = d/2 + 1`.
- `summable_exp_neg_int_rpow` — 1-D exponential lattice tail is summable (`S1_s(β) < ∞`), by transfer along `(Fin 1 → ℤ) ≃ ℤ`.
- `echoLatConst1_nonneg` — the 1-D exponential lattice tail constant is nonnegative.
- `echoLatConstD_nonneg` — the d-D exponential lattice tail constant is nonnegative.
- `echoLatConst1_le_of_le` — monotonicity in the rate (1-D): a larger rate gives a smaller sum.
- `echoLatConstD_le_of_le` — monotonicity in the rate (d-D): a larger rate gives a smaller sum.
- `id_mul_exp_neg_rpow_le` — **(M003, scalar sup 2a).** For `β > 0`, `0 < s`, there is a finite `C ≥ 0` with `x·e^{-β xˢ} ≤ C` for every `x ≥ 0`.
- `pow_mul_exp_neg_rpow_bounded` — **(M003, scalar sup 2b).** For `P ≥ 0`, `q > 0`, `γ > 0`, there is a finite `C ≥ 0` with `y^P·e^{-γ y^q} ≤ C` for every `y ≥ 1`.
- `rmag_kvec_eq_latMag` — **(M003, lattice bridge).** `rmag (kvec k) = latMag k.val`.
- `latMag_eq_rmag` — **(M003, lattice bridge).** `latMag m = rmag (latticeToEuclidean m)`.
- `latMag_add_le` — **(M003, lattice triangle).** `latMag (a + b) ≤ latMag a + latMag b`.
- `summable_latMag_mul_exp_neg_latMag_rpow` — **weighted lattice Gevrey tail (M003).** `m ↦ |m|·e^{-β|m|ˢ}` is summable over `ℤ^d`.
- `latMagWeightedTail_nonneg` — the `|m|`-weighted lattice tail constant is nonnegative.
- `summable_weighted_latMag_shift` — **`ℓ`-shifted weighted lattice tail (M003).** `k ↦ |k|·e^{-β|k−ℓ|ˢ}` is summable over the nonzero modes, for each fixed `ℓ`.
- `weighted_latMag_shift_tsum_le` — **`ℓ`-shifted weighted tail: finite (ℓ-dependent) majorant (M003).** `∑'_{k:Lat d} |k|·e^{-β|k−ℓ|ˢ} ≤ Sw_s(β) + |ℓ|·S_s(β)`.

## Mathematical role

Supplies the exponent/threshold algebra `(1−s)α − 2 ≤ 0` (the `s > 1/3`
threshold, M002) and the Gevrey scalar-integral / exponential lattice-tail
adapters (M003, M004) that let the analytic heart (M006–M011) work with
finite, explicit constants rather than pointwise-sup bounds alone.

## Downstream users

`ScalarEcho`, `ResonantCore`, `Row`, `ColumnSetup`, `GainDecay`,
`WindowIntegral`, `ColumnResonant`, `ColumnWindowSplit`, and the shell all
consume the exponent algebra and lattice-tail constants defined here.

## Compatibility notes

Imports `Mathlib`, `AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket`,
`AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.LatticeSum`,
`AnalysisBase.FunctionSpaces.GevreyScalarInequalities`, `LandauDamping.Echo.Defs`.
The source's Euclidean lattice magnitude was `latMag m = √(latticeFreqSq m)`
with `PeriodicBoxIntegrationByParts.latticeFreqSq m = ∑ⱼ (mⱼ : ℝ)²`;
`AnalysisBase` carries the identical real number as
`CylinderFourier.latticeNorm m = ‖latticeToEuclidean m‖`. Following
`Echo/Defs.lean`'s treatment of `rmag`, `latMag` is kept as a *named
abbreviation* of `CylinderFourier.latticeNorm`, so every downstream statement
reads exactly as in the source while the whole norm API is inherited.
Lemma-name map: `PeriodicBoxIntegrationByParts.latticeFreqSq m` →
`CylinderFourier.latticeNorm m ^ 2`; `TrilinearShiftConvolution.latticeBracket`
→ `CylinderFourier.latticeBracket`;
`TrilinearShiftConvolution.summable_bracket_neg_rpow_lattice` →
`CylinderFourier.summable_latticeBracket_rpow_neg`;
`GevreyScalarInequalities.self_le_const_mul_exp_rpow` → same name, in
`AnalysisBase.FunctionSpaces.GevreyScalarInequalities`.

**Deliberate non-port.** The source's `latticeFreqSq_nonneg'` (`0 ≤
latticeFreqSq m`) is not carried over: its only role was discharging a side
condition of `Real.sq_sqrt` in `sq_latMag`, which against
`CylinderFourier.latticeNorm` is `latticeNorm_sq` directly, making the helper
dead. Declaration parity with the source file is not a goal of this
migration; an honest reuse index is.

The M003 Gevrey integral adapters and M004 exponential lattice-tail adapters
are kept **local** to this module (not promoted into
`GevreyScalarInequalities.lean` / a lattice-sum file) to avoid a broad
rebuild; promotion is optional future cleanup.

This is a **verbatim port** of
`PDE/HarmonicAnalysis/EchoResonanceSum/ExponentAlgebra.lean` at TestProject
tag `phase4-echo-split` (`fb9f5ff`): statements verbatim modulo the
lattice-magnitude re-typing above; proofs verbatim except where the
`latticeNorm` norm API discharges a coordinate computation.

## Deferred tasks

None. Mechanical split only — no `sorry`/`admit`/`axiom`, no statement or
proof text altered from the original monolith (aside from the deliberate
non-port of the dead `latticeFreqSq_nonneg'` helper noted above).
