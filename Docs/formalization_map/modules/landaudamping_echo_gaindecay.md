---
module_path: LandauDamping/Echo/GainDecay.lean
import_path: LandauDamping.Echo.GainDecay
namespace: LandauDamping.Echo
dependency_layer: HarmonicAnalysis
status: production
source: p06pre-b-echo-resonance-sum
alignment:
  - label: lem:P06-nonres
    source: p06-echo-schur-kernel
    declaration: nonres_row_bound_large
    status: proved
  - label: lem:pre-b-echo-col
    declaration: res_col_bound_small
    status: proved
tags:
  - echo-resonance
  - gevrey
  - lintegral
  - gain-decay
  - landau-damping
---

# The gain τ-decay engine, part 1 (M011.h, M004.e, M005.b, M005.f)

The analytic heart: the gain `τ`-decay engine, the non-resonant small-time row
bound on `0 ≤ t ≤ 1`, and the resonant column majorants on `[τ,2τ]` (including
the gain-retaining large-`τ` branch). Split from the former single-file
`PDE/HarmonicAnalysis/EchoResonanceSum.lean` (9,020 lines, 261 declarations);
**mechanical move only** — no statement or proof text was altered.

## Main definitions

- `echoColGainRate` — the gain `τ`-decay rate `G₁ = (a·δ/4)·1/(2√2)` (a definite positive real) of the column **far tail** `t ∈ [2τ,∞)`; hard-keyed to that window through `echo_col_gain_le`.
- `resColGainRate` — the resonant *column* gain `τ`-decay rate on the bounded window `[τ,2τ]`: `G_col,nr = (a·δ/4)/(2√2)^{a+1}`, the window analog of `echoColGainRate`.
- `nonResGainRate` — the non-resonant gain `⟨t⟩`-decay rate `G_nr = a·δ/(8√2)`, kept λ-free/explicit so downstream consumers can bind it.
- `rowMajorantNR` — the per-`ℓ` **non-resonant row majorant**: `⟨t⟩^b · (‖k‖/‖ℓ‖) · (t−τ) · exp(-(c·λ_∞)·⟨k−ℓ, kt−ℓτ⟩ˢ)`, with the gain **dropped** (`≤ 1` via `gain_le_one_fallback`); uses `⟨t⟩^b` rather than the `2^b` window bound since `[0,t/2]` forbids `jbr_ratio_le_two_pow`.
- `colMajorantRes` — the per-`ℓ` **resonant column majorant** on `[τ,2τ]` (transpose of `rowMajorantNR`, integration variable `t`), gain **dropped**, using `2^b` (valid on `[τ,2τ]`). Renamed from the source's `colMajorantNR`: that suffix was inverted, since `[τ,2τ]` is the **resonant** column window, not a non-resonant one.
- `resColMajorantG` — the per-`(τ,ℓ,k)` **gain-retaining** resonant column majorant on `[τ,2τ]`, as a function of the output time `t`: identical to `colMajorantRes` except the antitone gain factor `exp((λ(t)−λ(τ))·⟨k,kt⟩ˢ)` is kept verbatim rather than dropped. Needed because `colMajorantRes`'s `∫_{[τ,2τ]}` is `τ`-unbounded for large `τ`.

## Main theorems

- `jbr_le_sqrt_two_mul` — `⟨t⟩ = √(1 + t²) ≤ √2·t` for `t ≥ 1` (since `1 + t² ≤ 2t²`).
- `echoColGainRate_pos` — `echoColGainRate` is positive.
- `echo_col_gain_le` — **`lemma_009` gain `τ`-decay engine (M011.h, load-bearing).** On the column far tail `2τ ≤ t` with `t ≥ 1`, the antitone gain `exp((λ(t)−λ(τ))·⟨k,kt⟩ˢ)` is bounded by the explicit `τ`-decaying majorant `exp(−G₁·tˢ/⟨τ⟩^a)`. Routes through `AnalysisBase`'s on-line separation bound `CylinderFourier.mul_latticeNorm_le_mixedBracket_onLine : t·|k| ≤ ⟨k,kt⟩`, which replaces the source's two-step `sqrt_etaFreqSq_le_mixedBracket`/`rmag_modeVel` argument.
- `resColGainRate_pos` — `resColGainRate` is positive.
- `resCol_gain_le` — **`lemma_003` gain `τ`-decay engine on the resonant window `[τ,2τ]`.** The complementary-window analog of `echo_col_gain_le`: on `τ ≤ t ≤ 2τ` with `t ≥ 1`, the gain is bounded by `exp(−G·(t−τ)·τ^{s−a−1})`. Feeds the near-dip region of M005.i.
- `resCol_gain_le_ksretain` — **`|k|ˢ`-retaining variant of `resCol_gain_le` (M005.p).** Identical window gain engine, but does not drop the `|k|ˢ` factor: bounds `⟨k,kt⟩ ≥ |kt| = t·|k|` instead of `≥ t`, giving `exp(−G·(t−τ)·|k|ˢ·τ^{s−a−1})`. Kept alongside `resCol_gain_le` because the near-parallel large-`|k|` dip family (M005.r) needs the retained `|k|ˢ`.
- `nonResGainRate_pos` — `nonResGainRate` is positive.
- `nonres_gain_le` — **step-2 scalar gain → `⟨t⟩`-decay conversion (non-resonant window, `t ≥ 1`).** On `0 ≤ τ ≤ t/2`, the gain exponent `(λ(t)−λ(τ))·A` is bounded above by `−G_nr·⟨t⟩^{−a}·A` for any `A ≥ 0`.
- `nonResRow_integrand_le` — **(M004.b) non-resonant per-`(t,k,ℓ)` integral domination (`t ≥ 1`).** On the non-resonant `τ`-window `[0, t/2]`, the per-fiber `lintegral` of the concrete kernel is bounded by `ofReal` of `(t/2)·` a `τ`-independent real dominator, assembled from the amplitude ratio, the `λ_∞`-floored drift decay, and the `nonres_gain_le` gain conversion.
- `nonres_scalarTK_bound` — **step-4 scalar `(t,k)`-taming (M004.c, non-resonant row, `t ≥ 1`).** The `τ`-integrated scalar prefactor `(t/2)·⟨t⟩^b·|k|·t·exp(−G_nr·⟨t⟩^{−a}·⟨k,kt⟩ˢ)` is bounded by an absolute constant `C ≥ 0`, uniformly over `t ≥ 1` and `k`, via a two-half decay split (`id_mul_exp_neg_rpow_le` tames `|k|`, `pow_mul_exp_neg_rpow_bounded` tames the `⟨t⟩`-power).
- `exp_neg_latMag_shift_tsum_le` — **`k`-shifted unweighted lattice tail (M004.d helper).** For each fixed `k`, the shifted Gevrey lattice tail `∑'_{ℓ:Lat d} e^{−β|k−ℓ|ˢ}` is bounded uniformly in `k` by the full Euclidean lattice constant `echoLatConstD β s`.
- `nonres_row_bound_large` — **non-resonant row bound, large-time branch `t ≥ 1` (M004.d, `lemma_001` half).** `nonResRowSum P s c t k` is bounded by an absolute constant `C`, uniformly in `t ≥ 1` and `k`; assembles `nonResRow_integrand_le`, `nonres_scalarTK_bound`, and `exp_neg_latMag_shift_tsum_le`.
- `k_le_of_resonant_nonres` — **`lemma_007` analogue on the non-resonant window `[0,t/2]`.** If the resonant set meets `[0,t/2]` (some `τ` with `|kt−ℓτ| < (1/100)|k|t`), then `|k| ≤ (100/99)|ℓ|`.
- `rowMajorantNR_nonneg` — the non-resonant row majorant is nonnegative where `τ ≤ t`.
- `continuous_rowMajorantNR` — the non-resonant row majorant is continuous in `τ`.
- `Sch_le_rowMajorantNR` — **(non-resonant pointwise domination.)** For `0 ≤ τ ≤ t`, `Sch ≤ rowMajorantNR`; the velocity slot is kept (unlike M004.b).
- `kernelE_setLIntegral_le_ofReal_NR` — **(∫⁻ bridge, non-resonant.)** On a measurable `S ⊆ [0,t/2]`, `∫⁻ ofReal(Sch) ≤ ofReal(∫ rowMajorantNR)`.
- `colMajorantRes_nonneg` — the resonant column majorant is nonnegative where `τ ≤ t`.
- `continuous_colMajorantRes` — the resonant column majorant is continuous in the output time `t`.
- `Sch_le_colMajorantRes` — **(resonant pointwise domination, column.)** For `0 ≤ τ ≤ t ≤ 2τ`, `Sch ≤ colMajorantRes`, via `⟨t⟩^b/⟨τ⟩^b ≤ 2^b` (`jbr_ratio_le_two_pow`), amplitude ratio, `λ_∞`-floor, and gain `≤ 1`.
- `kernelE_setLIntegral_le_ofReal_col` — **(∫⁻ bridge, resonant column.)** On a measurable `S ⊆ [τ,2τ]`, `∫⁻ ofReal(Sch) ≤ ofReal(∫ colMajorantRes)`; mirror of `kernelE_setLIntegral_le_ofReal_NR` with `t` and `τ` swapped.
- `resColMajorantG_nonneg` — the gain-retaining resonant column majorant is nonnegative where `τ ≤ t`.
- `continuous_resColMajorantG` — the gain-retaining resonant column majorant is continuous in the output time `t`.
- `Sch_le_resColMajorantG` — **(gain-retaining resonant pointwise domination, column.)** For `0 ≤ τ ≤ t ≤ 2τ`, `Sch ≤ resColMajorantG`; identical route to `Sch_le_colMajorantRes` except the common gain factor is kept on both sides rather than dropped.
- `kernelE_setLIntegral_le_ofReal_colG` — **(∫⁻ bridge, resonant column, gain-retaining.)** On a measurable `S ⊆ [τ,2τ]`, `∫⁻ ofReal(Sch) ≤ ofReal(∫ resColMajorantG)`.
- `res_col_bound_small` — **resonant column bound, small-`τ` branch `0 ≤ τ ≤ 1` (M005.c, `lemma_003` half).** `resColSum P s c τ ℓ` is bounded by the absolute constant `2^b · colWeightedTailConst (c·λ_∞) s`, uniformly in `τ ∈ [0,1]` and `ℓ`. The easy column branch: window length and drift are both `≤ 1`, so no velocity geometry is needed; summing over `k` via `colWeightedTail_le` (M005.a) collapses to the `ℓ`-uniform constant.

## Mathematical role

Carries the gain-decay engine (M011.h) that converts the antitone Gevrey gain
into an explicit `τ`-power decay on the column far tail, together with the
parallel complementary-window infrastructure — majorants and `∫⁻` bridges for
the non-resonant row window `[0,t/2]` and the resonant column window
`[τ,2τ]`, both with and without the gain retained — that `WindowIntegral`
assembles into the small-time / small-`τ` and large-`τ` deliverables. This
module is infrastructure rather than a single packet-deliverable: its three
`∃ C, ...` bound theorems (`nonres_row_bound_large`, `res_col_bound_small`,
alongside the load-bearing pointwise engine `echo_col_gain_le`) are the
clearest self-contained results; the majorant families exist to be consumed
downstream.

## Downstream users

`WindowIntegral` (the non-parallel window integral bound, the τ-uniform
far-tail integral bound, and the column deliverable all build on the
gain-retaining column majorant `resColMajorantG`, the non-resonant row
majorant `rowMajorantNR`, and the resonant column majorant `colMajorantRes`),
and ultimately `nonres_row_bound` / `echo_col_bound`.

## Compatibility notes

- Imports `LandauDamping.Echo.ColumnSetup` (hence transitively `Defs`,
  `ExponentAlgebra`, `ScalarEcho`, `ResonantCore`, `Row`).
- **Velocity-frequency re-typing.** As in `Echo/Row.lean` and
  `Echo/ColumnSetup.lean`, every bracket here carries its velocity-frequency
  slot in `EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)` rather than the
  source's sup-normed `PDEGeometry.X d = Fin d → ℝ`. Statements are verbatim
  modulo that re-typing. Lemma-name map: `sqrt_etaFreqSq_le_mixedBracket` +
  `rmag_modeVel` → `mul_latticeNorm_le_mixedBracket_onLine`;
  `sqrt_latticeFreqSq_le_mixedBracket` →
  `CylinderFourier.latticeNorm_le_mixedBracket`; `mixedFreqSq`/`etaFreqSq`/
  `latticeFreqSq` unfolding → `CylinderFourier.mixedBracket_sq`.
- **`FrequencyLine` reuse.** The **gain** bracket `mixedBracket k.val (modeVel t k)`
  *is* `AnalysisBase`'s on-line bracket `B(t,k) = mixedBracket k (t • latticeToEuclidean k)`
  (by `rfl`), so `CylinderFourier.mul_latticeNorm_le_mixedBracket_onLine :
  t·|k| ≤ B(t,k)` replaces the source's two-step separation-bound argument at
  all four velocity-slot lower bounds here (`echo_col_gain_le`,
  `resCol_gain_le`, `resCol_gain_le_ksretain`, `nonres_scalarTK_bound`); it
  holds for every real `t`, so the sign hypothesis on `t` is no longer needed
  at those steps. Every *other* bracket in this module is the **drift**
  bracket `⟨k−ℓ, kt−ℓτ⟩`, which is not of the on-line form.
- **Naming debt repaid on the way in.** The source's `colMajorantNR` family
  (`colMajorantNR`, `colMajorantNR_nonneg`, `continuous_colMajorantNR`,
  `Sch_le_colMajorantNR`) majorizes the `t`-window `[τ,2τ]`, which is the
  **resonant** column window, not a non-resonant one — the `NR` suffix was
  inverted in the source. Renamed here to `colMajorantRes`,
  `colMajorantRes_nonneg`, `continuous_colMajorantRes`,
  `Sch_le_colMajorantRes`. The row family (`rowMajorantNR`,
  `nonres_row_bound*`) keeps its name, since its window `[0,t/2]` genuinely is
  non-resonant. This is a Lean-side naming fix, not a divergence from the
  paper: no constant or hypothesis changed.
- No numeric divergence from the pre-migration TestProject page was found:
  `echoColGainRate`, `resColGainRate`, and `nonResGainRate` carry the same
  constants (`(a·δ/4)·1/(2√2)`, `(a·δ/4)/(2√2)^{a+1}`, `a·δ/(8√2)`) and the
  `100/99` amplitude-comparability ratio in `k_le_of_resonant_nonres` is
  unchanged.
- This is a **verbatim port** of
  `PDE/HarmonicAnalysis/EchoResonanceSum/GainDecay.lean` at TestProject tag
  `phase4-echo-split` (`fb9f5ff`): statements verbatim modulo the
  velocity-frequency re-typing and the `…NR → …Res` rename above.

- **`echo_col_gain_le` carries no `alignment:` row.** Previously tagged `M011.h`. It bounds the
  Gevrey-radius gain factor `exp((λ(t) − λ(τ))⟨k, kt⟩^s)` along the column window — a step inside
  the proof of `lem:pre-b-echo-col`, with no labelled counterpart in the packet. Dropped rather
  than relabelled.

## Deferred tasks

None. Mechanical split only — no `sorry`/`admit`/`axiom`, no statement or
proof text altered from the original monolith (aside from the deliberate
`colMajorantNR → colMajorantRes` naming-debt rename noted above).
