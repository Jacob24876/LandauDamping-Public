---
module_path: LandauDamping/Echo/ColumnResonant.lean
import_path: LandauDamping.Echo.ColumnResonant
namespace: LandauDamping.Echo
dependency_layer: HarmonicAnalysis
status: production
source: p06pre-b-echo-resonance-sum
alignment:
  - label: lem:pre-b-echo-col (11a)
    declaration: col_amplitude_comparability
    status: proved
  - label: lem:pre-b-echo-col (11b deliverable)
    declaration: col_scalar_echo_bound
    status: proved
tags:
  - echo-resonance
  - gevrey
  - resonant-column
  - drift-geometry
  - rpow
  - landau-damping
---

# The corrected resonant column over `[τ,2τ]` (item 11)

Ninth submodule (in dependency order) of the ten-way split of the former
single-file `PDE/HarmonicAnalysis/EchoResonanceSum.lean` (9,020 lines, 261
declarations; **mechanical move only**, no statement or proof text altered).
The corrected packet's column deliverable targets the **`[τ,2τ]`** window
mass `resColSum`, obtained by transposing the row's scalar-echo Steps 1–4 to
`∫_τ^{2τ} dt` (summed index `k`, window speed `|k|`, `κ := |ℓ|`). This module
proves the transposed amplitude comparability, the column scalar integrand
and constants, and the assembled `col_scalar_echo_bound`, the column
analogue of `ScalarEcho.scalar_echo_bound`.

## Main definitions

- `RegionNcol` — column echo-near region: drift length `t − τ ≤ nτ/(2σ)` (fixed source time `τ`).
- `RegionMcol` — column echo-main region: drift length `t − τ > nτ/(2σ)`.
- `echoColScalarG` — the column scalar echo integrand, a function of the OUTPUT time `t` over the window `[τ,2τ]` (transpose of `echoScalarG`): amplitude `A` (constant, instantiated by the `t`-independent floor `A₀`), drift `t − τ`, coordinate decay, and gain `exp((λ(t) − λ(τ))·Aˢ)`.
- `echoColE0Const` — column diagonal (`n = 0`) constant `(100/99)·(4√d)²·echoConstD(c·λ_∞/d) s`, for the resonant column window.
- `echoColRegionNConst` — column region-N constant `(100/99)·(1/8)·(4√d)²·echoRegionNC1²`.
- `echoColRegionMConst` — column region-M constant, with column `c₂ = (a·δ/4)·(100/101)·(99/200)ˢ·(2(√2)^{a+1})⁻¹`.
- `echoColScalarConst` — the column mode-uniform scalar echo constant `C_⋆^col = C_E0 + C_N + C_M`.

## Main theorems

- `col_amplitude_comparability` — **(11a)**: on the resonant core (some `t ∈ [τ,2τ]` with `|kt − ℓτ| < (1/100)|ℓ|τ`), the transposed amplitude comparability `(99/200)|ℓ| ≤ |k| ≤ (101/100)|ℓ|`.
- `col_exists_coord_ge_of_resonant` — **(11a helper)**: on the resonant core there is a coordinate of the SUMMED index `k` with `|ℓ|/(4√d) ≤ |kⱼ|`, hence `σ := |k_{j⋆}| ≥ |ℓ|/(4√d)` (transpose of `exists_coord_ge_of_resonant`).
- `sigma_inv_sq_col` — `σ^{-2} ≤ (4√d)²·κ^{-2}` from the looser column coordinate bound `σ ≥ κ/(4√d)`.
- `measurableSet_RegionNcol` — measurability of the column echo-near region `RegionNcol`.
- `measurableSet_RegionMcol` — measurability of the column echo-main region `RegionMcol`.
- `echoColScalarG_nonneg` — nonnegativity of the column scalar echo integrand on `t ≥ τ`.
- `continuous_echoColScalarG` — continuity of the column scalar echo integrand in the output time `t`.
- `integrableOn_echoColScalarG` — integrability of the column scalar echo integrand on `[τ,2τ]`.
- `col_echo_X_lower_bound` — **(11b core)**: transpose of `echo_X_lower_bound`; the gain exponent `X = (λ(τ)−λ(t))·Aˢ`, with `A ≥ (99/200)κτ` and the timegap denominator bound `⟨τ⟩ᵃ⟨t⟩ ≤ (√2τ)ᵃ·(2√2τ)`, is bounded below by `CONST·(σw)·κ^{s−1}·τ^{s−1−a}`.
- `echoColE0Const_nonneg` — the column diagonal constant is nonnegative.
- `echoColRegionNConst_nonneg` — the column Region-N constant is nonnegative.
- `echoColRegionMConst_nonneg` — the column Region-M constant is nonnegative.
- `echoColScalarConst_nonneg` — the assembled column scalar echo constant is nonnegative.
- `echo_col_bound_E0` — **(11b, E0 case)**: column diagonal scalar bound (`kj = ℓj`, transpose of `echo_bound_E0`): drop gain, cap amplitude, shift/scale the drift integral over `[τ,2τ]→[0,στ]`, enlarge to `[0,∞)`, apply `σ⁻² ≤ (4√d)²κ⁻²`.
- `echo_col_bound_regionN` — **(11b, N case)**: column echo-near scalar bound on `[τ,2τ]` (transpose of `echo_bound_regionN`): reverse-triangle drift lower bound, drift-integral cap by `L²/2`, `(nτ)²` absorption, `σ⁻² ≤ (4√d)²κ⁻²`.
- `echo_col_bound_regionM` — **(11b, M case)**: column echo-main scalar bound on `[τ,2τ]` (transpose of `echo_bound_regionM`), keeping the gain: uses `col_echo_X_lower_bound`'s `X`-lower bound, a poly-conversion, and `σ⁻² ≤ (4√d)²κ⁻²`.
- `col_scalar_echo_bound` — **(11b deliverable)**: the assembled column scalar echo bound (transpose of `scalar_echo_bound`); the window `[τ,2τ]` splits at the `RegionNcol`/`RegionMcol` boundary and the `E0`/`N`/`M` cases assemble into `C_⋆^col·κ^{(1−s)α−2}·e^{−(cλ_∞/4d)nˢ}`.

## Mathematical role

The genuinely new content of the corrected packet: the load-bearing fact
absent on the legacy `[2τ,∞)` far tail is the two-sided amplitude
comparability `|k| ≍ |ℓ|` on the resonant core (`col_amplitude_comparability`),
which forces the summed-mode coordinate `σ = |k_{j⋆}| ≍ κ = |ℓ|` and cancels
the `τ`-powers through the same `echo_rpow_id_exponent` identity used by the
row development. `col_scalar_echo_bound` is the column analogue of
`ScalarEcho.scalar_echo_bound`, transposed to the `[τ,2τ]` window.

## Downstream users

`ColumnWindowSplit` (`col_echo_core_le`, `col_echo_regionO_le`,
`res_col_bound_large`/`res_col_bound`, and the corrected headline
`echo_schur_bounds_resonant`) is the sole consumer of this module's
scalar bound and comparability geometry.

## Compatibility notes

As in `Echo/WindowIntegral.lean`, brackets carry the velocity-frequency slot
in `EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)` rather than the source's
sup-normed `PDEGeometry.X d = Fin d → ℝ`. This module needed **no** proof-step
change beyond that re-typing: it works entirely through the `rmag`/`latMag`
API established upstream and never reads a coordinate. Every bracket it
estimates is the drift bracket `⟨k−ℓ, kt−ℓτ⟩`, which is not of the on-line
form `⟨k, t•k⟩`, so no `FrequencyLine` lemma applies here.

This is a **verbatim port** of
`PDE/HarmonicAnalysis/EchoResonanceSum/ColumnResonant.lean` at TestProject
tag `phase4-echo-split` (`fb9f5ff`): statements verbatim modulo the
velocity-frequency re-typing above.

## Deferred tasks

None. Mechanical split only — no `sorry`/`admit`/`axiom`, no statement or
proof text altered from the original monolith.
