---
module_path: LandauDamping/Echo/ColumnWindowSplit.lean
import_path: LandauDamping.Echo.ColumnWindowSplit
namespace: LandauDamping.Echo
dependency_layer: HarmonicAnalysis
status: production
source: p06pre-b-echo-resonance-sum
alignment:
  - label: lem:pre-b-echo-col (11c deliverable)
    declaration: col_echo_core_le
    status: proved
  - label: lem:pre-b-echo-col (11d deliverable)
    declaration: col_echo_regionO_le
    status: proved
  - label: lem:pre-b-echo-col (column full range)
    declaration: res_col_bound
    status: proved
  - label: thm:pre-b-echo (resonant column form)
    declaration: echo_schur_bounds_resonant
    status: proved
tags:
  - echo-resonance
  - schur-test
  - resonant-kernel
  - kernel-operator
  - lintegral
  - resonant-column
  - landau-damping
---

# Column resonant core and window split (items 11c, 11d)

Tenth and last submodule (in dependency order) of the ten-way split of the
former single-file `PDE/HarmonicAnalysis/EchoResonanceSum.lean` (9,020
lines, 261 declarations; **mechanical move only**, no statement or proof
text altered). Completes the corrected `[τ,2τ]` resonant column: the
resonant core `Rescol` / off-resonant `RegionOcol` sets in `t`, the window
split, the resonant-core bound (11c), the off-resonant bound with the
first-moment `(|m|+1)` `k`-sum absorption (11d), the large-`τ` assembly
(11e), the full-range `res_col_bound`, and the corrected headline
`echo_schur_bounds_resonant` combining the row mass with the `[τ,2τ]`
column mass.

## Main definitions

- `Rescol` — column resonant core (in `t`): `|kt − ℓτ| < (1/100)|ℓ|τ`.
- `RegionOcol` — column off-resonant set (in `t`): `(1/100)|ℓ|τ ≤ |kt − ℓτ|`.

## Main theorems

- `measurableSet_Rescol` — measurability of the column resonant core `Rescol`.
- `measurableSet_RegionOcol` — measurability of the column off-resonant set `RegionOcol`.
- `col_window_split` — **(11d support)**: `[τ,2τ] = ([τ,2τ]∩Rescol) ∪ ([τ,2τ]∩RegionOcol)`.
- `col_echo_core_le` — **(11c deliverable)**: transpose of `echo_row_core_le`; for `τ ≥ 1` the `k`-sum of the core masses over `[τ,2τ]∩Rescol` is bounded by the absolute constant `2^b·C_⋆^col·d·(S₁(c·λ_∞/4d))^d`, using comparability (11a) for the `σ ≍ κ` facts and the amplitude floor `⟨k,kt⟩ ≥ (99/200)|ℓ|τ`.
- `echo_col_bound_regionO_permode` — **(11d support)**: transpose of `echo_bound_regionO_permode`; on `S ⊆ [τ,2τ]` with the off-resonant condition `(1/100)|ℓ|τ ≤ |kt−ℓτ|`, the per-mode drift integral is `≤ (C/2)·(|m|+1)·e^{−(β/2)|m|ˢ}` (`m = k−ℓ`).
- `col_echo_regionO_le` — **(11d deliverable)**: transpose of `echo_row_regionO_le`, with the first-moment `(|m|+1)` absorption of `echo_col_bound_regionO_permode`; for `τ ≥ 1` the `k`-sum of the off-resonant masses over `[τ,2τ]∩RegionOcol` is bounded by `2^b·(C/2)·Cg·echoLatConstD(c·λ_∞/4) s`.
- `res_col_bound_large` — **(11e deliverable)**: for `τ ≥ 1`, the `[τ,2τ]` window mass `resColSum` is bounded by an absolute constant, uniformly in `τ ≥ 1` and `ℓ` — window split (`col_window_split`) into resonant core (`col_echo_core_le`) plus off-resonant (`col_echo_regionO_le`), each a finite constant.
- `res_col_bound` — **(column full range)**: for all `τ ≥ 0` and `ℓ`, `resColSum` is bounded by an absolute constant, combining the landed small-`τ` branch `res_col_bound_small` (from `GainDecay`) with the large-`τ` branch `res_col_bound_large`.
- `echo_schur_bounds_resonant` — **(corrected headline `thm:pre-b-echo`, resonant column form)**: a single absolute constant `C ≥ 0` bounds both the resonant **row** mass `echoRowSum` (uniformly in `t ≥ 0`, `k`) and the resonant **column** mass `resColSum` over `[τ,2τ]` (uniformly in `τ ≥ 0`, `ℓ`) — the corrected alternative placed alongside the shell's legacy `echo_schur_bounds`.

## Mathematical role

Closes the corrected column deliverable: combining `col_echo_core_le`
(resonant core) with `col_echo_regionO_le` (off-resonant, first-moment
absorbed) gives `res_col_bound_large` (`τ ≥ 1`); joined with the small-`τ`
branch already landed in `GainDecay`, this gives `res_col_bound` for all
`τ ≥ 0`. `echo_schur_bounds_resonant` then pairs this with `Row`'s
`echo_row_bound` via `max` and `ENNReal.ofReal` monotonicity, exactly
mirroring the legacy `echo_schur_bounds` assembled in the `Echo.lean` shell.

## Downstream users

The `LandauDamping.Echo` shell holds `echo_schur_bounds` (legacy far-tail
column, from `WindowIntegral.echo_col_bound`); `echo_schur_bounds_resonant`
here is the corrected alternative, placed *alongside* it (both retained).
Intended consumer (not yet migrated): **P06** main estimate, via
`SchurTest.schur_test_l2`.

## Compatibility notes

As in `Echo/ColumnResonant.lean`, brackets carry the velocity-frequency slot
in `EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)` rather than the source's
sup-normed `PDEGeometry.X d = Fin d → ℝ`. Statements are verbatim modulo that
re-typing; the only touched proof steps are: the ascription of the drift
vector `W = kt − ℓτ` (`Fin d → ℝ` ↦ `EuclideanSpace ℝ (Fin d)`); the
amplitude-floor step `A₀ ≤ ⟨k, kt⟩` inside `col_echo_core_le`, where the
source's `sqrt_etaFreqSq_le_mixedBracket` + `rmag_modeVel` pair is replaced by
`CylinderFourier.mul_latticeNorm_le_mixedBracket_onLine` (this module's
**only** on-line bracket `⟨k, kt⟩ = mixedBracket k (t • latticeToEuclidean k)`
by `rfl`; everywhere else the estimated bracket is the drift bracket
`⟨k−ℓ, kt−ℓτ⟩`, to which no `FrequencyLine` lemma applies); and the
single-coordinate bound `|k_{j⋆}| ≤ |k|`, which the source read off the
coordinate sum under `rmag` and which now goes through `rmag_sq` plus
`Finset.single_le_sum`.

**Divergence from the docstring's own cross-reference.** The module
docstring's opening line names this file's deliverables as `res_col_bound` /
`echo_col_bound`; there is, however, no `echo_col_bound` declaration in this
file — that name belongs to `Echo/WindowIntegral.lean` (the legacy
`[2τ,∞)` far-tail column deliverable, M011.k). The actual items-11c/11d
deliverables landed in *this* file are `col_echo_core_le` (11c) and
`col_echo_regionO_le` (11d), which assemble into `res_col_bound` (the
full-range headline aligned above); the docstring's `echo_col_bound`
mention appears to be a stale cross-reference to the analogous legacy name
rather than a declaration in this module.

- Imports `Defs`, `ExponentAlgebra`, `ScalarEcho`, `ResonantCore`, `Row`,
  `ColumnSetup`, `GainDecay`, `WindowIntegral`, `ColumnResonant`, plus the
  shared base imports. Last submodule before the `LandauDamping.Echo` shell.

This is a **verbatim port** of
`PDE/HarmonicAnalysis/EchoResonanceSum/ColumnWindowSplit.lean` at TestProject
tag `phase4-echo-split` (`fb9f5ff`): statements verbatim modulo the
velocity-frequency re-typing above.

## Deferred tasks

None. Mechanical split only — no `sorry`/`admit`/`axiom`, no statement or
proof text altered from the original monolith.
