---
module_path: LandauDamping/Echo.lean
import_path: LandauDamping.Echo
namespace: LandauDamping.Echo
dependency_layer: HarmonicAnalysis
status: production
source: p06pre-b-echo-resonance-sum
alignment:
  - label: thm:pre-b-echo
    declaration: echo_schur_bounds
    status: proved
tags:
  - echo-resonance
  - schur-test
  - gevrey
  - landau-damping
  - mixed-l2
  - lattice-tail
  - resonant-kernel
  - kernel-operator
  - lintegral
  - counting-measure
  - rpow
  - tonelli
---

# Resonant echo Schur kernel row/column masses on `L²_t ℓ²_k` (P06pre_b) — shell

`LandauDamping/Echo.lean` is a **thin re-export shell**: it imports the last
of the ten `LandauDamping/Echo/` submodules and holds only the packet
capstone `echo_schur_bounds`. The former single file (9,020 lines, 261
declarations) was mechanically split into ten submodules **verbatim** — no
statement or proof text was altered, declarations moved in original order.
Each submodule imports the previous one (linear chain); this shell imports
the last link (`ColumnWindowSplit`) and adds the one capstone theorem.

## Module layout

In dependency order, all under `LandauDamping/Echo/`, namespace
`LandauDamping.Echo`:

| Module | decls | Role |
|---|---:|---|
| [`Echo/Defs.lean`](landaudamping_echo_defs.md) | 45 | Wiring layer + drift geometry (M001, M005): kernel `Sch`, masses `echoRowSum`/`echoColSum`, region predicates, amplitude comparability |
| [`Echo/ExponentAlgebra.lean`](landaudamping_echo_exponentalgebra.md) | 46 | Exponent algebra + Gevrey integral/lattice-tail adapters (M002–M004) |
| [`Echo/ScalarEcho.lean`](landaudamping_echo_scalarecho.md) | 36 | Bracket split/poly-conversion (M006) + the scalar echo bound over cases E0/RegionN/RegionM (M007) |
| [`Echo/ResonantCore.lean`](landaudamping_echo_resonantcore.md) | 9 | Resonant core `echo_core_bound` (M008) + diagonal/off-resonant regions (M009) |
| [`Echo/Row.lean`](landaudamping_echo_row.md) | 28 | Row reductions, majorant, small-time branch, `echo_row_bound` (M010) |
| [`Echo/ColumnSetup.lean`](landaudamping_echo_columnsetup.md) | 15 | Column far-tail majorant + drift lower bounds (M011.g, M011.b) + Gram-determinant geometry (M005.l) |
| [`Echo/GainDecay.lean`](landaudamping_echo_gaindecay.md) | 32 | The gain τ-decay engine (M011.h) + non-resonant small-time row and resonant `[τ,2τ]` column majorants |
| [`Echo/WindowIntegral.lean`](landaudamping_echo_windowintegral.md) | 13 | Non-parallel window integral (M005.m), τ-uniform far-tail bound (M011.j), column deliverable `echo_col_bound` (M011.k) |
| [`Echo/ColumnResonant.lean`](landaudamping_echo_columnresonant.md) | 24 | The corrected resonant column over `[τ,2τ]` (item 11) |
| [`Echo/ColumnWindowSplit.lean`](landaudamping_echo_columnwindowsplit.md) | 11 | Column resonant core, off-resonant sets in `t`, window split, `res_col_bound`/`echo_col_bound` (items 11c/11d), and the second capstone `echo_schur_bounds_resonant` |
| `Echo.lean` (this shell) | 1 | Re-export + packet deliverable `echo_schur_bounds` (M011.l) |

Total: **261** declarations across the ten submodules, plus this shell's one
capstone theorem.

## Main theorems

- `echo_schur_bounds` — **(packet deliverable `thm:pre-b-echo`, `lemma_012`, M011.l.)** A single absolute constant `C ≥ 0` bounds both the resonant **row** mass `echoRowSum` (uniformly in `t ≥ 0` and the mode `k`) and the far-tail **column** mass `echoColSum` (uniformly in `τ ≥ 0` and the inner mode `ℓ`). Existential conjunction mirroring `schur_test_l2`: obtain `C_row` from `Row.echo_row_bound` (`lemma_011`) and `C_col` from `WindowIntegral.echo_col_bound` (M011.k) — both under the identical hypothesis bundle — then take `C := max C_row C_col`; monotonicity of `ENNReal.ofReal` upgrades each per-side bound to the common `C`.

The corrected alternative headline, `echo_schur_bounds_resonant` (pairing the
same row mass with the `[τ,2τ]` column mass `resColSum`), lives in
`Echo/ColumnWindowSplit.lean` — it is placed *alongside* that module's other
deliverables, not in this shell, since it is proved entirely from
declarations already available at the end of the chain.

## Mathematical role

Supplies the two resonant-echo Schur masses that feed P06's operator Schur
test. The concrete reaction kernel `Sch` — the resonant/gain part of the
Landau-damping echo interaction — has row and column masses that are each
bounded by one absolute constant, uniformly over time and mode, precisely on
the range `s ∈ (1/3, 1]`. The `1/3` threshold enters through the exponent
algebra `(1−s)α − 2 ≤ 0` (M002, `Echo.ExponentAlgebra`), which makes the
resonant-core sum summable after the `ℤ^d` coordinate factorization
(`Echo.ResonantCore`). Combined with `SchurTest.schur_test_l2`, these masses
give the `L²_t ℓ²_k → L²_t ℓ²_k` boundedness of the echo kernel operator with
a dimension-free constant.

## Downstream users

Intended consumer (not yet migrated): **P06** main estimate. `echo_schur_bounds`
(`thm:pre-b-echo`) supplies the row/column Schur constants for
`SchurTest.schur_test_l2` (`cor:P06-operator`), yielding `cor:pre-b-schursum`
and the P06 `s > 1/3` regularity result. The Gevrey scalar-integral adapters
(`Echo.ExponentAlgebra`, M003) and exponential lattice-tail adapters (M004)
are independently reusable for other Gevrey / Landau-damping estimates; the
geometry (`Echo.Defs.amplitude_comparability`, `Echo.Defs.drift_*`) and the
coordinate bracket split (`Echo.ScalarEcho.mixedBracket_rpow_ge_coordBracket_sum`)
are reusable resonance-geometry infrastructure.

## Compatibility notes

Imports only `LandauDamping.Echo.ColumnWindowSplit` (the last submodule in
the chain), which transitively imports `Mathlib`, `LandauDamping.Base.SchurTest`,
`LandauDamping.Gevrey.Radius`, `AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket`,
`AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.LatticeSum`,
`AnalysisBase.FunctionSpaces.GevreyScalarInequalities`. None imports an
aggregator, so pulling this module into a future `LandauDamping.lean`
introduces no import cycle.

- **Option-B representation** (inherited from `SchurTest`, fixed in `Defs`).
  Consumers phrase mode data as `h : ℝ × Lat d → ℂ` with `MemLp h 2 ν`; the
  masses are `ℝ≥0∞`-valued.
- **Column domain `Set.Ici (2·τ)`** for the legacy `echo_schur_bounds` — the
  source-stated transposed window, reconciled with the resonant `τ ≥ t/2`
  condition via the near (gain) / far (drift) split (see `Defs`'s Q-D1
  guard). The corrected `echo_schur_bounds_resonant` (`ColumnWindowSplit`)
  instead targets the `[τ,2τ]` window `resColSum`.
- **Absolute (dimension-free in the constant) bound.** The row/column
  constant `C` depends on `d, s, c, b, a, delta, lamInf, lam1` but is uniform
  in `(t, k)` / `(τ, ℓ)`; the deliverable does not specialize to `d = 1`.

This is a **verbatim port** of `PDE/HarmonicAnalysis/EchoResonanceSum.lean`
at TestProject tag `phase4-echo-split` (`fb9f5ff`), re-split into
`LandauDamping/Echo/*.lean` per the module layout above: statements verbatim
modulo the velocity-frequency re-typing documented in each submodule header
(`MixedFrequencyWeights.mixedBracket` with `η : Fin d → ℝ` becomes
`CylinderFourier.mixedBracket` with `η : EuclideanSpace ℝ (Fin d)`).

## Deferred tasks

- No `sorry` / `admit` / `axiom`; no deferred infrastructure gaps, across the
  shell or any of the ten submodules.
- The M003 Gevrey integral adapters and M004 exponential lattice-tail
  adapters (`Echo.ExponentAlgebra`) are kept **local** to that module (not
  promoted into a shared Gevrey-inequalities file) to avoid a broad rebuild;
  promotion is optional future cleanup.
- Aggregator integration: not yet applicable in this repo (no
  `LandauDamping.lean` aggregator file exists yet to add the import to).
