---
module_path: LandauDamping/Base/FieldTrace/FiberSobolev/HeatConv.lean
import_path: LandauDamping.Base.FieldTrace.FiberSobolev.HeatConv
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
status: production
source: p11-density-source-easy-terms
alignment:
  - label: lem:P11-field-bound-flat
    declaration: norm_Jeps_le
    status: partial
    divergence: the mode-wise bound only. The source's `lem:P11-field-bound-flat` also carries a
      W^{N,infinity} field-bound form, the literal replacement for P00's lem:P00-field-bound, and
      that half is cross-packet rather than P11 Lean - P00 and P04 live in a sibling repository
      and must be re-issued by the human gate, which is MATH-P11-repair-intake. What is landed
      here is the mode-wise Cauchy-Schwarz bound, which is what items 26 to 28 consume.
  - label: lem:P00A-continuous-fibers
    source: p00a-field-trace-infra
    declaration: continuous_convHeat
    status: partial
    divergence: continuity of the convolution factor only, and continuity only - not the
      C-infinity smoothness that the pre-repair chain proved through contDiff_convKernel. The
      repaired fibre is still smooth in truth; against an L2 datum the proof would need a
      Gaussian-domination kernel class and a parallel convolution calculus, which the P11
      slice-3 gate priced and declined because nothing consumes smoothness. The packet-facing
      statement, on the fibre itself rather than on the convolution factor, is
      FiberBounds.densityTrace_wellDefined, which this lemma proves.
tags:
  - landau-damping
  - p11
  - field-trace
  - heat-kernel
  - cauchy-schwarz
  - density-trace
  - epsilon-regularizer
  - promotion-candidate
---

# The repaired fibre `Θ_ε ∗ L²` — P11 item 25

Everything the repaired `Jeps` needs, and nothing more. After the P11 slice-3 repair the fibre is

    Ĵ^♭_ε h_k(η) = Π_ε(k) · ∫ Θ_ε(η − ξ) ĥ_k(ξ) dξ,

whose inner factor is the bare coefficient `ĥ_k`, for which `MixedCoeffL2` supplies **only** `L²`.
So every fact about the fibre is paid for out of `Θ_ε ∈ L²` and `ĥ_k ∈ L²` — Cauchy–Schwarz and
nothing else.

## Main theorems

- `integral_norm_sq_eq_eLpNorm_sq` — `∫‖f‖² = (‖f‖_{L²})²` over an arbitrary measure, through the
  `L²` inner product on the `Lp` representative. Measure-generic restatement of
  `Wq2Aggregate.integral_norm_sq_eq_eLpNorm_toReal_sq`, which is stated on `X n`.
- `eLpNorm_two_toReal_eq_sqrt` — the same, as a square root; the shape the fibre bound consumes.
- `memLp_gaussian_rate` — a centred Gaussian of arbitrary positive rate is `L²`. Real-valued
  companion of `SymbolBound.memLp_gaussianC`, which is stated only at the rate `ε²`.
- `memLp_thetaepsHeatC` — **`Θ_ε ∈ L²`**, the fact the whole module rests on.
- `memLp_thetaepsHeatC_shift` — the shifted kernel `ξ ↦ Θ_ε(η − ξ)` is `L²`, by
  translation-and-reflection invariance of `volume`.
- `eLpNorm_thetaepsHeatC_shift_toReal` — **the exact constant**: `‖Θ_ε(η − ·)‖_{L²} = (8πε²)^{-n/4}`,
  independently of `η`. P11 item 5's `sqrt_integral_thetaepsHeat_sq` after the shift.
- `integrable_thetaepsHeat_mul_fiber` — Hölder `L²·L² ⊆ L¹`: the integrand of the repaired `Jeps`
  is integrable. **This is the single fact the pre-repair chain got from `Seps_integrable` and no
  longer can**, and it is what `Wq2Aggregate.Jeps_sub`'s integral split runs on.
- `norm_Jeps_le` — **`lem:P11-field-bound-flat` / `eq:P11-field-flat`, P11 item 25.**
  `‖Ĵ^♭_ε h_k(η)‖ ≤ Π_ε(k)·(8πε²)^{-n/4}·‖ĥ_k‖_{L²}`, uniformly in `η`. Cauchy–Schwarz in `ξ`, with
  **no Sobolev embedding and no `S3Reg` bundle**.
- `normSq_sub_ge_half` — the locally uniform Gaussian dominator, in its only nontrivial line: if
  `‖η − η₀‖ ≤ 1` then `‖η − ξ‖² ≥ ‖η₀ − ξ‖²/2 − 1`. The content is the perfect square `(u−1)² ≥ 0`.
- `continuous_convHeat` — **continuity of the `L²` convolution**, by dominated convergence with
  that dominator. This is what `densityTrace_wellDefined` now runs on.

## Why this module exists

The pre-repair fibre convolved `ϑ̂_ε` against `S_ε ĥ_k`, a Gaussian times an `L²` function and
therefore **`L¹`**. That single fact (`SymbolBound.Seps_integrable`) was the input of the whole
`M008.d`/`M008.e` derivative machinery: `contDiff_convKernel` and `integrable_smul_kernel` both
take `Integrable S`, because `KernelBounded`'s dominator is `M·‖S‖`. `Seps_integrable`'s own
docstring names the obstruction — *"at `ε = 0` the fibre is `a k`, which is `L²` but need not be
`L¹`"* — and the repair is exactly that degeneration.

Restoring the derivative chain would need a strictly stronger kernel class (Gaussian domination of
**every** iterated Fréchet derivative, locally uniform in the shift) plus a parallel convolution
calculus for `L²` data, measured at 400–600 lines of general analysis. That was priced and
**declined** at the P11 slice-3 gate, because the entire `∂^α J_ε` sub-chain has no consumer once
`densityTrace_bound` is proved directly from `norm_Jeps_le`. Seven landed declarations were retired
in consequence; see the `FiberBounds`, `Wq2Aggregate`, `DensityTraceBound` and `ConvSmoothness`
pages.

## The locally uniform Gaussian dominator, once

`KernelBounded`'s uniform bound is useless against `L²` data: `M·‖a k‖` is integrable exactly when
`a k ∈ L¹`. What works is `‖η − ξ‖² ≥ ‖η₀ − ξ‖²/2 − 1` for `‖η − η₀‖ ≤ 1`, which converts the
*moving* Gaussian `Θ_ε(η − ·)` into a **fixed** Gaussian centred at `η₀`, at the cost of the
constant `e^{1/(4ε²)}` and half the rate. That fixed Gaussian is `L²`, so against `ĥ_k ∈ L²` it is
`L¹` and `continuousAt_of_dominated` applies. Continuity is local, which is why the `ContinuousAt`
form is the right one — the global `continuous_of_dominated` wants one dominator for all `η` and
there is none.

## Downstream users

`FiberBounds.densityTrace_wellDefined` (continuity, debt `D-2`),
`Wq2Aggregate.Jeps_sub` (`M013`'s integral split),
`DensityTraceBound.densityTrace_bound` (`cor:P00A-density-trace-bound`, re-proved through
`norm_Jeps_le`), and P11's items 26–30.

## Compatibility notes

- Imports `Mathlib` and `FiberSobolev/SymbolBound`, which brings `Defs`, `Plancherel` and (through
  `Defs`) `Base/GevreySymbol/HeatKernel`.
- **Stated on `EuclideanSpace`, not on `X n`.** The pullback vocabulary of slices 4–5 existed for
  the derivative calculus, which is gone; the surviving statements are convolution facts and live
  where `Jeps` and `densityTrace` do.
- **The `(2π)^n` question does not arise here.** The kernel is `thetaepsHeat`, the unit-mass one;
  `thetaepsFourier` and its `L¹` API are untouched and unused by this module. See
  `MATH-P10-Jeps-2pi`, closed on branch (a) in the same commit.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **Promotion candidate**, with a caveat. `integral_norm_sq_eq_eLpNorm_sq`,
  `eLpNorm_two_toReal_eq_sqrt`, `memLp_gaussian_rate` and `normSq_sub_ge_half` carry no
  Landau-damping content at all and belong in `AnalysisBase`; the rest names `Jeps`, `Pieps` and
  `thetaepsHeat` and does not. Joins `DEC-6`'s `FiberSobolev` promotion batch rather than opening
  a new one.
- **The `W^{N,∞}` half of `lem:P11-field-bound-flat` is cross-packet** and is `MATH-P11-repair-intake`,
  not a gap here.
