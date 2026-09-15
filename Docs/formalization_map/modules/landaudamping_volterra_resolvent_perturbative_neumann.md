---
module_path: LandauDamping/Volterra/Resolvent/Perturbative/Neumann.lean
import_path: LandauDamping.Volterra.Resolvent.Perturbative.Neumann
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: production
source: p10a-resolvent-perturbative
alignment:
  - label: eq:P10a-conv-bound
    declaration: norm_convPow_le
    status: proved
    divergence: the source's convolution powers are indexed from `n = 1`; here `convPow K n` is
      the source's `K^{*(n+1)}`, so the bound reads `beta^{n+1} t^n/n! e^{-alpha t}` at index `n`.
      The index shift is carried consistently through every statement of the module and changes no
      content.
  - label: eq:P10a-neumann
    declaration: neumannSum
    status: proved
    divergence: the same `0`-based re-indexing as `norm_convPow_le` -- the sum over `n : Nat` of
      `convPow K n` is the source's sum over `n >= 1` of `K^{*n}`.
  - label: eq:P10a-Rbound-raw
    declaration: norm_neumannSum_le
    status: proved
  - label: thm:P10a-existence
    declaration: neumannSum_ident
    status: proved
    divergence: Steps 1-2 only, at the abstract scalar kernel; **stronger** than the source, which
      asserts the resolvent identity for almost every nonnegative time, where this holds at every
      nonnegative time. Step 3 (the decay rate) is `resDecay_perturbativeRes` in
      `Perturbative/Kernel.lean`.
tags:
  - landau-damping
  - volterra
  - resolvent
  - neumann-series
  - promotion-candidate
---

# The majorized Neumann series for a scalar Volterra equation (P10a Layer 1)

## Main definitions
- `convPow` -- the causal convolution powers of a scalar kernel, `convPow K 0 = K` and `convPow K (n+1) = (convPow K n) * K`; the source's `K^{*(n+1)}`.
- `neumannSum` -- **`eq:P10a-neumann`**: `R(t) = sum over n of convPow K n t`.

## Main theorems
- `convPow_zero`, `convPow_succ`, `neumannSum_def` -- the unfolding lemmas.
- `measurable_convPow` -- every convolution power of a measurable kernel is measurable.
- `convPow_eq_zero_of_nonpos` -- the positive convolution powers vanish on `(-infinity,0]`.
- `integral_sub_pow_Ioc` -- the elementary `integral over (0,t] of (t-tau)^n = t^{n+1}/(n+1)`, the substitution behind the induction step.
- `norm_mul_le_of_norm_convPow_le` -- the pointwise majorant of the induction step; the two exponential factors combine to the constant `e^{-alpha t}`.
- `integral_convBoundStep` -- the majorant integral of the induction step, i.e. the source's `integral of (t-tau)^n/n! = t^{n+1}/(n+1)!` with the constants carried along.
- `norm_convPow_le` -- **`eq:P10a-conv-bound`**, the Gamma/Erlang majorant, by induction on the power.
- `summable_convBound`, `tsum_convBound` -- the scalar majorant series and its closed form `beta e^{(beta-alpha)t}`.
- `summable_norm_convPow`, `summable_convPow` -- absolute convergence at every nonnegative time, and summability at every real time (all but one term vanish for `t <= 0`).
- `measurable_neumannSum` -- the measurability clause of `ass:P10a-resolvent` at the abstract layer, as a pointwise limit of measurable partial sums.
- `norm_neumannSum_le` -- **`eq:P10a-Rbound-raw`**: `norm of R(t) <= beta e^{(beta-alpha)t}`, with **no** smallness hypothesis.
- `lintegral_enorm_convPow_mul_le` -- the `ENNReal` side condition of `MeasureTheory.integral_tsum`, term by term.
- `causalConv_neumannSum_eq` -- the term-by-term reindexing `R * K = sum over n of K^{*(n+2)}`.
- `neumannSum_ident` -- **`thm:P10a-existence` Steps 1-2**: `R = K + R * K`, at every nonnegative time and using no smallness.

## Mathematical role
This is the whole existence half of `thm:P10a-existence`, stated for a **scalar** kernel
`K : R -> C` obeying a pure exponential majorant `norm of K t <= beta e^{-alpha t}` on
`[0,infinity)`. Nothing in the module mentions a frequency, a lattice, a potential or an
equilibrium: the layer is one complex-valued function of one real variable and two real constants
`(beta, alpha)`. The P10 kernel enters exactly once, downstream, by instantiating
`beta := kappa |k|^{-1}` and `alpha := nu |k|` (`Perturbative/Kernel.lean`).

The design is deliberate and load-bearing: it is what makes the majorant computation reusable and
what makes the eventual promotion textual. It also isolates where smallness is spent -- nowhere in
this file. `norm_neumannSum_le` holds for every `beta, alpha`; whether the right-hand side decays
is the sign question `beta < alpha`, settled downstream by `eq:P10a-star`.

## Downstream users
`Perturbative/Kernel.lean` (`measurable_perturbativeRes`, `resIdent_perturbativeRes`,
`resDecay_perturbativeRes`) and, through the abstract uniqueness core,
`Perturbative/Uniqueness.lean`.

## Compatibility notes
The single analytically delicate step is `causalConv_neumannSum_eq`, which pulls the sum out of the
causal integral by `MeasureTheory.integral_tsum`; its `ENNReal` side condition is
`eq:P10a-conv-bound` integrated and then summed, which is the Lean content of the source's
"licensed by the uniform convergence just established".

**No bridge to the Gaussian tree.** Nothing here imports `Volterra.ModelKernelBound`,
`Volterra.eps0`, `rhoNeumann` or `volterraSolution_unique` (`rem:P10a-no-bridge`): those solve a
Volterra equation at a Gaussian-type kernel bound, provably incompatible with the exponential
decay used here. In particular this module's `neumannSum` and
`Volterra/DensityDecayTransfer/NeumannSeries.lean`'s `rhoNeumann` are **different objects at
different kernels** and neither specializes to the other.

## Deferred tasks
Promotion to `AnalysisBase`, in the same cross-repo unit as `PROM-P10-scalars` and
`PROM-P10-causalconv` (because `convPow` is defined on top of `causalConv` and inherits whichever
spelling that batch's merge picks): `_formalization/deferrals.yaml#PROM-P10a-neumann`.
