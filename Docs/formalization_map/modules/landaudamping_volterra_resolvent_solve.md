---
module_path: LandauDamping/Volterra/Resolvent/Solve.lean
import_path: LandauDamping.Volterra.Resolvent.Solve
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: production
source: p10-density-volterra-reduction
alignment:
  - label: lem:P10-resolvent-solve
    declaration: resolvent_solve
    status: proved
    divergence: the three a.e. statements and the four `L^1` hypotheses are spelled over the open
      interval `(0,T)` rather than the source's half-open `(0,T]`; the two restricted Lebesgue
      measures are equal, so this is a spelling choice inherited from `CausalAlgebra.lean` and not
      a restriction. `T > 0` is retained as a documented but unused hypothesis — for `T <= 0` the
      interval is empty and the conclusion is vacuous.
tags:
  - landau-damping
  - volterra
  - resolvent
  - convolution
  - harmonic-analysis
---

# The resolvent solve (P10 Layer A.2)

## Main definitions
None.

## Main theorems
- `Ioc_subset_Ioo_of_mem` -- for `t` in `(0,T)` the causal domain `(0,t]` sits inside `(0,T)`, which is what lets an a.e. hypothesis on the interval be substituted under the causal integral.
- `resolvent_solve` -- **`lem:P10-resolvent-solve` / `eq:P10-A-solve`**: from the resolvent identity `R = K + R * K` and the Volterra equation `u = H + K * u`, both a.e. on `(0,T)` and all four functions in `L^1((0,T))`, conclude `u = H + R * H` a.e. on `(0,T)`.

## Mathematical role
The entire content of `prop:P10-volterra`, with the frequency variable stripped away. Three steps:
convolve the Volterra equation by `R` in the data slot; use associativity and the resolvent
identity in the form `R * K = R - K` to rewrite `R * (K * u)`; cancel `R * u` to obtain
`eq:P10-A-key`, `K * u = R * H`, and substitute.

**What it does not use** (`rem:P10-notused`) is the point: no uniqueness theorem, no Gronwall
inequality, no Laplace transform, no complex analysis, no continuity, no decay hypothesis on `R`,
no positivity. The textbook route -- "`H + R * H` solves the same equation and solutions are
unique" -- would need a uniqueness theorem; this route needs none.

Where the `L^1` hypotheses are genuinely spent: the two additivity splits (`integral_add`,
`integral_sub` -- a Bochner integral is additive only over integrable summands, and otherwise
silently returns a junk `0`) and Mathlib's associativity side conditions inside
`causalConv_assoc`. The cancellation itself is free in Lean because `causalConv ... t` is always a
complex number; in `[0,infinity]` it would be invalid, which is `it:ennreal` and why the source
insists on `L^1` here rather than working with a nonnegative functional.

## Downstream users
`Volterra.Resolvent.volterra_solve` (`Reduction.lean`) applies it at each nonzero mode after
transporting the hypotheses from `(0,T]` to `(0,T)`.

## Compatibility notes
Deliberately **not** routed through the landed `Volterra.volterraSolution_unique` /
`Volterra.eq_rhoNeumann_of_solves`. Those need `Volterra.ModelKernelBound`, the smallness
`Volterra.eps0 < 1` and per-mode profile finiteness -- three hypotheses this lemma does not have
-- and they cannot be instantiated at a resolvent at all: `ModelKernelBound K C* a* delta` reads
`norm of K t k <= C* delta t exp(-a* |k|^2 t^2)`, whose right side vanishes at `t = 0`, so it
forces `K 0 k = 0`, while `ass:P10-resolvent`(i) permits -- and the witness `eq:P10-witness`
requires -- `R(0,k) = |k|^{-1}` nonzero.

One trick worth naming: both a.e. substitutions replace a function in the **data** slot of the
causal integral, never in the kernel slot, which is evaluated at the reflected point `t - tau`.
`causalConv_comm` -- which holds pointwise with no integrability -- moves the resolvent identity
into the data slot, so the reflection never has to be argued about.

## Deferred tasks
None. The promotion question for its dependency is `PROM-P10-causalconv`, recorded on
`CausalAlgebra.lean`'s page.
