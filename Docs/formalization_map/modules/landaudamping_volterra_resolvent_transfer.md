---
module_path: LandauDamping/Volterra/Resolvent/Transfer.lean
import_path: LandauDamping.Volterra.Resolvent.Transfer
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: production
source: p10-density-volterra-reduction
alignment:
  - label: ass:P10-resolvent
    declaration: ResDecay
    status: proved
    divergence: clause (i) only, the decay bound `eq:P10-Rbound-verbatim`. Clause (ii), the
      resolvent identity, is `Volterra.Resolvent.ResIdent` in `Reduction.lean`. The source's
      `C_R` in `(0,infinity)` is not carried as a hypothesis — `ResDecay.const_nonneg` derives
      `0 <= C_R` from the predicate itself.
  - label: eq:P10-C0
    declaration: C0
    status: proved
  - label: def:P10-M
    declaration: transportedKernel
    status: proved
  - label: lem:P10-kernel-major
    declaration: transportedKernel_le
    status: proved
tags:
  - landau-damping
  - volterra
  - resolvent
  - kernel-majorization
  - harmonic-analysis
---

# The resolvent hypothesis and the kernel majorization (P10 Layer B.3)

## Main definitions
- `ResDecay` -- **`ass:P10-resolvent`(i)**: `norm of R(t,k) <= C_R |k|^{-1} e^{-gamma |k| t}` for `t >= 0` and **nonzero** `k`.
- `C0` -- **`eq:P10-C0`**: `C_0 = C_R e^{Lambda_*} C_1 C_2` with `Lambda_* = Lambda(lambda-bar, gamma/2, s)`, `C_1 = P(sigma, gamma/4)`, `C_2 = P(b, gamma/8)`.
- `transportedKernel` -- **`def:P10-M` / `eq:P10-M`**: the weight-transported kernel `<t>^b A(t) / (<tau>^b A(tau)) times norm of R(t-tau,k)`.

## Main theorems
- `ResDecay.const_nonneg` -- `ResDecay` forces `0 <= C_R`, so the source's positivity of `C_R` never has to be carried.
- `C0_def`, `transportedKernel_def` -- the two unfolding lemmas.
- `C0_nonneg`, `transportedKernel_nonneg` -- the two positivity lemmas.
- `transportedKernel_le` -- **`lem:P10-kernel-major` / `eq:P10-major`**: the transported kernel is bounded by `C_0 |k|^{-1} e^{-(gamma/8)|k|(t-tau)}`, a **pure convolution kernel** — a function of `t - tau` alone.

## Mathematical role
The hinge of the packet. Once `eq:P10-major` is available, the weighted resolvent operator is
dominated by an unweighted causal convolution, and the `L^2` estimate is Young's inequality rather
than anything specific to the equation.

Where each hypothesis is spent (`rem:P10-ledger`): `s < 1` **once**, inside
`gevrey_poly_budget_le`'s Gevrey step, and sharply -- at `s = 1` the bound is conditional on
`lambda-bar <= gamma/2` and otherwise false uniformly in `T` (`rem:P10-s-sharp`); `k` nonzero
through `CylinderFourier.one_le_latticeNorm`, to get `t - tau <= |k|(t-tau)`, and the statement is
**false** on `R^d` (`rem:P10-Rd`, where the row supremum is of size `|k|^{-2}`, unbounded as
`|k| -> 0`); `lambda` nonincreasing only inside `streamSymbolA_ratio_le`; `sigma >= 0`, `b >= 0`,
`gamma > 0` in the budget split.

The constant `C0` depends only on `(C_R, gamma, s, sigma, b, lambda(0))`: **not** on `k`, `t`,
`tau`, `T`, `epsilon` or `d`, and on `lambda` only through the single number `lambda(0)`. That is
read off the definition and is the property `rem:P10-Tfree` says the bootstrap consumes.

## Downstream users
`Volterra.Resolvent.wAbsTrunc_resConv_le` and `Cres` (`Bound.lean`); `ResDecay` is a hypothesis of
every Layer-C statement and of `Volterra.Resolvent.nonvacuity` (`Witness.lean`).

## Compatibility notes
This cannot be routed through the landed Gaussian-kernel chain. `Volterra.K0maj_control` has the
same *shape* for the `ModelKernelBound` kernel, but `ModelKernelBound K C* a* delta` forces
`K 0 k = 0` while `ass:P10-resolvent`(i) permits -- and the witness `eq:P10-witness` requires --
`R(0,k)` nonzero; and the two decays are incomparable in `t` (Gaussian wins at large `t`,
exponential at small `t`). The existing tree's kernel is `K_VP` / `K0maj`, i.e. the linear
Volterra kernel `def:P10-Kern`, the thing the resolvent *inverts*, not the resolvent.

Two hypotheses of the source are stronger than the proof needs and are kept as stated
(`rem:P10-b-sigma-general`): the proof uses `b >= 0` where the first pass says `b > 0`, and works
for every real `b`, `sigma` with `C_2 = 1` resp. `C_1 = 1`.

## Deferred tasks
None here. The scalar suprema this file consumes are the promotion batch
`_formalization/deferrals.yaml#PROM-P10-scalars`; this module is one of its three consumers and is
named in that entry's evidence.
