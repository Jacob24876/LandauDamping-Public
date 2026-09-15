---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalStream.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalStream
namespace: LandauDamping
dependency_layer: Kinetic
status: production
source: p15-epsilon-limit-scattering
alignment:
  - label: prop:P15-scattering
    declaration: GlobalEquationFamily.summable_weighted_globalTrace_sq
    status: partial
    divergence: "One hypothesis field of `prop:P15-scattering`'s bundle -- the fixed-time `l^2_k`
      finiteness of `A rho-hat(t)`, i.e. `Limit.ScatteringData.hstream` -- proved at the global
      coefficient carrier, not the proposition itself. The three regularity inputs about the
      regularized family are hypotheses here and are discharged by
      `Limit.exists_globalEquationFamily_of_residual`'s own conjuncts at the call site; the
      constant is the carrier's class constant, where the source names no constant at all."
tags:
  - landau-damping
  - r11
  - epsilon-limit
  - scattering
  - global-carrier
  - gevrey
---

# `LandauDamping/Limit/EpsilonLimit/GlobalStream.lean`

R11 **Part B, items B1–B5**: the `l^2_k` summability of the weighted density trace at the global
coefficient carrier — `Limit.ScatteringData.hstream` and `hstreamMeas`, which
`MATH-R10-global-scatteringdata` records as the single binding obstruction to constructing a
`Limit.ScatteringData` at this project's own solution.

## Main definitions

There are none; this module is estimates only.

## Main theorems

- `tsum_weighted_trace_sq_le_of_globalData` — **item B1**: for every finite mode set `F`,
  `sum_{k in F} (Psi_{sigma,lam(t),s}(k,tk) ||a_0(k,tk)||)^2 <= (C_sup . E)^2`, from the
  velocity-moment `L^2` energy `E` at weight order `sigma+1` and radius `lam(t)`.
- `summable_of_finset_sum_ofReal_le` — nonnegative terms with uniformly bounded finite partial
  sums are summable; the real-valued shape item B4 needs.
- `continuous_sobolevGevreyWeight_onLine` — the weight read on the kinetic line is continuous in
  time; the same computation as `Volterra.Resolvent.continuous_streamSymbolA`, at the spelling
  `hstreamMeas` is stated in.
- `tsum_weighted_trace_sq_le_reg` — **item B2**: B1 at the regularized family of an
  `Limit.EpsilonLimitSetup`, with the energy supplied by the carrier's own `Limit.RegClass.hener`.
- `GlobalEquationFamily.tsum_weighted_trace_sq_le` — **item B3**: the same finite-subsum bound at
  the `eps -> 0` limit, termwise.
- `GlobalEquationFamily.summable_weighted_trace_sq` — the passage from uniformly bounded finite
  partial sums to `Summable`.
- `GlobalEquationFamily.summable_weighted_globalTrace_sq` — **item B4**, the deliverable:
  `Limit.ScatteringData.hstream` at the global carrier.
- `GlobalEquationFamily.measurable_globalTrace` — the global density trace is measurable in time,
  at every mode: three measurable pieces, `(0,inf)` by differentiability, `(-inf,0)` because the
  carrier vanishes, and the single point `0`.
- `GlobalEquationFamily.measurable_streamDensityNorm` — **item B5**:
  `Limit.ScatteringData.hstreamMeas` at the global carrier.

## Mathematical role

### Why the pointwise Gevrey route is wrong and this one is right

`hstream` asks for summability of `(Psi_{sigma,lam(t),s}(k,tk) ||rho-hat(t,k)||)^2`. At radius
exactly `lam(t)` the weight `e^{lam(t)<k,tk>^s}` cancels the `eps`-limit's own Gevrey decay
`e^{-lam(t)<k,tk>^s}` (`Limit.EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le`), and what is left
is the bare polynomial `<k,tk>^{sigma}`, which is not in `l^2(Z^d)`. The sharper weighted form
(`Limit.EpsilonLimitSetup.gevreyWeight_mul_norm_limitMomentRep_le`) still leaves a polynomial
and is not summable either. **The deficit is polynomial, and it is
spurious**: `FieldTrace.tsum_fiber_sup_le` delivers the `l^2_k` bound on the weighted fibre
**supremum** at the same weight order on both sides, from the velocity-moment `L^2` energy, and
the value at `eta = tk` is under that supremum. No polynomial is lost.

### Why the finite-subsum shape

Finite sums commute with limits, so the transfer from the regularized family to the `eps -> 0`
limit is termwise (`Limit.EpsilonLimitSetup.regZeroMoment_tendsto_limitCoeffRep` plus
`tendsto_finset_sum` and `le_of_tendsto`) and needs no Fatou machinery at all. `Summable` then
follows from uniformly bounded partial sums of nonnegative terms.

### What makes item B2 free

Of the four inputs `FieldTrace.tsum_fiber_sup_le` needs, only the energy has to be `eps`-uniform,
and that is `Limit.RegClass.hener` at the carrier's own class constant — bound before `eps` by
construction of `Limit.EpsilonLimitSetup`. The other two, the Gevrey-weighted `S3RegX` and the
Gevrey-weighted fibrewise `L^2`, are qualitative and are produced at each scale separately from
the **window** Gevrey envelope at a radius `lwin > lam(0) >= lam(t)`, through R11 Part A's
`Limit.S3RegX_gevrey_of_gevBound_abstract` and `Limit.integrable_weighted_sq_of_gevBound`. That
strict radius surplus is exactly what Part A's abstraction was built to spend, and it is why this
item needs no new estimate.

## Interval and regime

Every `d`; the forward half-line `0 <= t` (below it the carrier vanishes and every statement is
trivial); the truncated velocity-moment range `multiIndexLeDeg d q` with `d < 2q` and
`q <= floor P.m`. No `eps` survives into any conclusion.

## Downstream users

R11 Part B's `Limit.ScatteringData` bundle at the global carrier, and
`Limit.GlobalEquationFamily.globalDuhamelIncrement`, whose `hs` hypothesis is item B4 verbatim.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The `ENNReal` bridge `Limit.tsum_eq_toReal_tsum_ofReal` that item B5 needs was **already
  landed**, in `Limit/GlobalData/Integrability.lean`; this module imports it rather than restating
  it. (R11 rediscovered it the way `run_acceleration.md` section 2 predicts -- the build rejected
  the duplicate name, not a reading of the map.)
