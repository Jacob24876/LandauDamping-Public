---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/MomentGevrey.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.MomentGevrey
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - sobolev-embedding
  - velocity-moments
  - epsilon-limit
  - gevrey
---

# The joint Gevrey decay of every retained limiting moment

## Main definitions

- `gevreyMomentSupConst` — the amplitude `C_sup(d, q, λ(t), s, σ−d)·M` of the Gevrey pointwise
  bound at a retained moment. `Limit.gevreySupConst` is the case `q = ⌊P.m⌋`; the trace order is a
  parameter here because the moment budget `|β| + q ≤ ⌊P.m⌋` forces `q` down as `|β|` grows.

## Main theorems

- `gevreyMomentSupConst_nonneg` — the amplitude is nonnegative when `M` is.
- `EpsilonLimitSetup.s3RegX_gevrey_moment` — the Gevrey-weighted `S3` bundle of the `β`-th fibre of
  a regularized profile, built from `RegClass.hfin`'s Gevrey conjunct through the shifted family.
- `EpsilonLimitSetup.gevreyWeight_mul_norm_regMoment_le` — the Gevrey-weighted sup bound at a
  retained moment, uniformly in the regularization scale.
- `EpsilonLimitSetup.norm_regMoment_gevrey_le` — the same with the polynomial factor discarded:
  `‖â^ε_β(t,k,η)‖ ≤ C·e^{−λ(t)⟨k,η⟩^s}`, uniformly in `ε`.
- `EpsilonLimitSetup.gevreyWeight_mul_norm_limitMomentRep_le` — the weighted bound at the limiting
  `β`-th moment.
- `EpsilonLimitSetup.norm_limitMomentRep_gevrey_le` — **the joint Gevrey decay of every retained
  limiting moment.**
- `EpsilonLimitSetup.hasMixedGevreyDecay_limitMomentRep` — every retained limiting moment is a
  member of `Limit.HasMixedGevreyDecay` at `(λ(t), P.s)`.

## Mathematical role

`Limit/EpsilonLimit/PointwiseGevrey.lean` runs the Sobolev sup embedding at the genuine Gevrey
parameters `(μ, p, r) = (λ(t), s, σ − d)` and lands the joint decay of `limitCoeffRep` — but only
at the **zeroth** moment, because `FieldTrace.fiber_sup_le_moment_sum_on` bounds a family's zeroth
member.

`HkmClass/Shift.lean` removes that restriction, and this module spends it: the `β`-shifted family
`γ ↦ a (β + γ)` is again a velocity-moment family of order `q` with zeroth member `a β`, so the
*same* embedding at the *same* Gevrey parameters gives the same decay at every retained `β`, at the
single arithmetic price `|β| + q ≤ ⌊P.m⌋` with `d < 2q`. Its `S3` slot is built, not assumed, by
`s3RegX_gevrey_moment` — `FieldTrace.s3RegX_weightMul_of_fibre_bounds` at the shifted family, whose
`L¹`/`L²` inputs are `RegClass.hfin`'s Gevrey conjunct read one Cauchy–Schwarz order `d + 1` down
(`Limit/RegLicence/S3Fibre.lean`).

Nothing on the right-hand side mentions `ε`, so the bound passes to the pointwise limit unchanged,
by the one-line mechanism of `EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le`: a bound holding at
every `ε` at a fixed `(k, η)` holds at the limit at that `(k, η)`.

This is the half of `MATH-R9-limit-class-membership`'s "free corollary" assessment that is correct.
The register's objection — that a decay bound supplies `η`-decay where the naming identity needs
`η`-regularity — is about item (i), which had to be proved separately (`HkmClass/Naming.lean`). It
does not apply to the class's *size* data, which is what this module feeds.

## Interval and regime

Every horizon time `t ∈ [0, T]`, every scale `ε > 0`, every lattice mode, every velocity frequency,
at every retained multi-index `β` with `|β| + q ≤ ⌊P.m⌋` and `d < 2q`. The embedding order is the
reduced `gevreySupOrder d P = σ − d`, one Cauchy–Schwarz order `d + 1` below the order `σ + 1` at
which `RegClass` holds Gevrey `L²` control; the Gevrey rate is `λ(t)` at the exponent
`P.s ∈ (1/3, 1)`, never the analytic endpoint `s = 1`.

## Downstream users

`HkmClass/MomentL2.lean`, which turns the decay into the class's `L²`, finiteness and size data;
`HkmClass/S3Limit.lean` and `HkmClass/LimitData.lean` through it.

## Compatibility notes

- The trace order `q` is a parameter of `gevreyMomentSupConst`, unlike `Limit.gevreySupConst`,
  which pins it at `⌊P.m⌋`. The two agree at `β = 0`, `q = ⌊P.m⌋`.
- Every statement is Landau-damping-specific (it is about `EpsilonLimitSetup`), so nothing here is
  a promotion candidate; the general machinery it uses is already registered under
  `PROM-R9-shifted-moment-family` and `PROM-R8-s3fibre`.
