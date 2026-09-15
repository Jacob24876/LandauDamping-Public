---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/MomentL2.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.MomentL2
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - gevrey
  - hypothesis-class
  - epsilon-limit
  - velocity-moments
---

# The class's `L²` and finiteness data, from a joint Gevrey bound

## Main definitions

- `gevreyFibreConst` — the fibre constant of the domination, `C²·K(λ, s, 2ρ+d+1)`: the squared
  Gevrey amplitude times the Gevrey-tail constant that pays for the polynomial weight `⟨k,η⟩^{2ρ}`
  *and* leaves `⟨η⟩^{−(d+1)}` over.
- `gevreyCoeffBound` — the total constant: the fibre constant times the velocity-fibre mass
  `∫⟨η⟩^{−(d+1)}dη` times the lattice tail `∑_k e^{−λ⟨k⟩^s}`.

## Main theorems

The eight lemmas from `sq_sobolevWeight_mul_norm_le` to `sobolevNormQ_le` live in the
`Limit.HasMixedGevreyDecay` namespace and are used in dot notation.

- `gevreyFibreConst_nonneg` — positivity of the fibre constant.
- `sq_sobolevWeight_mul_norm_le` — **the pointwise domination**
  `(⟨k,η⟩^ρ‖a(k,η)‖)² ≤ gevreyFibreConst·e^{−λ⟨k⟩^s}·⟨η⟩^{−(d+1)}`.
- `integrable_sobolevFibre_sq` — **the `UnregClass.hL2` shape**: every weighted
  moment fibre is in `L²`, at every Sobolev order `ρ ≥ 0`.
- `fibreSq_le` — the fibre `L²` mass obeys the lattice-Gevrey majorant.
- `summable_fibreSq` — the fibre masses are summable over the lattice.
- `tsum_fibreSq_le` — the total fibre mass is at most `gevreyCoeffBound`.
- `weightedCoeffSq_eq` — the weighted coefficient square is `ENNReal.ofReal` of
  the summed fibre masses.
- `weightedCoeffSq_ne_top` — **the `UnregClass.hfin` shape**.
- `sobolevNormQ_le` — **the `UnregClass.hbound` shape at one multi-index**.
- `sum_sobolevNormQ_le_of_gevreyDecay` — the summed form over an arbitrary `Finset` of
  multi-indices, with a common Gevrey amplitude.
- `xlowNorm_le_of_gevreyDecay` — `UnregClass.hbound`'s exact shape, when the bound is available at
  every retained multi-index.
- `EpsilonLimitSetup.integrable_limitMomentRep_fibre_sq` — the `hL2` datum at the `ε`-limit family.
- `EpsilonLimitSetup.weightedCoeffSq_limitMomentRep_ne_top` — the `hfin` datum at the `ε`-limit
  family.
- `EpsilonLimitSetup.sum_sobolevNormQ_limitMomentRep_le` — the size bound at the `ε`-limit family,
  **on the budgeted moment range**.

## Mathematical role

`MATH-R9-limit-class-membership` records one half of the `H^k_m` blueprint's "free corollary"
prediction as correct: the *size* half of `Limit.UnregClass` — fibrewise weighted `L²`
integrability, finiteness of the weighted coefficient square, and the numerical Sobolev bound —
follows from a pointwise joint Gevrey bound by domination alone, because an exponential beats every
polynomial. This module is that domination, done once and generically over
`Limit.HasMixedGevreyDecay`, and therefore at *every* Sobolev order `ρ ≥ 0` simultaneously.

The mechanism is one inequality:

    ⟨k,η⟩^{2ρ}·e^{−2λ⟨k,η⟩^s}  ≤  K(λ,s,2ρ+d+1)·⟨η⟩^{−(d+1)}·e^{−λ⟨k⟩^s} ,

with the first factor integrable in `η` (`Limit.integrable_jbr_rpow_neg`, threshold `d < d+1`) and
the second summable in `k` (`Limit.summable_exp_neg_mul_latticeBracket_rpow`). One Gevrey-tail
constant (`Limit.exp_neg_mul_rpow_le_rpow_neg`, spent once) pays for the whole polynomial weight
and still leaves both convergence factors. No `L²` and no measurability hypothesis enters beyond
the fibre continuity `HasMixedGevreyDecay` already carries.

Because every order is free, the side condition `Limit.s3Admissible` that the regularized route
needs (`Limit.s3RegX_mid_of_gevrey_fin`) does not reappear downstream.

## What this does not give

`S3RegX` — hence `UnregClass.hS3`/`hS3mid` — is not among the outputs and cannot be: its first
conjunct is `ContDiff ℝ ∞` of the weighted fibre, which is regularity, not size. See
`HkmClass/S3Limit.lean`.

## Interval and regime

Every Sobolev order `ρ ≥ 0`, every lattice mode, every velocity frequency; the Gevrey rate `λ > 0`
and order `s > 0` are the class's own, with no upper restriction on `s`. The `ε`-limit
instantiations are at one horizon time `t ∈ [0, T]` and on the **budgeted** moment range
`|β| + q ≤ ⌊P.m⌋` with `d < 2q`, not on the full retained range.

## Downstream users

`HkmClass/S3Limit.lean` (which needs the `L²` data at the two orders `q₀ + d + 1` and
`p_mid + d + 1`) and `HkmClass/LimitData.lean`.

## Compatibility notes

- `EpsilonLimitSetup.sum_sobolevNormQ_limitMomentRep_le` is deliberately **not** stated as
  `Limit.xmidNorm ≤ M`: the sup trace that produces the `ε` limit costs `q > d/2` velocity moments,
  so the limit is controlled on a moment range shorter than the one `xmidNorm` sums over, and the
  constant is explicit rather than the class parameter `M`. Both divergences are on the theorem's
  own docstring and on `MATH-R9-limit-class-membership`.
- Everything in the `HasMixedGevreyDecay` namespace here mentions no Landau-damping object beyond
  that class itself and is a promotion candidate together with it; registered under
  `PROM-R9-gevrey-domination`.

## Deferred tasks

- `PROM-R9-gevrey-domination` — promote the Gevrey-domination lemmas alongside
  `Limit.HasMixedGevreyDecay` itself.
