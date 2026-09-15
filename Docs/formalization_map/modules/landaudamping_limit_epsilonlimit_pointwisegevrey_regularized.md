---
module_path: LandauDamping/Limit/EpsilonLimit/PointwiseGevrey/Regularized.lean
import_path: LandauDamping.Limit.EpsilonLimit.PointwiseGevrey.Regularized
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
source: cleanld
tags:
  - epsilon-limit
  - sup-embedding
  - gevrey
  - pointwise-decay
---

# The Gevrey-weighted sup embedding at the regularized profiles

## Main definitions

- `gevreySupOrder` — the Sobolev order `σ − d` at which the Gevrey sup embedding is run: one Cauchy–Schwarz order `d + 1` below the order `σ + 1` at which `RegClass` holds Gevrey `L²` control.
- `gevreySupConst` — the amplitude `C_sup(d, ⌊m⌋, λ(t), s, σ−d)·M` of the resulting pointwise bound: the sup-embedding constant at the genuine Gevrey parameters, times the `ε`-uniform energy budget.

## Main theorems

- `gevreySupOrder_pos` — `0 < σ − d`, with room to spare: `LDParameters.hsigma` puts `σ` above `b + d + 10` and `hb` puts `b` above `6`, so `σ − d > 16`.
- `gevreySupOrder_eq_sub` — `σ − d = (σ+1) − (d+1)`, the bookkeeping identity that lines the embedding's order up with the energy's.
- `measurable_gevreyWeight` — measurability of the Gevrey weight at a fixed mode, from its smoothness.
- `EpsilonLimitSetup.integrable_gevreyFibre_sq` — the Gevrey fibre `L²` data of a regularized profile at **every** mode, from `RegClass.hfin`'s total finiteness through the counting-measure fibre bound.
- `EpsilonLimitSetup.sqrt_gevreyFibreSq_le` — each Gevrey fibre `L²` mass of a regularized profile is at most its `gevreyNormB`.
- `EpsilonLimitSetup.s3RegX_gevrey` — **the bundle no class field carries.** At the reduced order, the Gevrey-weighted zeroth fibre of a regularized profile carries the order-`⌊m⌋` Sobolev bundle.
- `gevreySupConst_nonneg` — positivity companion of the amplitude.
- `EpsilonLimitSetup.gevreyWeight_mul_norm_regZeroMoment_le` — **the estimate.** `⟨k,η⟩^{σ−d}·e^{λ(t)⟨k,η⟩^s}·‖â₀^ε(t,k,η)‖ ≤ C_sup·M`, at every `t ∈ [0,T]`, every `ε > 0`, every `k` and every `η`; the right-hand side does not mention `ε`.
- `EpsilonLimitSetup.norm_regZeroMoment_gevrey_le` — the same with the polynomial factor discarded against `1`: `‖â₀^ε(t,k,η)‖ ≤ gevreySupConst d P t M · e^{−λ(t)⟨k,η⟩^s}`.

## Mathematical role

This module runs `FieldTrace.fiber_sup_le_moment_sum_on` at the **genuine Gevrey parameters**
`(μ, p, r) = (λ(t), P.s, σ − d)`. The landed use of that embedding in this subtree
(`EpsilonLimitSetup.norm_regZeroMoment_le`, `Limit/EpsilonLimit/PointwiseShear.lean`) is at
`μ = p = 0`, where the weight `⟨k,η⟩^{q₀}` appears on both sides and cancels, so dividing it out
leaves a **flat** sup — `zeroMomentSupConst d P q₀ M`, a constant that takes no `k` and no `η`
argument and therefore carries no decay in either slot. That gap is precisely what the deferral
`MATH-R8-limitCoeffRep-pointwise-decay` recorded, and running the same embedding at the project's
own Gevrey weight is what closes it.

**Why the Sobolev order drops by `d + 1`.** `RegClass` carries Gevrey control at order `σ + 1` and
nowhere else: `hfin`'s second conjunct (finiteness of `weightedCoeffSq Ψ_{σ+1,λ(t),s}`) and `hener`
(the `ε`-uniform energy budget `∑_{|α| ≤ ⌊m⌋} gevreyNormB ≤ M`). Both are `L²` statements. The `S3`
bundle that the embedding consumes also wants each weighted moment fibre in **`L¹`**
(`FieldTrace.s3RegX_weightMul_of_fibre_bounds`), and `L²` does not give `L¹` on `ℝ^d`. The gap is
paid by Cauchy–Schwarz against `⟨k,η⟩^{-(d+1)}`, square-integrable exactly because `d < d + 1`
(`Limit.integrable_mixedBracket_rpow_neg`). So the embedding runs one full order below the energy's
own, at `gevreySupOrder d P = σ − d`, which is still positive by a wide margin. Nothing downstream
needs the surviving polynomial factor `⟨k,η⟩^{-(σ-d)}`; it is discarded against `1` to leave the
exponential, which is what the reconstruction consumes.

## Downstream users

- `Limit/EpsilonLimit/PointwiseGevrey.lean` — passes both forms of the bound to the `ε → 0` limit,
  where the `ε`-independence of the right-hand side is the whole point.

## Compatibility notes
**The five order-descent lemmas moved out.** `Limit.sobolevGevreyWeight_sub_eq`,
`Limit.memLp_mixedBracket_rpow_neg_succ`, `Limit.integrable_gevreyFibre_sq_sub`,
`Limit.integrable_gevreyFibre_sub` and `Limit.sqrt_integral_gevreyFibre_sub_le` were stated here
and are now in `Limit/RegLicence/S3Fibre.lean`, unchanged, so that the class layer — which needs
the same Cauchy–Schwarz order for `RegClass.hS3`/`hS3mid` — can reach them. This module imports
them.


**The estimate is at the *regularized* profiles, not at the limit, deliberately.** That is where
the class data (`RegClass.hfin`, `hener`, `hareg`, `hmeasfib`, `RegProfileSolution.hvel`) live. The
limit inherits the bound by pointwise convergence, so no a.e.-class transfer is involved anywhere —
see the `Limit/EpsilonLimit/PointwiseGevrey.lean` page.

**`hmu : 0 ≤ mu` is supplied from `lam_pos`, and `hp1 : p ≤ 1` from `P.hs`/`P.hsstar`.** Both are
genuine hypotheses of `fiber_sup_le_moment_sum_on`; the second is the only place the Gevrey exponent
is constrained from above, and `P.s < P.sstar ≤ 1` supplies it with room.

**No `alignment:` rows.** `lem:P11-sup` is aligned on `Base/GevreySymbol/MomentSup.lean`'s page and
this module instantiates it; the parameter choice `(λ(t), P.s, σ − d)` and the order drop are
translation decisions of this repository, with no counterpart in `cleanLD.tex`, which works with
data smooth and decaying enough that no Sobolev bundle is ever stated.

## Deferred tasks

None. `MATH-R8-limitCoeffRep-pointwise-decay`, the deferral this module was written to close, is
closed at `Limit/EpsilonLimit/PointwiseGevrey.lean`, where the bound reaches the limiting
representative.
