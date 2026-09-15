---
module_path: LandauDamping/Base/GevreySymbol/MomentSupBundle.lean
import_path: LandauDamping.Base.GevreySymbol.MomentSupBundle
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - sup-embedding
  - gevrey
  - sobolev
  - moment-family
---

# The `S3` bundle of a Sobolev–Gevrey-weighted fibre, derived from moment data

## Main definitions

- `momentEnvelope` — the `β`-independent envelope `∑_{|α| ≤ q} Ψ_{r,μ,p}(k,·)·‖â^{(α)}_k‖` of the pointwise Leibniz bound, read in the sup-normed chart `X d`. Every coordinate derivative of order `≤ q` of the weighted fibre is dominated by a constant times it.

## Main theorems

- `momentEnvelope_nonneg` — unconditional: a finite sum of products of a nonnegative weight and a norm.
- `integrable_momentEnvelope` — the envelope is in `L¹(X d)`, transported from the fibre `L¹` data along the measure-preserving re-norming `xToEuclidean`.
- `integrable_momentEnvelope_sq` — the envelope's square is in `L¹(X d)`, from the fibre `L²` data through Chebyshev (`sq_sum_le_card_mul_sum_sq`), which costs only the index count.
- `s3RegX_weightMul_of_fibre_bounds` — **the deliverable.** `S3RegX q (Ψ_{r,μ,p}(k,·)·â_k)` from: the naming equations on `|α| ≤ q`, smoothness of the **bare** zeroth fibre, and `L¹` *and* `L²` control of the weighted moment fibres. No sign condition on `μ` or `r`; only `p ≤ 1`.

## Mathematical role

`FieldTrace.fiber_sup_le_moment_sum_on` (`lem:P11-sup`) takes the order-`q` Sobolev bundle
`hreg : ∀ k, S3RegX q (Ψ·â_k)` as a **hypothesis**, and every landed consumer of it supplies that
hypothesis from a class field — `RegClass.hS3` at the bare weight `Ψ_{q₀,0,0}`, or `RegClass.hS3mid`
at `Ψ_{p_mid,0,0}`. **No class field carries it at a genuine Gevrey weight** `μ = λ(t)`, `p = s`,
and that absence was the whole of the deferral `MATH-R8-limitCoeffRep-pointwise-decay`: without such
a bundle the sup embedding can only be run at `μ = p = 0`, where the weight appears on both sides
and cancels, leaving a flat sup with no decay in `k` or in `η`.

This module removes the need for a class field. The pointwise Leibniz bound
`norm_iteratedCoordDerivX_weightMul_le_on` — which needs nothing beyond `p ≤ 1`, the naming
equations and smoothness of the *bare* fibre — dominates every coordinate derivative of the weighted
fibre by one `β`-independent envelope. `S3RegX`'s three clauses then reduce to: smoothness of the
product (the weight's own smoothness times the bare fibre's), `L¹` of the envelope, and `L²` of the
envelope. So the bundle is *derivable* from fibre data that the classes already carry, or nearly
carry.

The asymmetry between the two fibre hypotheses is the module's one design consequence. `hL2` is the
same hypothesis the sup embedding itself already asks for, so it is free at every call site. `hL1`
is genuinely new: `L²` does not give `L¹` on `ℝ^d`. A consumer therefore has to buy it, and the
cheapest currency is Sobolev order — a Cauchy–Schwarz against `⟨k,η⟩^{-(d+1)}` converts `L²` control
at order `σ` into `L¹` control at order `σ − (d+1)`. That is why
`Limit/EpsilonLimit/PointwiseGevrey/Regularized.lean` runs the embedding a full order `d + 1` below
the order at which `RegClass` holds Gevrey control.

## Downstream users

- `Limit/EpsilonLimit/PointwiseGevrey/Regularized.lean` — `EpsilonLimitSetup.s3RegX_gevrey` is this
  theorem at the regularized profiles, with `hL2` from `RegClass.hfin`'s Gevrey conjunct read
  fibrewise and `hL1` from the same datum after Cauchy–Schwarz.

## Compatibility notes

**Nothing here is Landau-damping-specific.** The statements mention only `MixedCoeffField`,
`sobolevGevreyWeight`, `S3RegX` and the multi-index bookkeeping of `MomentSup.lean`, all of which
are base-library material staged for promotion in
`_formalization/analysisbase_promotion_ledger.md`. The module lives beside `MomentSup.lean` for
that reason, and is registered for promotion with it (`PROM-R8-weighted-fibre-general`).

**No `alignment:` rows.** `lem:P11-sup` itself is aligned on `MomentSup.lean`'s page; this module
adds no source statement, only a derivation of a hypothesis that the source takes for granted
(the source works with genuinely smooth, genuinely decaying data and never states a Sobolev bundle
at all).

**Why a separate file rather than an addition to `MomentSup.lean`.** `MomentSup.lean` is at 566
lines and is imported very widely; a new import-free file that depends on it perturbs no existing
import closure and keeps each file to one idea (`MomentSup` = the estimate, `MomentSupBundle` = its
hypothesis, discharged).

## The producer is finite-order (2026-09-06)

`s3RegX_weightMul_of_fibre_bounds` takes `ContDiff ℝ (q + 2)` of the bare zeroth fibre where it
took `ContDiff ℝ ∞`. **This is the generalization that makes the bundle reachable at the `ε`
limit**: the same lemma now serves a regularized profile (via
`CoordSobolev.contDiff_nat_of_infty`) and the `ε`-limit family (via
`Limit.EpsilonLimitSetup.contDiff_limitMomentRep_zero`). See item (a) of
`MATH-R9-limit-class-membership`.

## Deferred tasks

None. Every declaration is unconditional given its stated fibre hypotheses, and both of those are
discharged at the one call site.
