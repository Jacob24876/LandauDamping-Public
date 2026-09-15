---
module_path: LandauDamping/Limit/RegLicence/S3Fibre.lean
import_path: LandauDamping.Limit.RegLicence.S3Fibre
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: p15-epsilon-limit-scattering
tags:
  - regularized-solution
  - hypothesis-class
  - sobolev-embedding
---

# The fibre `S3` bundle from `L²` alone

## Main definitions

None.

## Main theorems

- `sobolevGevreyWeight_sub_eq` — splitting one Sobolev order off a Sobolev–Gevrey weight is
  multiplication by the pure bracket power `⟨k,η⟩^{−b}`; the Gevrey factor is untouched.
- `memLp_mixedBracket_rpow_neg_succ` — `⟨k,·⟩^{−(d+1)} ∈ L²(ℝ^d)`, the Cauchy–Schwarz partner,
  square-integrable exactly because `d < d+1`.
- `integrable_gevreyFibre_sq_sub` — the weighted fibre at the reduced order `σ−(d+1)` is in `L²`,
  by pointwise domination.
- `integrable_gevreyFibre_sub` — **the `L¹` half**, bought by Cauchy–Schwarz against
  `⟨k,·⟩^{−(d+1)}`; this is the input no class field carries directly.
- `sqrt_integral_gevreyFibre_sub_le` — the reduced-order fibre `L²` mass is at most the
  full-order one.
- `s3RegX_flat_of_fibre_L2` — the order-`q` Sobolev bundle of the weighted zeroth fibre at the
  bare weight `⟨k,η⟩^{σ−(d+1)}`, from fibrewise `L²` at the higher order `σ` alone.
- `pmidOf_sub_succ` — `p_mid − (d+1) = q_0`.
- `s3RegX_low_of_fibre_L2` — **`RegClass.hS3` costs nothing**: it follows from `RegClass.hL2`
  plus the velocity-moment naming equations and `RegClass.hareg`.
- `integrable_flatFibre_sq_of_gevrey_ne_top` — every bare-Sobolev fibre below the Gevrey order is
  in `L²`, from the total Gevrey finiteness read fibrewise and then dominated.
- `s3RegX_mid_of_gevrey_fin` — **`RegClass.hS3mid` from `RegClass.hfin`'s Gevrey conjunct**, under
  the named side condition `Limit.s3Admissible`.

## Mathematical role

`FieldTrace.s3RegX_weightMul_of_fibre_bounds` builds the `S3` bundle of a weighted zeroth fibre
from naming equations, smoothness of the bare fibre, and `L¹` **and** `L²` control of the weighted
moment fibres. On `ℝ^d` the `L¹` half does not follow from `L²`; the gap is exactly one
Cauchy–Schwarz order `d+1`, and the intermediate order `p_mid = q_0 + d + 1` (`eq:P15-pmid`) sits
exactly that far above `q_0`. Consequently the two `S3` fields of `RegClass` are not independent
assumptions: `hS3` is a theorem about `hL2`, and `hS3mid` is a theorem about `hfin` under
`s3Admissible`.

## Downstream users

`Limit/RegCauchy/Nonvacuous.lean` (`s3RegX_low_of_regClassResidual`,
`s3RegX_mid_of_regClassResidual`, and hence `regClass_of_globalData`) and
`Limit/EpsilonLimit/PointwiseGevrey/Regularized.lean`, which runs the same order descent at the
genuine Gevrey parameters.

## Compatibility notes

The five order-descent lemmas were previously stated in
`Limit/EpsilonLimit/PointwiseGevrey/Regularized.lean`, which is downstream of the class layer;
they moved here unchanged, and that module now imports them.

`s3RegX_flat_of_fibre_L2`'s measurability hypothesis was weakened on 2026-09-05 from "every
multi-index" to "every multi-index of the retained range `|α| ≤ q`", which is where the proof
already spent it. The weakening is a strict generalization — both callers in this file pass
`fun α _ => hmeas α`, and so does `Limit.s3RegX_moment` — and it is what lets the `ε`-limit family
use the lemma at all: `Limit.EpsilonLimitSetup.limitMomentRep` is a `Filter.limUnder` and takes a
junk value outside the moment budget, so no statement about it off the retained range is available.
See `LandauDamping/Limit/EpsilonLimit/HkmClass/S3Limit.lean`.

The generic core `s3RegX_flat_of_fibre_L2` mentions no Landau-damping object and is a promotion
candidate for `AnalysisBase` alongside `FieldTrace.s3RegX_weightMul_of_fibre_bounds`; it is kept
here only because its Cauchy–Schwarz partner `Limit.integrable_mixedBracket_rpow_neg` currently
lives in `Limit/Existence/Barrier/L2Class.lean`. See
`PROM-R8-s3fibre` in the deferral register.

## Deferred tasks

- `PROM-R8-s3fibre` — promote the weight-generic order-descent lemmas to the base layer.
