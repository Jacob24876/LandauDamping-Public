---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/ClassSymmetricS3.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.ClassSymmetricS3
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - uniqueness
  - sobolev-embedding
  - regularity
---

# The `S3` bundle at every retained moment, for any `Limit.UnregClass` member

## Main theorems

- `UnregClass.s3RegX_moment` — **the symmetric fact**: `FieldTrace.S3RegX q` of the `β`-th weighted fibre, at the weight `q₀`, for every `β` and `q` with `|β| + q ≤ ⌊P.m⌋`, from class fields alone.
- `UnregClass.hS3_derived` — the class's own `hS3` field is **redundant**: it is the `β = 0`, `q = ⌊P.m⌋` instance of the previous theorem.
- `diff_hareg` — the difference of two class members has `C^{⌊P.m⌋+2}` zeroth fibres.
- `diff_integrable_mid` — the difference's fibre `L²` datum at the intermediate weight `p_mid`, which `Limit.s3RegX_moment_of_le` reads.
- `diff_s3RegX_moment` — the `S3` bundle at every retained moment of the difference of two class members, symmetric in the pair.
- `UnregClass.continuous_moment_fibre`, `diff_continuous_fibre` — continuity of every retained moment fibre, for a member and for a difference.

## Mathematical role

`Limit.UnregClass` states its integrability and size data (`hL2`, `hfin`, `hbound`) at *every*
retained multi-index, but the smoothness half of the same bundle — `hS3` and `hS3mid` — only at the
**zeroth** moment. That asymmetry is what forced every downstream pair-level estimate to look for
something solution-specific to bound "the other" member of a compared pair, and it is removable at
no cost: a class member already carries the naming equations (`UnregProfileSolution.hvel`) and
finite-order regularity of the zeroth fibre (`UnregClass.hareg`, `C^{⌊P.m⌋+2}` since
`MATH-R9-limit-class-membership` item (b1)), and `Limit.s3RegX_moment_of_le` turns exactly those
two into the `S3` bundle at a shifted base index.

The resulting statement is a *theorem about any member*, symmetric in whichever member it is
applied to, with no Gevrey, no exponential weight and no `ε`-limit fact anywhere in its derivation.

## Compatibility notes

**The two weights differ, and only one of them is derivable.**

* At the weight `q₀` the derivation goes through, because its `L²` input is the class's own `hL2`,
  which sits at `p_mid = q₀ + d + 1`, and `d + 1` is exactly the order the Cauchy–Schwarz inside
  `FieldTrace.s3RegX_flat_of_fibre_L2` spends. Hence `UnregClass.hS3_derived`.
* At the weight `p_mid` the same derivation would need the class's `L²` datum at
  `pmidOf (pmidOf q₀ d) d = q₀ + 2d + 2`, which the class does not carry. So `hS3mid` is **not**
  redundant; see `DEBT-P19-mid-order-class`.

**The trace budget shortens the range.** `FieldTrace.fiber_sup_le_moment_sum_on` buys a statement at
the base index `β` with the `L²` fibres of the whole block `β + γ`, `|γ| ≤ q`, so the range is
`|β| + q ≤ ⌊P.m⌋` and not the full retained range — the same shortening
`Limit.unregDiffLicense_of_class` already pays, and physically free because
`Limit.hkm_profileReconstruction_eq` reads the uniqueness conclusion at `α = 0`.

## Interval and regime

Every real time `t` (the class's regularity fields carry no horizon), every lattice mode, every
base index inside the trace budget, every trace order `q`. No size bound and no horizon is read
here: this module is about regularity, not magnitude.

## Downstream users

`Limit/EpsilonLimit/HkmClass/PairCancel.lean` and the pair-level licence chain; the statement that
`hS3` is redundant is recorded rather than acted on, since deleting a field of a landed structure
belongs with the class-order enlargement that same chain measures.

## Deferred tasks

* **`hS3` is not deleted from `Limit.UnregClass`.** It is proved redundant here; removing the field
  would edit a landed structure and every producer of it, and the packet that enlarges the class's
  `L²` order (see `MATH-P15a-uniqueness-assembly`) is where that belongs.
* **`hS3mid` is not derivable** and is not claimed to be; the `L²` order it would need is recorded
  above and on `DEBT-P19-mid-order-class`.
