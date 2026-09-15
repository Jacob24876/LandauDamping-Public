---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/MomentTrace.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.MomentTrace
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - sobolev-embedding
  - velocity-moments
  - epsilon-limit
  - uniqueness
---

# The Sobolev sup trace at a retained moment

## Main theorems

- `s3RegX_moment` — the order-`q` Sobolev bundle of the `β`-th weighted fibre, **built** from the intermediate-order `L²` datum exactly as `RegClass.hS3` is built at `β = 0`.
- `norm_moment_le_xlowNorm` — `‖H_β(k,η)‖ ≤ C_sup(d,q,0,0,q₀) · ‖H‖_{X_low}` for every retained `β` with `|β| + q ≤ ⌊m⌋` and `d < 2q`.

## Mathematical role

`Limit.EpsilonLimitSetup.norm_regZeroMoment_sub_le` is the estimate the whole `ε`-limit pointwise
layer rests on: the pointwise zeroth-moment difference of two regularized profiles is controlled by
their full retained `X_low` distance. It is stated at `α = 0`.

`norm_moment_le_xlowNorm` is that estimate at an arbitrary retained index, by applying
`FieldTrace.fiber_sup_le_moment_sum_on` to the shifted family of `HkmClass/Shift.lean`. The
right-hand side is the **full** retained `X_low` norm in both cases — the embedding pays for a
pointwise value at one index with the `L²` fibres of a whole block of indices above it — so the
statement composes with `Limit.reg_cauchy_uniform` exactly as the `β = 0` form does.

The `S3` bundle at `β ≠ 0` is not an obstruction and is not assumed. `Limit/RegLicence/S3Fibre.lean`
already records that `RegClass.hS3` "costs nothing at all": it is `RegClass.hL2` at the intermediate
order `p_mid = q₀ + d + 1` plus the naming equations plus smoothness of the bare fibre, the `L¹`
half bought by one Cauchy–Schwarz against `⟨k,·⟩^{-(d+1)}`. All three inputs shift:
`RegClass.hL2` is quantified over every retained `α` to begin with, the naming equations shift by
`Limit.isVelocityMomentFamilyOn_shift`, and smoothness of the `β`-fibre is
`Limit.contDiff_moment_fibre`. `s3RegX_moment` is therefore `Limit.s3RegX_flat_of_fibre_L2` read at
the shifted family, and `Limit.pmidOf_sub_succ` supplies the one arithmetic identity.

## Interval and regime

No time and no scale: both statements are about one frozen coefficient family. The Sobolev order is
the low order `q₀ ≥ 0` throughout; `p_mid` appears only as the order of the `L²` datum the `L¹` half
is bought from. Every lattice mode, every velocity frequency.

## Downstream users

`HkmClass/MomentRep.lean`, which instantiates `norm_moment_le_xlowNorm` at the difference of two
regularized profiles and composes it with `Limit.reg_cauchy_uniform` to get a scalar majorant
depending on the two regularization scales alone.

## Compatibility notes

- The hypotheses are stated on a **single** family `H` rather than on a pair of solutions, so the
  same lemma serves the difference (where the right-hand side tends to zero) and a single profile
  (where it is a size bound). The pair-level instantiation lives in `HkmClass/MomentRep.lean`.
