---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/MomentRep.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.MomentRep
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - epsilon-limit
  - velocity-moments
  - uniform-convergence
  - uniqueness
---

# Pointwise representatives of every retained limiting moment

## Main definitions

- `EpsilonLimitSetup.limitMomentRep` — the pointwise limit of the regularized `β`-th velocity moments, defined by `Filter.limUnder` so that the definition is total, proof-free, and indexed by a plain multi-index.

## Main theorems

- `EpsilonLimitSetup.norm_regMoment_sub_le` — the retained-moment instance of `Limit.norm_moment_le_xlowNorm` at the difference of two regularized profiles.
- `EpsilonLimitSetup.norm_regMoment_sub_le_uniform` — the same with a scalar majorant depending on the **two scales alone**, by `Limit.reg_cauchy_uniform`.
- `EpsilonLimitSetup.regMoment_pair_tendsto` — the regularized `β`-th moments are Cauchy at each horizon point.
- `EpsilonLimitSetup.regMoment_tendsto_limitMomentRep` — they converge pointwise to the representative.
- `EpsilonLimitSetup.limitMomentRep_zero` — the `β = 0` member is the landed `EpsilonLimitSetup.limitCoeffRep`, on the horizon.
- `EpsilonLimitSetup.uniformCauchySeqOn_regMoment_index` — uniform Cauchyness along **any** family of horizon points.
- `EpsilonLimitSetup.tendstoUniformlyOn_regMoment_freq` — the convergence is uniform in the velocity frequency on all of `ℝ^d`.
- `EpsilonLimitSetup.continuous_regMoment_freq` — every regularized retained fibre is continuous in `η`, via `Limit.contDiff_moment_fibre`.
- `EpsilonLimitSetup.continuous_limitMomentRep_freq` — hence so is the limiting fibre.

## Mathematical role

`Limit/EpsilonLimit/PointwiseRep.lean` chooses a pointwise limit of the regularized **zeroth**
moments and records, as a locked scope decision, that no retained `α ≠ 0` admits the route.
`HkmClass/MomentTrace.lean` removes that obstruction, and this module carries the consequence
through: since the majorant of the retained-moment trace bound depends only on the two
regularization scales, the regularized `β`-th moments are uniformly Cauchy in the time, in the
lattice mode and in the velocity frequency *simultaneously*, so the pointwise limit exists and the
convergence is uniform on all of `ℝ^d` in `η`.

Uniformity in `η` on the whole space — not merely locally — is the property `HkmClass/Naming.lean`
consumes: it is what lets a Fréchet derivative pass to the limit.

## Interval and regime

Every horizon time `t ∈ [0,T]`, every lattice mode, every velocity frequency, at every retained
multi-index `β` with `|β| + q ≤ ⌊P.m⌋` and `d < 2q`. Outside the horizon the representative is the
junk value of `Filter.limUnder` and no statement mentions it.

## Compatibility notes

- ⚠ **The representative is `Filter.limUnder`, not `Classical.choose`.**
  `EpsilonLimitSetup.limitZeroMoment` is a `Classical.choose` over an existence statement whose
  proof carries the class data, so its type is tied to the horizon subtype. Here the definition is
  total and the degree budget lives only on the theorems that identify the value. That is what lets
  `HkmClass/Naming.lean` differentiate in the multi-index slot: the index must not be buried inside
  a proof term.
- `limitMomentRep_zero` is the compatibility bridge to the landed development; nothing forks.

## Deferred tasks

- The **Gevrey** pointwise bound at a retained moment (the analogue of
  `EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le` at `β ≠ 0`) is not proved here. It is the same
  shifted-family argument run at the Gevrey weight instead of the flat one, and it is what would
  supply the `L²`/`X_low` size data of the limiting family. Registered as
  `MATH-R9-limit-class-membership`.
