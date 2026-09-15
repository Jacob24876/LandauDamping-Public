---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalEnergyLimit.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalEnergyLimit
namespace: LandauDamping
dependency_layer: Kinetic
status: production
source: p15-epsilon-limit-scattering
tags:
  - landau-damping
  - r11
  - epsilon-limit
  - scattering
  - global-carrier
---

# `LandauDamping/Limit/EpsilonLimit/GlobalEnergyLimit.lean`

R11 **Part B**: the bridge that lets the **pointwise** `eps`-limit family carry the `L^2` half of
`Limit.ScatteringData`.

## Main theorems

- `EpsilonLimitSetup.limitMomentRep_ae_eq_limitMoment` — the pointwise `beta`-th moment
  representative and the carrier point represent the same `L^2` class, on the retained range
  `|beta| + q <= floor P.m` with `d < 2q`.

## Mathematical role

The `eps` limit exists in this repository in two selections from the same `L^2` class:

* `Limit.EpsilonLimitSetup.limitMomentRep beta t` — the **pointwise** limit
  `lim_{eps -> 0+} a^eps_beta(t,k,eta)`, total and proof-free, which is what every *pointwise*
  statement is about (`Limit.ScatteringData`'s `hstream`, `hstreamMeas`, `hdtTrace`, `hvelAll`,
  `hpolysumm` all read the coefficient at one point of the kinetic line, where an
  almost-everywhere statement is worthless);
* `Limit.EpsilonLimitSetup.limitMomentReal t beta` — the **carrier-point** representative, which
  is what every landed `L^2` statement is at
  (`Limit.EpsilonLimitSetup.limit_enerFun_le_card_mul`, `limit_Ener_le_card_mul`,
  `limitMoment_weightedCoeffSq_ne_top`, `limitMoment_aestronglyMeasurable`,
  `limitMoment_eLpNorm_weighted_le`).

A `Limit.ScatteringData` is **one** family, so one of the two has to carry both halves. The
lemma here identifies them almost everywhere, and every `L^2` quantity in the bundle is
almost-everywhere insensitive, so the pointwise family inherits all of them.

At `beta = 0` this is the landed
`Limit.EpsilonLimitSetup.limitZeroMoment_ae_eq_limitMoment`, and the proof is that proof with
`Limit.EpsilonLimitSetup.regMoment_tendsto_limitMomentRep` in place of `regZeroMoment_tendsto`.

**The range restriction is not cosmetic.** The pointwise limit is only known to exist at
`|beta| + q <= floor P.m` with `d < 2q`, because the Sobolev sup trace that produces it costs
`q > d/2` velocity moments. That budget is the one `MATH-R6-scatteringdata-untruncated-fields`
and the R11 blueprint's GATE S-i record, and it is why the scattering bundle at the global
carrier can only be asked on a truncated multi-index range.

## Interval and regime

Every `d`; the closed horizon `t in [0,T]` of the given `Limit.EpsilonLimitSetup`; the retained
range `|beta| + q <= floor P.m` with `d < 2q`. No `eps` survives.

## Downstream users

R11 Part B's `Limit.ScatteringData` bundle at the global carrier (the `L^2` fields `hfin`,
`hfinB`, `hmeas`, `enerPointwise`, `enerBound` and `duhamelIncrement`).

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The `L^2` fields themselves are **not** derived here yet: this module lands the bridge, which
  is the part that was missing, and the derivations are R11 Part B items B6-B9 and B12. See
  `MATH-R10-global-scatteringdata`.
