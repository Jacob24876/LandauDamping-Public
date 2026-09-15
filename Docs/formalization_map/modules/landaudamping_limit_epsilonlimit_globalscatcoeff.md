---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalScatCoeff.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalScatCoeff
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

# `LandauDamping/Limit/EpsilonLimit/GlobalScatCoeff.lean`

R11 **Part B**: the scattering carrier at the global coefficient family, and the three `L^2`
fields of `Limit.ScatteringData` at it.

## Main definitions

- `scatCoeff` — `Limit.GlobalEquationFamily.scatCoeff`, the carrier: the pointwise `eps`-limit on
  the retained pointwise range `|alpha| + q <= floor m`, the `L^2`-selected moment above it.

## Main theorems

All names below are declared in the `Limit.GlobalEquationFamily` namespace except the first.

- `EpsilonLimitSetup.limitMoment_gevrey_weightedCoeffSq_ne_top`, `globalMoment_gevrey_weightedCoeffSq_ne_top` — Gevrey-weighted finiteness of the `L^2`-selected moment, at one horizon's limit and at the global family, which the landed Sobolev-weighted `hfin` does not give.
- `globalMoment_of_not_mem` — the retained moment vanishes off the retained range.
- `scatCoeff_of_le`, `scatCoeff_of_not_le`, `scatCoeff_zero`, `scatCoeff_of_neg` — the four identifications of the carrier: the pointwise limit on the retained range, the `L^2`-selected moment above it, zero at the zero index, and zero at negative times.
- `scatCoeff_ae_eq_globalMoment` — the carrier is the `L^2`-selected moment almost everywhere, at **every** index.
- `scatCoeff_aestronglyMeasurable`, `scatCoeff_weightedCoeffSq_ne_top`, `scatCoeff_gevrey_weightedCoeffSq_ne_top` — the bundle's `hmeas`, `hfin` and `hfinB`.

## Mathematical role

`Limit.ScatteringData` is **one** coefficient family carrying both *pointwise* fields and *`L^2`*
fields, and the `eps` limit offers two selections from the same `L^2` class of which **neither
alone will do**.

`Limit.GlobalEquationFamily.globalMomentRep` is the pointwise limit. It is what every pointwise
field is about -- an almost-everywhere statement about a trace at one point of the kinetic line is
worthless. But it is only *known to be a limit* on `|alpha| + q <= floor m` with `d < 2q`, because
the Sobolev sup trace that produces it costs `q` velocity moments; above that range it is
`Filter.limUnder` of a family with no known limit, i.e. junk.

`Limit.GlobalEquationFamily.globalMoment` is the `L^2`-selected moment. It is defined and
controlled at **every** retained index `|alpha| <= floor m`, which is the range
`EnergyBootstrap.enerFun` and `LandauDamping.Ener_eps` sum over -- a range fixed by `P`, which no
structure parameter of `Limit.ScatteringData` can truncate. But its pointwise values are
meaningless.

`scatCoeff` is the hybrid, and the identification `scatCoeff_ae_eq_globalMoment` is what makes
every `L^2` field free while the pointwise fields stay about the pointwise limit.

## Interval and regime

Every `t`; the split index is `|alpha| + q <= floor m` with `d < 2q`. At `t < 0` both branches
vanish, so the carrier does.

## Downstream users

`Limit/EpsilonLimit/GlobalScat{Energy,Reg,Data,Bundle}.lean`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
