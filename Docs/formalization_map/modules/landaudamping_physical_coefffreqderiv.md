---
module_path: LandauDamping/Physical/CoeffFreqDeriv.lean
import_path: LandauDamping.Physical.CoeffFreqDeriv
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - velocity-moments
  - uniqueness
  - physical-side
---

# Differentiating the analysis map in the velocity frequency

## Main theorems

- `hasDerivAt_velocityChar_line` — the analysis character, along the line through a coordinate
  direction, is differentiable with multiplier `-i v_j`.
- `hasDerivAt_velocityAnalysis_line` — **differentiation under the velocity integral**, with
  dominating function the product of the norm and the integrand.
- `physCoeff_fderiv_freq` — the one-step frequency derivative of `Limit.physCoeff`.
- `xToEuclidean_single`, `coordDerivX_physCoeff_freq` — the same in the chart `X d`, which is the
  form `Limit.IsVelocityMomentFamilyOn` is stated in.

## Mathematical role

The naming identity asks for the multi-index frequency derivative of the zeroth coefficient, and
this module supplies the one step it rests on: differentiating in the frequency brings down
`-i v_j`, so one derivative of a moment is the next moment times `-i`.

The proof differentiates **under the integral** rather than reading a multiplier off Mathlib's
Fourier-transform API, precisely so that no `2π` convention has to be transcribed. Mathlib's
transform is used for exactly one thing — the *existence* of the Fréchet derivative, through the
landed smoothness statement — which is what turns a directional derivative into a value of
`fderiv`.

The `-i` is also why `Limit.physCompetitorFamily` carries its alternating sign: the naming
identity wants `+i` per derivative, and the two conventions, fixed independently, agree.

## Interval and regime

Every `d`, lattice mode, component and frequency; the integrand integrable on the box times
velocity space with the norm-weighted version integrable too. No class membership is used
directly. No smallness, no Gevrey, no epsilon.

## Downstream users

`LandauDamping/Physical/CompetitorVelocityFamily.lean`; blueprint item 19.29.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
