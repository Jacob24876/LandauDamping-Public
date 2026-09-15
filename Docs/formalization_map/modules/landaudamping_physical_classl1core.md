---
module_path: LandauDamping/Physical/ClassL1Core.lean
import_path: LandauDamping.Physical.ClassL1Core
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - velocity-moments
  - uniqueness
  - physical-side
---

# `L¹` bounds against the class norm — the two reusable steps

## Main theorems

- `velWeightNorm`, `velWeightNorm_nonneg` — the `L²` norm of the negative velocity weight
  on the box times velocity space, as a named real constant. Finite exactly under `d < 2s`.
- `integral_le_velWeightNorm_mul` — **Cauchy–Schwarz, once**: a nonnegative `g` whose weighted
  form lies in `L²` satisfies the `L¹` bound with the weight's own `L²` norm as constant.
- `toReal_eLpNorm_le_of_pieces` — **the `d + 1` dominating pieces, once**: a pointwise domination
  by `C` times a sum of `d + 1` pieces, each of `L²` norm at most `B`, gives `C(d+1)B`.

## Mathematical role

`Limit.exists_bound_integral_physMoment` bounds the `L¹` norm of a moment by a constant times
`Limit.physHkEllNorm K L u`, with the constant bound before `u`. Layer D needs the same for
*derivatives* of moments, because the time-derivative route (`MATH-R10-time-derivative-route`)
rests on a uniform-in-time `L¹` bound and the physical class controls only `L²` norms at each
time. Rather than repeat the argument in each direction, this module isolates the two steps it
factors through. Every weighted bound in this development has the `d + 1`-piece shape, because
`Limit.velocityBracket_pow_mul_norm_le` produces exactly it.

Both statements keep the constants **outside** the function they are uniform in.

## Interval and regime

Every `d`, every weight order `s`, every constant `C ≥ 0`; the slack `d < 2s` is needed only by
the Cauchy–Schwarz step. No smallness, no Gevrey, no `ε`.

## Downstream users

`LandauDamping/Physical/ClassL1Bounds.lean`.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
