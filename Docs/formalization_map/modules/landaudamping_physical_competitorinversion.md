---
module_path: LandauDamping/Physical/CompetitorInversion.lean
import_path: LandauDamping.Physical.CompetitorInversion
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - uniqueness
  - physical-side
---

# Item 19.9 at the physical class: the synthesis inverts the analysis

## Main theorems

- `integrable_velocityBracket_natPow_inv` — `⟨ξ⟩^{-s} ∈ L¹(ℝ^d)` exactly above `s = d`.
- `continuous_velocityAnalysis` — the frequency profile of an `L¹` function is continuous.
- `velocityBracket_pow_mul_norm_velocityAnalysis_le` — `⟨ξ⟩^s‖𝒜g(ξ)‖` against the `d` coordinate
  velocity derivatives of order `s`.
- `integrable_velocityAnalysis_of_stepHyp` — hypothesis 3 of item 19.9, on a single fibre.
- `ae_velocityStepHyp_of_memPhysHkEll` — the three fibrewise velocity conditions at almost every
  position.
- `ae_integrable_velocitySynthesis_of_memPhysHkEll` — hypothesis 3, almost everywhere.
- `ae_profileReconstruction_physCoeff_of_memPhysHkEll` — **item 19.9 at the physical class**.
- `ae_profileReconstruction_physCoeff_of_floors` — the same at `Limit.physClassFloorK` /
  `Limit.physClassFloorL`, with the two orders chosen as `N = s = d + 1`.

## Mathematical role

This is the discharge the register entry `MATH-R9-reconstruction-injectivity` was waiting for, and
the step that makes the uniqueness argument *physical*: once two competitors' coefficient fields
agree, this recovers equality of the functions themselves.

Five of item 19.9's six hypotheses hold at every position — four from
`LandauDamping/Physical/CompetitorFibre.lean`, the fifth (continuity of the fibre) directly from
`Limit.contDiff_velocityFibre`. The sixth,
`Integrable (velocitySynthesis (u z))`, asks for velocity decay at a **fixed** position, and the
route to it from a Sobolev class runs through the position-Sobolev embedding applied to a
velocity-differentiated object — a mixed derivative shape this layer has no comparison lemma for.
Fubini gives the same bound at almost every position with no new lemma, so that is what is proved,
and `MATH-R10-inversion-everywhere-z` records the missing lemma verbatim.

This costs the packet nothing: the physical uniqueness clause compares two functions continuous in
the position variable, so a null set of positions is recovered by continuity at the point of use.

## Interval and regime

Every `d`, `K`, `L`; a position order `N` with `1 ≤ N`, `d < 2N`, `2N + 1 ≤ K`; a velocity order
`s` with `d < s`, `s + 1 ≤ K`; and `d < 2L`. At the class floors `N = s = d + 1` works, so the
whole module costs `2d + 3` of the available `5d + 6` orders. No horizon, no time, no equation.

## Downstream users

Item 20 of `_formalization/r10_physical_uniqueness.blueprint.md` — the public uniqueness clause.

## Deferred tasks

- `MATH-R10-inversion-everywhere-z`: the inversion is at almost every position, not every
  position. The missing ingredient is a general `iteratedFDeriv`-of-`iteratedFDeriv` comparison
  that belongs in `AnalysisBase`, not here.
- No `sorry`, no `admit`, no custom `axiom`.
