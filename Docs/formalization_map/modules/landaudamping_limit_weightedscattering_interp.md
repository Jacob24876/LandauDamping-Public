---
module_path: LandauDamping/Limit/WeightedScattering/Interp.lean
import_path: LandauDamping.Limit.WeightedScattering.Interp
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
alignment:
  - label: thm:MV
    declaration: xscatGevNorm_le_interp
    status: partial
    divergence: "the split run at a `ScatteringData` bundle, still at a free split parameter `R`
      and with the profile's inherited Gevrey bound carried as a hypothesis; the source states the
      finished estimate, not this intermediate form."
tags:
  - scattering
  - gevrey
  - frequency-split
  - radius-gap
  - weighted-norm
  - r6
---

# R6 Stage 3b — the radius-gap split run at a `ScatteringData` bundle

`RadiusGap.lean` proves the split abstractly. This module runs it at the two objects R6 actually
has: the coarse side is `Limit.scattering`'s difference `f(t) − f_∞` in the unweighted `xscatNorm`,
and the fine side is `ScatteringData.enerPointwise`, the uniform-in-`t` bound at Sobolev order
`σ+1` and moving radius `λ†(t)`.

## Main theorems

- `lamInf_le_lam` — `λ_∞ ≤ λ†(t)` at every real `t`: the derivative-first radius is `λ_∞` plus `aδ` times a tail integral of a positive integrand.
- `lam2_le_lamInf` — `λ₂ ≤ λ_∞`, the gap the split spends (`ass:P01-params`' `hlam2inf`).
- `multiIndexLeDeg_subset_of_le` — the admissible multi-index set grows with the degree cutoff.
- `weightedCoeffSq_sub_ne_top_bare`, `weightedCoeffSq_zero_ne_top_of_memLp` — finiteness bookkeeping for a difference, and for the bare `L²` functional of a `MemLp` field.
- `scatteringData_gev_lamInf_ne_top` — the bundle's Gevrey finiteness `hfinB`, transported down from the moving radius `λ†(t)` to the fixed radius `λ_∞`.
- `gevreyNormBAt_sub_le` — subadditivity of the fine norm on a difference, with the sharp constant `1`.
- `gevreyNormBAt_lamInf_le` — each retained moment obeys `eq:P15-limit-bounds` individually, at the fixed radius `λ_∞`.
- `xscatGevNorm_le_interp` — **the split at the bundle**, with both sides named: `‖f(t) − f_∞‖_{X_scat,λ₂} ≤ e^{λ₂R}‖f(t) − f_∞‖_{X_scat} + e^{−(λ_∞−λ₂)R}·#{|α|≤N_scat}·(4K_Eε₀)`, for every real `R`.

## Mathematical role

The one thing that has to be checked before the abstract split and the bundle fit together is the
**radius hierarchy**: `enerPointwise` lives at the *moving* radius `λ†(t)`, while the split needs a
*fixed* radius above `λ₂`.

The "stronger-radius uniform bound" ingredient is `ScatteringData.enerPointwise` itself. It is
already uniform in `t`, at radius `λ†(t) ≥ λ_∞ > λ₂`, so the only parameter fact spent is
`LDParameters.hlam2inf`. In particular **no relation between `λ₁` and `λ_∞` is used** beyond the
standing hierarchy, and the `λ₁ > (3/2)λ₂` of the retired `Limit.damping_modewise` route does not
appear anywhere in this module or its dependents.

The cardinality factor in the conclusion is the price of summing a per-index bound; the constant is
existentially bound downstream, so it costs nothing.

## Downstream users

`Limit/WeightedScattering/Rate.lean`, and transitively `Assembly.lean`.

## Compatibility notes

`hgevInfFin` and `hgevInf` — the statement that the scattering profile **inherits** the uniform
Gevrey bound — are hypotheses here, and are discharged in `WeightedScattering/Inherit.lean` by
lower semicontinuity of `weightedCoeffSq` along an a.e.-convergent subsequence. The `ℝ≥0∞`
convergence clause that argument consumes is the one R6 added to `Limit.scattering`.

Every `t ≥ 0` and every real `R` is admissible; the cutoff obeys the bundle's standing
`hNscat : N_scat + 1 ≤ ⌊m⌋`.

`lamInf_le_lam` is a `Parameters`-level fact kept here so that adding it does not force a rebuild
of the whole tree; it belongs in `Limit/Parameters.lean` whenever that file is next touched.

## Deferred tasks

None new. The rate question (choosing `R`) is settled in `WeightedScattering/Rate.lean`, where
register entry `MATH-R6-unweighted-decay` records the one open analytic input.
