---
module_path: LandauDamping/Limit/WeightedScattering/RadiusGap.lean
import_path: LandauDamping.Limit.WeightedScattering.RadiusGap
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
alignment:
  - label: thm:MV
    declaration: xscatGevNorm_le_radius_gap
    status: partial
    divergence: "a proof step of the scattering clause, not the clause: the frequency split that
      trades a bound at the large radius `lam_hi` for one at the small radius `lam2`, at an
      arbitrary free split parameter `R`. The source states no such intermediate inequality."
tags:
  - scattering
  - gevrey
  - frequency-split
  - radius-gap
  - weighted-norm
  - r6
---

# R6 Stage 3 — the radius-gap frequency split

Converts a bound in the **coarse** norm (unweighted `X_scat`) plus a **uniform** bound in a
**finer** norm at a **larger** radius into a bound in the intermediate norm `xscatGevNorm λ₂ s`
that `cleanLD.tex` actually displays, at any `λ₂ < λ_hi`.

## Main theorems

- `sobolevGevreyWeight_le_or_radius_gap` — **the genuinely new content**: at every `(k,η)`, the bare Gevrey weight at `λ₂` is dominated *either* by the constant `e^{λ₂R}` (where `⟨k,η⟩^s ≤ R`) *or* by `e^{-(λ_hi-λ₂)R}` times the Sobolev–Gevrey weight at `λ_hi` and order `σ'`. Neither branch needs `s > 0` or `R ≥ 0`.
- `sqrt_toReal_weightedCoeffSq_weight_smul`, `weightedCoeffSq_weight_smul_ne_top` — scaling a nonnegative constant out of the weight, at the square-root scale and for finiteness.
- `gevL2Norm_le_radius_gap` — the split at one moment index: `‖e^{λ₂⟨∇⟩^s}a‖ ≤ e^{λ₂R}‖a‖_{L²} + e^{-(λ_hi-λ₂)R}‖W_{σ',λ_hi,s}a‖`.
- `xscatGevNorm_le_radius_gap` — the split at the scattering norm, in the project's named quantities: `xscatNorm` on the coarse side and the `gevreyNormBAt` sum that `ScatteringData.enerPointwise` bounds on the fine side, with the fine Sobolev order fixed at `σ+1`.

## Mathematical role

At each mixed frequency write `B := ⟨k,η⟩` and split on `B^s ≤ R` versus `B^s > R`. Low
frequencies give `e^{λ₂B^s} ≤ e^{λ₂R}`; high frequencies factor
`e^{λ₂B^s} = e^{-(λ_hi-λ₂)B^s}·e^{λ_hi B^s} ≤ e^{-(λ_hi-λ₂)R}·⟨k,η⟩^{σ'}e^{λ_hi B^s}`. So the
small-radius weight is dominated, **at every frequency, by one of two majorants** — exactly the
hypothesis shape of `CylinderFourier.coeffNorm_le_add_of_le_or`.

### The generic split lemma existed after all, in `AnalysisBase`

`_formalization/r6_scoping.md` **Finding 2** reported that no such reusable interpolation lemma
existed in this tree or was obviously available off the shelf, and priced this module as new
construction. That finding grepped the `LandauDamping` tree **only**. `AnalysisBase` is a sibling
repository, so it is invisible to a repo-scoped grep, and
`AnalysisBase/HarmonicAnalysis/Cylinder/Weighted/FrequencySplit.lean` had carried
`weightedCoeffSq_le_add_of_le_or` and `coeffNorm_le_add_of_le_or` all along — precisely the needed
tool, with the sharp constant `1` and with the disjunction taken pointwise, so that no indicator
and no measurable region has to be carried. The only new content of this module is therefore the
pointwise weight dichotomy `sobolevGevreyWeight_le_or_radius_gap`, plus the bookkeeping that turns
the two majorants' functionals back into named project norms.

`R` is a free parameter throughout: choosing it is the *rate* question, which belongs to
`WeightedScattering/Rate.lean` and not here. This module says only that the split is available at
every `R`.

## Downstream users

`Limit/WeightedScattering/Interp.lean`, and transitively `Rate.lean` and `Assembly.lean`.

## Compatibility notes

Every `R : ℝ` is admissible (including negative, where the low branch is vacuous), every `s`, every
field. The radius hypotheses are `0 ≤ λ₂ ≤ λ_hi` and `0 ≤ σ'`; `0 ≤ σ+1` is automatic from
`ass:P01-params`. The `≠ ⊤` hypotheses sit on the two **dominating** functionals, as everywhere in
this layer.

## Deferred tasks

None. Register entry `MATH-MAIN-quantitative-endpoints` tracks the packet-level endpoint.
