---
module_path: LandauDamping/Limit/WeightedScattering/Carrier.lean
import_path: LandauDamping.Limit.WeightedScattering.Carrier
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
alignment:
  - label: thm:MV
    declaration: xscatGevNorm
    status: partial
    divergence: "the scattering clause's norm only -- the carrier, not the estimate.
      `xscatGevNorm` is `def:P15-Xscat`'s `xscatNorm` at the bare Gevrey weight
      `exp(lam <k,eta>^s)` (Sobolev exponent `0`, which is what the source displays) instead of
      `sobolevWeight 0 = 1`; the index cutoff is a free parameter `N` where the source fixes
      `m-1`."
tags:
  - scattering
  - gevrey
  - weighted-norm
  - landau-damping
  - r6
---

# R6 Stage 1 — the Gevrey-weighted scattering carrier

`cleanLD.tex`'s scattering display is read in `∑_{|α| ≤ m-1} ‖e^{λ₂⟨∇_{z,v}⟩^s}(v^α u)‖_{L²_{z,v}}`,
which is **not** the landed `Limit.xscatNorm` of `def:P15-Xscat` (that one carries
`sobolevWeight 0 = 1` and no Gevrey factor). This module builds the missing object.

## Main definitions

- `gevL2Norm` — `‖e^{λ⟨k,η⟩^s} a‖_{L²(coeffMeasure d d)}` at one moment index, as
  `√(𝓜(W_{0,λ,s}, a)).toReal`.
- `xscatGevNorm` — its sum over `|α| ≤ N`, i.e. the printed scattering norm.

## Main theorems

- `gevL2Norm_def`, `gevL2Norm_nonneg`, `gevL2Norm_zero_field`, `gevL2Norm_neg`, `gevL2Norm_congr_ae` — the unfolding lemma and the elementary API; the functional sees only the a.e.-class of the field.
- `gevL2Norm_add_le`, `gevL2Norm_sub_le` — subadditivity with the sharp constant `1`, with the two `≠ ⊤` guards on the dominating side (without them the right-hand side could collapse to the junk value `0`).
- `gevL2Norm_mono_lam` — monotonicity in the Gevrey radius.
- `sobolevNormQ_zero_le_gevL2Norm` — the Gevrey norm dominates the bare `L²` norm at a nonnegative radius, because `W_{0,λ,s} ≥ 1 = sobolevWeight 0`.
- `xscatGevNorm_def`, `xscatGevNorm_nonneg`, `xscatGevNorm_zero_field`, `xscatGevNorm_sub_le` — the same API summed over the retained multi-indices.
- `xscatNorm_le_xscatGevNorm` — **the upgrade, visible at the carrier**: the weighted scattering norm dominates the landed unweighted one at the same cutoff.

## Mathematical role

The Sobolev exponent of the weight is `0`, not `σ`: the source's printed norm carries a Gevrey
factor and nothing else. Every landed Gevrey carrier in this project (`gevreyNormA`, `gevreyNormB`,
`gevreyNormBAt`) sits at `σ` or `σ+1` and is therefore a *stronger* norm; the exponent mismatch is
not hidden here but spent in `WeightedScattering/RadiusGap.lean`, which converts the landed `σ+1`
bound at the large radius into this `0` bound at the small radius `λ₂`.

Nothing here constrains `λ`, `s`, `N` or the field — the definitions are total. The hypothesis
`0 ≤ λ` appears only where the Gevrey weight must dominate `1`.

## Downstream users

`Limit/WeightedScattering/RadiusGap.lean`, `Inherit.lean`, and transitively `Interp.lean`,
`Rate.lean`, `Assembly.lean`.

## Compatibility notes

`weightedCoeffSq` is `ℝ≥0∞`-valued and `toReal` sends `⊤` to `0`, exactly as for `sobolevNormQ`
and `gevreyNormB`, so every comparison lemma carries a `≠ ⊤` hypothesis on the dominating side.
That is the standing convention of `Limit/Classes.lean` and not a new weakening.

## Deferred tasks

None at this module. The quantitative endpoint of the scattering clause is tracked by register
entry `MATH-MAIN-quantitative-endpoints`; the open analytic input sits in
`WeightedScattering/Rate.lean` (`MATH-R6-unweighted-decay`).
