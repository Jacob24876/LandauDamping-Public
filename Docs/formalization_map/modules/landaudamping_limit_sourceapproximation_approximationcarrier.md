---
module_path: LandauDamping/Limit/SourceApproximation/ApproximationCarrier.lean
import_path: LandauDamping.Limit.SourceApproximation.ApproximationCarrier
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
tags:
  - source-approximation
  - physical-data
  - carrier-construction
---

# All-order Gaussian approximation carrier

## Main declarations

- `sourceApproxPhysicalCutoff` — multiplies the physical source by the velocity Gaussian of width `eps²`.
- `sourceApproxCutoffFamily` — applies the finite spatial-mode cutoff to the physical cutoff's coefficient moments.
- `sourceApproxCarrier` — applies coherent moment smoothing to the cutoff family.
- `sourceApproxCarrier_qualitative` — supplies velocity-moment coherence, smooth zeroth fibres, a monotone all-order polynomial envelope at order `d + 2`, and one retained Gevrey envelope at the parameters' full radius.
- `isVelocityMomentFamily_sourceApproxCutoffFamily` — preserves the velocity-moment naming identity through the physical and spatial cutoffs.
- `contDiff_sourceApproxCutoffFamily_zero` — gives smooth zeroth coefficient fibres before coherent smoothing.
- `envBound_sourceApproxCutoffFamily` — transports polynomial envelopes through the spatial cutoff.

## Mathematical role

This packages the qualitative half of the approximation datum. Gaussian multiplication puts the
physical source in the all-order Schwartz class; the spatial cutoff preserves its moment identities
and envelopes; coherent smoothing supplies every-radius Gevrey decay. Finite cumulative sums turn
the index-dependent constants into the monotone sequence and retained common constant required by
the downstream data structures. The quantitative retained norm budget remains a separate input.
