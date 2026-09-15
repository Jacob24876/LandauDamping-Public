---
module_path: LandauDamping/Limit/EpsilonLimit/Existence.lean
import_path: LandauDamping.Limit.EpsilonLimit.Existence
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - uniform-convergence
  - regularized-solution
alignment:
  - label: thm:P15-limit
    declaration: regXlowCurve_tendstoUniformly
    status: partial
    divergence: "Step 1 is proved as full positive-scale, horizon-uniform convergence in the complete finite retained-moment Sobolev carrier. The source's subsequent moment closure, inherited Gevrey bounds, field convergence, and unregularized equation remain pending the registered solution-interface decision."
---

# Existence of the epsilon limit

## Main definitions

- `regXlowPoint`, `limitXlowPoint` — the positive-scale carrier embedding and its canonical fixed-time limit.

## Main theorems

- `RegClass.hfinXlow`, `regXlowPoint_of_pos`, `limit_exists_fixed_time`, `regXlowPoint_tendsto_limit`, `regXlowCurve_uniformCauchy`, `regXlowCurve_tendstoUniformly` — supply the finite Sobolev licences, construct the full-filter limit, and upgrade the uniform Cauchy estimate to uniform convergence on a fixed horizon.

## Mathematical role

Completes item 28 on the finite carrier without choosing an epsilon subsequence. The same scalar
Layer-D majorant controls all times in the horizon, so Mathlib's uniform-Cauchy theorem identifies
the pointwise complete-space limits as one uniformly approached curve.

## Downstream users

Layer-E retained-moment reconstruction, inherited bounds, and field convergence.

## Compatibility notes

The theorem is intentionally stated on the retained finite moment range. It does not manufacture
the all-index fields required by the current unregularized solution record.

## Deferred tasks

- `MATH-P15E-unreg-interface` — choose the final unregularized solution record and moment range.
