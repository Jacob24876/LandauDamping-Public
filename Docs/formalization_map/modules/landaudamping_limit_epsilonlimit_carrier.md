---
module_path: LandauDamping/Limit/EpsilonLimit/Carrier.lean
import_path: LandauDamping.Limit.EpsilonLimit.Carrier
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
tags:
  - epsilon-limit
  - complete-space
  - sobolev
---

# Complete carrier for the low norm

## Main definitions

- `RetainedIndex`, `XlowLp`, `xlowLpOf` — the finite retained-moment index, its complete `PiLp 1`
  carrier, and the Sobolev-weighted embedding.

## Main theorems

- `norm_toLp_sobolevMulCoeff`, `norm_xlowLpOf`, `dist_xlowLpOf`, `exists_tendsto_of_pairwise_dist_tendsto_zero` — identify the carrier norm and distance with the finite `xlowNorm` branch and expose the full-filter completeness step.

## Mathematical role

Replaces the raw real-valued norm functional by an honest complete space. This avoids introducing
a bespoke summable-increment construction and uses Mathlib's completeness of finite `PiLp`.

## Downstream users

The positive-scale limit in `LandauDamping.Limit.EpsilonLimit.Existence`.

## Compatibility notes

The carrier contains exactly the moment indices controlled by the Layer-D estimate.

## Deferred tasks

None.
