---
module_path: LandauDamping/Limit/PolyGevAbsorb.lean
import_path: LandauDamping.Limit.PolyGevAbsorb
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - gevrey
  - radius-loss
  - r12
---

# `LandauDamping/Limit/PolyGevAbsorb.lean`

## Main definitions

- `polyGevAbsorbConst` — the named sharp constant in the polynomial versus stretched-exponential
  estimate.

## Main theorems

- `polyGevAbsorbConst_nonneg` — nonnegativity under nonnegative parameters.

## Mathematical role

This low dependency module lets both the initial-data radius comparison and the high-level Gevrey
existence layer reuse exactly the same normalized constant.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
