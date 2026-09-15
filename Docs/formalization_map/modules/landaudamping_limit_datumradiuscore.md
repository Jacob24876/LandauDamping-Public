---
module_path: LandauDamping/Limit/DatumRadiusCore.lean
import_path: LandauDamping.Limit.DatumRadiusCore
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - datum-radius
  - radius-loss
  - r12
---

# `LandauDamping/Limit/DatumRadiusCore.lean`

## Main definitions

- `datumRadius` — `(3 * P.lam1 + lam P 0) / 4`.

## Main theorems

- `datumRadius_eq`, `lam_zero_lt_datumRadius`, `datumRadius_lt_lam1`, `datumRadius_nonneg`, `datumRadius_pos` — the arithmetic radius chain.

## Mathematical role

The radius arithmetic is isolated below the existence layer so initial-data norms can use the
strict radius surplus without creating an import cycle. These declarations retain their existing
names and statements after moving from `Limit/DatumRadius.lean`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
