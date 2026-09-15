---
module_path: LandauDamping/Gevrey/SmallDataAt.lean
import_path: LandauDamping.Gevrey.SmallDataAt
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - initial-data
  - radius-loss
  - smallness
  - r12
---

# `LandauDamping/Gevrey/SmallDataAt.lean`

## Main definitions

- `SmallDataAt` — the three fields of `SmallData` with an explicit sharp comparison radius.

## Main theorems

- `smallDataAt_lam1_iff` — the old `SmallData` predicate is exactly the full-radius specialization.
- `smallDataAt_of_smallData` — old polynomially weighted small data at `P.lam1` gives
  `SmallDataAt` at any smaller radius with the same budget.
- `smallDataAt_of_sourceBudget` — a source-radius analytic budget gives sharp small data at every
  nonnegative smaller radius.

## Mathematical role

The public datum may be measured at the advertised radius while internal estimates consume the
same family at `datumRadius`. The conversion pays one uniform absorption factor outside the finite
multi-index sum.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
