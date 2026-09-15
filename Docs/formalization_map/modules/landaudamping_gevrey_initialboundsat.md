---
module_path: LandauDamping/Gevrey/InitialBoundsAt.lean
import_path: LandauDamping.Gevrey.InitialBoundsAt
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p01-bootstrap-quantities
tags:
  - bootstrap
  - initial-data
  - gevrey
  - landau-damping
---

# Initial bootstrap bounds at an enclosing datum radius

This module generalizes the initial energy comparison to `SmallDataAt P mu`. The sole radius
condition is `lam P 0 ≤ mu`, discharged by the generic sharp-radius norm comparison.

## Main theorems

- `Ener_eps_zero_le_at` — the initial energy is at most the `SmallDataAt` budget.
- `initial_bounds_at` — combines that estimate with `Rho_eps P rhohat 0 = 0`.

Both retain the existing `hinit` coefficient naming hypothesis. No output constant changes, and
specializing `mu` to `P.lam1` or `Limit.datumRadius P` recovers the two active callers.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
