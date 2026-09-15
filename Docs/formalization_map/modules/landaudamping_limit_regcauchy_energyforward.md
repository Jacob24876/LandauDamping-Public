---
module_path: LandauDamping/Limit/RegCauchy/EnergyForward.lean
import_path: LandauDamping.Limit.RegCauchy.EnergyForward
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
tags:
  - cauchy
  - energy
  - regularized-solution
  - horizon
---

# Forward-horizon regularized energy closure

## Main theorems

- `regProfileDifference_energy_continuousOn` — proves closed-horizon continuity of the actual
  two-scale difference energy from the regularized solutions' local Gevrey envelopes.
- `sqXlow_le_gronwallBound_forward` — retains the exact existing forced Grönwall conclusion while
  requiring energy differentiation and the differential inequality only at interior positive
  times.

## Mathematical role

This is the endpoint correction for active R10 blueprint item 9. Polynomial Sobolev weights are
absorbed into a positive Gevrey radius to obtain one integrable exponential dominator on each
fixed horizon. The forced Grönwall argument then uses an integrating factor on the closed interval,
so continuity replaces the stronger and unavailable two-sided derivative at time zero.

## Compatibility notes

The source bodies were implemented on 2026-09-07 under the requested combined-packet validation
pause. The declarations introduce no analytic licence and do not require constants uniform in the
regularization scale. The page remains partial until the parent module connects the positive-time
difference derivative and split right-hand side at the existing construction site and the combined
Lean validation pass succeeds.
