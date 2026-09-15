---
module_path: LandauDamping/Limit/EquilibriumBridge/ThresholdMonotonicity.lean
import_path: LandauDamping.Limit.EquilibriumBridge.ThresholdMonotonicity
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - landau-damping
  - equilibrium-bridge
  - constants
---

# Threshold monotonicity

## Main definitions

None.

## Main theorems

- `KEnerAt_mono_Cstar` — the energy constant is monotone in the background coefficient.
- `epsStarAt_antitone_Cstar` — the smallness threshold is antitone in that coefficient.

## Mathematical role

These comparisons transport an analytic upper bound for the equilibrium background into a
datum-independent construction threshold.

## Downstream users

The bounded-background uniform field supplier.

## Deferred tasks

None.
