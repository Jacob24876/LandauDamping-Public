---
module_path: LandauDamping/Limit/EpsilonLimit/VaryingDatum.lean
import_path: LandauDamping.Limit.EpsilonLimit.VaryingDatum
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
---

# `LandauDamping/Limit/EpsilonLimit/VaryingDatum.lean`

## Main theorems

- `tendsto_xlowNorm_initial_diff_of_tendsto_datum` — convergence of retained initial data to one
  source datum implies the pairwise initial Cauchy condition used by the epsilon-limit carrier.
- `epsilonLimitSetupOf_varyingDatum` — constructs the unchanged epsilon-limit bundle from a
  varying initial datum converging in `xlowNorm`.

## Mathematical role

The compactness structure never requires every regularized solution to have exactly the same
initial datum. Exact equality was only a sufficient condition used by the earlier constructor.
This module exposes the more general convergence interface needed for coherent source
approximations.

## Interval and regime

Both regularization scales approach zero through positive values. Measurability and finiteness are
required only on `multiIndexLeDeg d (Nat.floor P.m)`, the range read by `xlowNorm`.

## Deferred tasks

None.
