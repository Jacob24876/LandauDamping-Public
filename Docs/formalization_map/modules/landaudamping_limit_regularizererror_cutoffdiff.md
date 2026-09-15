---
module_path: LandauDamping/Limit/RegularizerError/CutoffDiff.lean
import_path: LandauDamping.Limit.RegularizerError.CutoffDiff
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - regularizer
  - epsilon-limit
  - cutoff
alignment:
  - label: lem:P15-reg-error
    declaration: Pieps_sub_one_xlow_le
    status: partial
    divergence: The Lean statement makes explicit the per-index finiteness of the Gevrey weighted square; without it `ENNReal.toReal` assigns junk value zero to infinite energy and the displayed real-norm estimate is false.
---

# Mode-cutoff regularizer error

## Main definitions
None.

## Main theorems
- `sobolevWeight_le_of_Pieps_ne_one` — outside the cutoff, the Sobolev weight gains the spectral-gap power.
- `Pieps_sub_one_xlow_le` — the mode cutoff converges to one in `X_low` at rate `epsilon ^ nuOf P q0`.

## Mathematical role
Supplies the spatial-frequency cutoff half of the regularizer error in `lem:P15-reg-error`.

## Downstream users
The combined `Jeps - I` estimate and regularized Cauchy stability.

## Compatibility notes
The explicit finiteness hypothesis is satisfied by the commissioned regularized solution class and prevents the real-valued norm's documented infinite-mass junk branch.

## Deferred tasks
None.
