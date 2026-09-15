---
module_path: LandauDamping/Limit/EpsilonLimit/UniformField/ClassFromBounds.lean
import_path: LandauDamping.Limit.EpsilonLimit.UniformField.ClassFromBounds
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: partial
tags:
  - epsilon-limit
  - public-assembly
---

# Uniform-field class from window bounds

## Main theorems

- `regClassResidual_of_window_energy` — constructs the residual at the same solution from compact-horizon Gevrey envelopes and the energy budget.
- `regClass_of_window_energy` — constructs the complete class using the existing kernel and moment regularity hypotheses.

## Mathematical role

Packet D's same-family bridge. The energy functional is continuous on compact horizons,
so its real supremum controls each time value. The retained energy weight dominates both
Sobolev weights required by the class. No second solution family is selected.

## Compatibility notes

These are exact auxiliary statements. They do not independently prove the source theorem
or remove the need to construct source-datum approximations and equilibrium qualitative data.

## Deferred tasks

The completed Packet C+D validation and independent audit are recorded in
`_formalization/r12_cd_completion.md`.
