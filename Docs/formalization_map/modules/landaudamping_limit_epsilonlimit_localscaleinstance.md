---
module_path: LandauDamping/Limit/EpsilonLimit/LocalScaleInstance.lean
import_path: LandauDamping.Limit.EpsilonLimit.LocalScaleInstance
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - r10
  - inhabitation
  - constants
---

# `LandauDamping/Limit/EpsilonLimit/LocalScaleInstance.lean`

## Main theorems

- `exists_localScaleEpsilonLimitSetup_of_classes` -- `Limit.LocalScaleEpsilonLimitSetup` from the admissible classes, at every horizon at once and from one scale family.

## Mathematical role

`Limit.exists_regClassFamily_uniform_of_classes` produces one scale family carrying the analytic
class on the window at **every** horizon, together with the initial pinning, order-`0` conjugate
symmetry and smoothness, and the horizon-uniform Gevrey envelope. That is exactly the field list
of `Limit.LocalScaleEpsilonLimitSetup`, so the bundle is assembled with no further analysis.

The horizon is a parameter of the *returned function*, not of the existential. That is what
makes the horizon family of `Limit/EpsilonLimit/GlobalAssembly.lean` coherent: two horizons'
limiting representatives are limits of the same net.

## Downstream users

`Limit/EpsilonLimit/GlobalInstance.lean`.

## Deferred tasks

Inherits the disclosed antecedents of `Limit.exists_regClassFamily_uniform_of_classes`:
`MATH-R8-epsilonlimitsetup-uniform-regclass`, `MATH-P15D-regclass-globaldata`,
`DEC-P23-headline-licences`.
