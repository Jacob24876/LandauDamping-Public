---
module_path: LandauDamping/Limit/EpsilonLimit/Setup.lean
import_path: LandauDamping.Limit.EpsilonLimit.Setup
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
tags:
  - epsilon-limit
  - setup
---

# Bundled epsilon-limit hypotheses

## Main definitions

- `EpsilonLimitSetup`, `EpsilonLimitSetup.limitCurve` — bundle the landed Layer-D hypotheses and name their canonical complete-carrier limit.

## Main theorems

- `EpsilonLimitSetup.tendstoUniformly_limitCurve` — full positive-scale convergence, uniform on the fixed time horizon.

## Mathematical role

Avoids repeating the long stability parameter list throughout Layer E without adding an analytic
hypothesis.

## Downstream users

The retained moment family, inherited bounds, field convergence, and final assembly.

## Deferred tasks

None.
