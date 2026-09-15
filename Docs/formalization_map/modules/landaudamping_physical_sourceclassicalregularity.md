---
module_path: LandauDamping/Physical/SourceClassicalRegularity.lean
import_path: LandauDamping.Physical.SourceClassicalRegularity
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - classical solution
  - joint regularity
  - global construction
---

# Joint regularity of the constructed physical solution

## Main theorems

- `EpsilonLimitEquationSetup.continuousOn_physicalField_closed` — proves joint time-position continuity of every physical-field component through both horizon endpoints.
- `EpsilonLimitEquationSetup.contDiffAt_one_classicalSolution` — adds the smooth equilibrium to the reconstructed perturbation and proves joint `C¹` regularity at every interior horizon point.
- `GlobalEquationFamily.contDiffAt_one_globalClassicalSolution` — transfers the local horizon result to the single global physical solution at every positive time.
- `GlobalEquationFamily.contDiffOn_one_globalClassicalSolution` — packages the preceding result on the positive-time slab.

## Mathematical role

The module upgrades the existing derivative-level global Vlasov statement to an actual joint
`C¹` statement at positive times. Horizon overlap makes this a property of the one global solution,
independent of the horizon selected around the point.

## Deferred tasks

None.
