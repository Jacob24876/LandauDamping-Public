---
module_path: LandauDamping/Physical/SourceGlobalClassical.lean
import_path: LandauDamping.Physical.SourceGlobalClassical
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - classical-solution
  - global-existence
---

# Global endpoint regularity

## Main theorems

- `GlobalEquationFamily.contDiffOn_one_globalClassicalSolution_closed` — the same global solution is jointly C1 on every closed forward slab.
- `GlobalEquationFamily.contDiffOn_one_globalClassicalSolution_Ico` — the half-open slab required by the independent competitor class.

## Mathematical role

Choose a construction horizon beyond the requested time, apply the checked endpoint theorem,
and transport it through the existing horizon-coherence identity. The standard trace moment
budget suffices; no additional regularity assumption is introduced.

## Deferred tasks

None.
