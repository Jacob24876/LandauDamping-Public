---
module_path: LandauDamping/Limit/SourceApproximation/VaryingWindow.lean
import_path: LandauDamping.Limit.SourceApproximation.VaryingWindow
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
---

# Totalizing the varying-data scale window

## Main declarations

- `RegClass.residual` — project the established class into the older residual-taking interface.
- `exists_padded_regClassFamily_of_window` — extend a family on a positive scale window by the zero profile, preserving its equilibrium, one class constant on every horizon, regularity, moment coherence, conjugate symmetry, and Gevrey windows.

## Mathematical role

The initial coefficients may vary with scale. The construction is unchanged on its window;
outside the window it vanishes. Hence this extension leaves all limits at zero scale unchanged.
The class constant is transported from the window endpoint, without enlarging it or choosing
a different family for different horizons.
