---
module_path: LandauDamping/Limit/SourceApproximation/ApproximationBudget.lean
import_path: LandauDamping.Limit.SourceApproximation.ApproximationBudget
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
---

# Quantitative budget of combined source approximation

## Main declarations

- `sourceApproximationConst`, `sourceApproximationConst_pos` — a positive constant fixed by the dimension, parameter package, and retained moment order.
- `weightedCoeffSq_sepsMoment_ne_top_at_radius` — finite retained weighted energy survives coherent smoothing.
- `sum_sqrt_weightedCoeffSq_sepsMoment_Jeps_le` — the combined cutoff and coherent smoothing cost at most that constant times the retained source-radius norm.

## Mathematical role

The estimate is uniform over `0 < eps ≤ 1` and radii between zero and `P.lam1`. It does not use
the qualitative Schwartz constants of the approximations. Coefficient representatives outside
the retained range can be replaced by zero when supplying the measurability inputs.
