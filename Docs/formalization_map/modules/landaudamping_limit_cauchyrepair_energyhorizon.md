---
module_path: LandauDamping/Limit/CauchyRepair/EnergyHorizon.lean
import_path: LandauDamping.Limit.CauchyRepair.EnergyHorizon
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - uniqueness
  - energy
  - horizon
---

# Open-horizon derivative closure for uniqueness

## Main theorems

- `continuousOn_sqXlow` — finite summation of the retained single-moment energy continuities.

- `continuousOn_sq_sobolevNormQ_of_dominated` — weighted-square energy continuity from coefficient continuity and an integrable dominating function, with no endpoint derivatives.
- `continuousOn_sq_sobolevNormQ_sub_of_dominated` — pair-difference energy continuity from the two single-solution majorants, without any pair continuity assumption.
- `eq_zero_on_Icc_of_deriv_le_mul` — continuous nonnegative energy on `[0,T]`, initially zero, with `S' ≤ K S` only on `(0,T)`, vanishes on the closed horizon.
- `sqXlow_eq_zero_on_Icc` — the same closure at the squared uniqueness functional.
- `xlowNorm_eq_zero_of_sqXlow_eq_zero` — transfer vanishing to the sum-of-norms convention.

## Mathematical role

Multiplication by `exp(-Kt)` makes the energy antitone on the closed interval. The mean-value
theorem requires derivatives only in the interior. Neither endpoint differentiability nor a
positive rate is necessary.

## Compatibility notes

Implementation is unelaborated while the user-requested build pause is active. No nonlinear
bound or endpoint continuity is silently inferred: both are explicit inputs, still to be supplied
by the horizon-indexed class assembly tracked by `MATH-R9-limit-class-membership` and
`MATH-P15a-uniqueness-assembly`. These helpers do not by themselves close R9.
