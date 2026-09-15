---
module_path: LandauDamping/Limit/RegCauchy/Energy.lean
import_path: LandauDamping.Limit.RegCauchy.Energy
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
tags:
  - cauchy
  - energy
  - regularized-solution
---

# Regularized Cauchy energy input

## Main definitions

- `RegEnergyInput` — closed-horizon squared-energy continuity and the interior per-moment
  derivative consumed by the finite-moment Grönwall argument; no derivative at zero is required.

## Main theorems

- `regEnergyInput_of_gevWindowRhs` — constructs the full forward energy input from the two
  existing fixed-scale Gevrey windows and the exact difference equation.

- `regProfileRhs_sub_eq_diff` — derives the split difference RHS from the two solution equations, with every summability premise supplied by the existing positive-scale class.

The local Gevrey energy derivative is now written in `EnergyGevrey.lean`. Forward-endpoint assembly and removal of `RegEnergyInput` at the construction remain pending; source is unverified.

- `reg_energy_input` — projects the derivative at one time and retained velocity moment from a
  `RegEnergyInput` hypothesis.

## Mathematical role

Makes blueprint item 23's authorized fallback explicit and typed.  The derivative is paired with
the full landed regularized difference field `diffLinMoment + diffRemMoment`; nothing is added to
`RegClass`.

## Downstream users

Blueprint item 24, `reg_cauchy_stability`.

## Compatibility notes

The existing `energyDomFun` and `sq_mixedL2Norm_hasDerivAt_of_duhamel` concern one
`regProfileRhsZero` trajectory at Sobolev order zero.  They require pointwise `EnvBound` data and
therefore do not follow from `RegClass`'s integrated Sobolev/Gevrey bounds at order `q0`.

## Deferred tasks

`MATH-P15D-energy-input` is reopened. Fixed-scale Gevrey bounds now supply the written energy
proof, including endpoint continuity; `reg_cauchy_stability` consumes the forward Grönwall
theorem. Removal of the constructed-family antecedent is being integrated. Lean verification
is deferred for the combined packet.
