---
module_path: LandauDamping/Limit/EpsilonLimit/Nonvacuous.lean
import_path: LandauDamping.Limit.EpsilonLimit.Nonvacuous
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - inhabitation
  - r8
---

# `EpsilonLimitSetup` is not an empty type

## Main theorems

- `mixedCoeffUncurry_zero_fun`, `xlowNorm_zero_fun`, `xmidNorm_zero_fun`, `gevreyNormB_zero_fun`, `l1L2Norm_zero_fun`, `S3RegX_zero_fun`, `sobolevMulCoeff_zero_fun`, `coeffPairing_zero_left` — values of the P15 functionals at the vanishing coefficient field.
- `regClassResidual_zero` — the fourteen residual class clauses at the vanishing profile, with `M = 0` (the two `S3` clauses left the residual on 2026-09-05 and are supplied at the call site from `S3RegX_zero_fun`; `hint` was deleted from the residual the same day — see `MATH-P15D-regclass-globaldata`).
- `regEnergyInput_zero` — the energy-differentiation input at a vanishing pair.
- `regProfileRhs_eq_zero_of_zero_solution` — the regularized right-hand side vanishes along a vanishing solution, read off the equation by uniqueness of the derivative.
- `nonempty_epsilonLimitSetup`, `nonempty_epsilonLimitEquationSetup` — the bundles are inhabited.

## Mathematical role

Settles the strict half of `MATH-R8-epsilonlimitsetup-inhabitation`: the field lists of
`Limit.EpsilonLimitSetup` and `Limit.EpsilonLimitEquationSetup` are jointly satisfiable, so no
theorem quantified over one of them is vacuous in the logical sense — which is the one thing
`#print axioms` and `scripts/check_axioms.py` structurally cannot see.

## Compatibility notes

**Degenerate by design, and it must be read that way.** The witness is the vanishing profile at the
vanishing potential and the vanishing equilibrium, with `q0 = d + 1`, `C_W = gamma = 1` and
`M = 0`; every quantity it bounds is zero. It is the exact analogue of
`Limit.scatteringData_zero`, and `run_acceleration.md` §7 records twice that an all-zero inhabitant
is how an inhabitation claim becomes worthless.

The mathematically substantive inhabitation is
`Limit.exists_epsilonLimitEquationSetup_of_classes` (`Limit/EpsilonLimit/Instance.lean`), which
builds the bundle at the constructed regularized solutions of `eq:reg-profile`. That one remains
conditional on the epsilon-uniform `Limit.RegClassResidual`; see that module's page. **Nothing here
discharges it, and no headline may cite this module as evidence that the epsilon-limit results are
unconditional.**

## Downstream users

None yet. Its role is the consistency check, filed where the register asks for it.

## Deferred tasks

None. The substantive residual is tracked on
`Docs/formalization_map/modules/landaudamping_limit_epsilonlimit_instance.md`.
