---
module_path: LandauDamping/Limit/EpsilonLimit/InstanceUniform.lean
import_path: LandauDamping.Limit.EpsilonLimit.InstanceUniform
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - inhabitation
  - r8
  - constants
  - reg-class
---

# `LandauDamping/Limit/EpsilonLimit/InstanceUniform.lean`

## Main results

2026-09-07 correction: this constructor now consumes original-parameter numerical
data. The numerical trace range is `d / 2 + 2`, and the qualitative range is
`max (floor P.m) (d / 2 + 2)`. Its explicit trace-order condition makes both retained
subranges. Source changes are not yet elaborated.

- `RegClassQual` — the two fields of `Limit.RegClassResidual` that are neither numerical nor consequences of the top-range Gevrey finiteness: `hf0`, `hf0meas`. Neither mentions the class constant `M`, and both are statements about the equilibrium datum `S.f0`.
- `hfin_of_hfinTop` — `Limit.RegClassResidual.hfin` is free once the top-range Gevrey finiteness is in hand: the Gevrey conjunct by restriction, the bare Sobolev conjunct by `Limit.sobolevWeight_le_sobolevGevreyWeight` at `p_mid ≤ σ + 1` fed to `weightedCoeffSq_mono_weight`.
- `regClassResidual_of_qual` — the residual from those two, plus the construction's own output (`hbconj`, `hfinTop`), the six numerical bounds, and the three fields `Limit/RegLicence/QualFibre.lean` reads off `hfinTop` alone (`hL2`, `hL2Top`, `hl1L2`).
- `exists_regClassFamily_uniform_of_classes` — a scale-indexed family of regularized solutions which is a `Limit.RegClass` on P14's closure window at the **single** constant `Limit.regUniformConst`, at **every** horizon; its equilibrium-only qualitative class and analytic side conditions are derived internally, and it additionally exports the order-`0` conjugate symmetry, the order-`0` fibre smoothness and the horizon-uniform Gevrey envelope of the profile and of its right-hand side.

## Mathematical role

One scale-independent constant supplies the class's numerical fields from retained energy
at `P`. The equilibrium-only `RegClassQual` antecedent is now discharged inside the
constructor using `GevData.hf0gev` for weighted finiteness and `MomentData.hf0contAll` for
measurability. The positive scale-window connection remains.

## Compatibility notes

**Corrected 2026-09-10 by the R10 global/public assembly packet, in two ways, both strict
strengthenings.** (1) The horizon is quantified *inside* the returned scale family, not outside
it: the numerical budget supplied by `Limit.exists_regProfileSolution_uniformNumerical_of_classes`
already has the form "for every horizon, at one and the same solution", so one family carries the
class on every horizon. That is what lets the R10 global assembly build every integer horizon
from a single scale family, hence prove cross-horizon agreement of the limiting representatives
instead of assuming it. (2) Three conclusions the construction already produced and this
theorem discarded are now exported: order-`0` conjugate symmetry, order-`0` fibre smoothness,
and the horizon-uniform Gevrey envelope threaded up from
`Limit.exists_globalData_of_classes` through `Limit.exists_regProfileSolution_enerBudget_of_classes`
and the two `Limit/RegLicence/Numerical.lean` constructors. The Gevrey envelope is what makes
`Limit.regEnergyInput_of_gevWindowRhs` available at pairs, hence what lets the window interface
`Limit.LocalScaleEpsilonLimitSetup` drop the pair licence and the pair energy input as fields.


The internal trace condition `d / 2 + 2 ≤ floor P.m` follows from the unchanged public moment
budget. The family is padded outside the closure window without claiming initial pinning or
class membership there. No public theorem is declared unconditional by this module.

## Deferred tasks

`MATH-R8-epsilonlimitsetup-uniform-regclass`, `MATH-P15D-regclass-globaldata`, and
`DEC-P23-headline-licences` track the remaining connections. Lean verification is deferred.
