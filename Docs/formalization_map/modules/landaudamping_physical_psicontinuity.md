---
module_path: LandauDamping/Physical/PsiContinuity.lean
import_path: LandauDamping.Physical.PsiContinuity
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - uniqueness
  - physical-side
  - electric-field
  - velocity-moments
---

# The profile equation's right-hand side is continuous in time, at a competitor

## Main theorems

- `analyticMomentFamilyOfSchwartz_eq_zero_of_ne` — the Schwartz equilibrium's family is supported
  on the zero mode.
- `continuous_analyticMomentFamilyOfSchwartz_freq` — each of its fibres is continuous in the
  velocity frequency.
- `PhysicalCompetitor.exists_bound_norm_physCompetitorFamily` — the competitor's coefficient is
  bounded uniformly on the horizon and in the frequency, with the constant bound before both.
- `PhysicalCompetitor.continuousOn_shearDot_gradVCoeff_time` — the background term is continuous
  in time; the homogeneous collapse turns the lattice sum into a finite sum.
- `PhysicalCompetitor.continuousOn_shearDot_dtMoment_time` — the quadratic term is continuous in
  time, by uniform convergence of the internal-mode series.
- `PhysicalCompetitor.continuousOn_physCompetitorFamily_dsProfile` — the two assembled: the
  integrand of the integral representation is continuous.

## Mathematical role

The integral representation writes the competitor's coefficient as the integral of the equation's
right-hand side. Turning that into a derivative statement — the second half of the fundamental
theorem of calculus — needs that right-hand side continuous, and that is what this module proves.

The argument is the one the constructed side already uses
(`Limit.EpsilonLimitEquationSetup.continuousOn_rhsFamily_time`), re-run under **polynomial** decay
instead of Gevrey decay. The background term collapses to a finite sum because the equilibrium's
family is supported on the zero mode. The quadratic term is a lattice series whose majorant is
**time-free**: the field coefficient's termwise bound does not see the shear parameter, which is
what the envelope's uniformity in the velocity frequency bought, and the streaming symbol is
mode-independent by `Nonlinear.dtSymbol_shift`. Every termwise continuity is an evaluation of the
coefficient field at a moving point, handled by
`LandauDamping/Physical/CoeffJointContinuity.lean`.

## Interval and regime

Every `d`, `K`, `L`, multi-index with `2 <= K`, the class floors `5d + 6 <= K`, `2d + 4 <= L`,
degree at most `L` and the Cauchy-Schwarz slack; the open horizon; every lattice and velocity
frequency. The kernel hypothesis is `cleanLD.tex`'s own decay bound. No smallness, no Gevrey, no
epsilon.

## Downstream users

`LandauDamping/Physical/CompetitorEquation.lean`; blueprint item 19.30.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
