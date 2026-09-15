---
module_path: LandauDamping/Physical/FieldUniform.lean
import_path: LandauDamping.Physical.FieldUniform
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - electric-field
  - uniqueness
  - physical-side
---

# The competitor's field is bounded uniformly on the horizon

## Main theorems

- `norm_bareFieldCoeff_le_of_envelope` — the **termwise** bound: each field coefficient is
  dominated by the kernel constant times the envelope times the inverse lattice bracket, with no
  dependence on the shear parameter. The zero mode's coefficient vanishes by its own symbol
  factor.
- `tsum_norm_bareFieldCoeff_le_of_envelope` — the quantitative `l^1` field bound at an arbitrary
  coefficient field carrying a lattice envelope: three factors, the kernel's decay, the symbol's
  coordinate bound, and the envelope, with the zero mode dying by its own coordinate factor.
- `PhysicalCompetitor.exists_uniform_envelope` — the competitor's own lattice envelope, uniform
  over the horizon, the modes and the velocity frequency, with the constant bound before all
  three.
- `exists_uniform_latticeEnvelope` — the lattice envelope with the constant **linear in the class
  norm** rather than existentially quantified per function.
- `norm_physicalField_le_tsum` — the synthesis is dominated by the `l^1` norm of its coefficients,
  the lattice character being unimodular.
- `PhysicalCompetitor.exists_bound_field` — the composition at the competitor: one constant `S`,
  bound **before** the time, the shear parameter, the component and the position.

## Mathematical role

`Limit.summable_norm_bareFieldCoeff_of_memPhysHkEll` says the competitor's field coefficients are
`l^1` at each time. The FTC-Fubini route needs more: a single bound valid at every time of the
horizon, because the field multiplies the velocity gradient inside an integral that is then
integrated in time.

The upgrade is quantitative bookkeeping and nothing else. The landed qualitative proof already
runs on the lattice envelope, uniform in the velocity frequency; what this module does is keep the
envelope's constant linear in the class norm, so that
`Limit.PhysicalCompetitor.exists_bound_physHkEllNorm_physProfile` can be substituted into it. The
uniformity in the velocity frequency is what lets the envelope be read on the moving line where
`Limit.bareTrace` evaluates it, and is therefore also what makes the conclusion uniform in time.

## Interval and regime

Every `d`, `K`, `L`, `N` with `1 <= N`, `d < 2N`, `2N + 1 <= K`, `d < 2L`; every horizon
`0 <= T`. The kernel hypothesis is `cleanLD.tex`'s own decay bound. No smallness, no Gevrey,
no epsilon.

## Downstream users

`LandauDamping/Physical/ProfileDerivBound.lean`; blueprint items 19.25 and 19.30.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
