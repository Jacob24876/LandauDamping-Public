---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/SchwartzEquilibrium.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.SchwartzEquilibrium
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - uniqueness
  - equilibrium
  - schwartz
---

# Schwartz equilibrium horizon data

## Main theorems

- `AnalyticMomentDatum.contDiff_f0_zero_fibre_of_nat` — finite differentiability of every spatial
  mode of the zeroth equilibrium moment.
- `AnalyticMomentDatum.integrable_polynomial_fibre_sq` — arbitrary nonnegative polynomially
  weighted fibre square-integrability for every retained Schwartz moment.
- `AnalyticMomentDatum.weightedCoeffSq_polynomial_ne_top` — total mixed coefficient-square
  finiteness, obtained by collapsing the homogeneous datum's lattice sum to its zero mode.

## Mathematical role

These direct consequences of the public Schwartz datum supply the two equilibrium fields that the
low-order horizon membership construction previously copied from a reference solution.

## Compatibility notes

Source implementation pending Lean validation. No overlap or global uniqueness conclusion is
claimed by this module alone.
