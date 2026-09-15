---
module_path: LandauDamping/Limit/RegCauchy/EnergyGevrey.lean
import_path: LandauDamping.Limit.RegCauchy.EnergyGevrey
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
tags:
  - cauchy
  - energy
  - regularized-solution
---

# Local Gevrey domination of Sobolev energy derivatives

## Main theorems

- `exists_bound_energyDeriv_of_gevBound` — derives an integrable exponential majorant for the polynomially weighted energy derivative, uniformly over a local envelope class.
- `sq_sobolevNormQ_hasDerivAt_of_gevBound` — derives the norm derivative from local Gevrey envelopes and the pointwise equation, including measurability and finiteness.
- `regProfileDifference_energy_hasDerivAt` — applies the derived domination to the actual two-scale solution difference, using the existing window-envelope outputs and each solution's equation.

## Mathematical role

Supplies the analytic differentiation step of active R10 blueprint item 9. Fixed-scale local
constants may depend on the scale and time window. The result does not demand the later
epsilon-uniform bootstrap bound. These are analytic lemmas, not new public hypotheses.

## Compatibility notes

Source implementation on 2026-09-07; Lean validation remains deferred. Instantiation at the
constructed two-scale difference and removal of the existing RegEnergyInput antecedent are
still required before the corresponding existing deferral can close.
