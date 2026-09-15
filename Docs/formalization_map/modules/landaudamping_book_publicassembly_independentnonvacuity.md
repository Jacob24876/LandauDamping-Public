---
module_path: LandauDamping/Book/PublicAssembly/IndependentNonvacuity.lean
import_path: LandauDamping.Book.PublicAssembly.IndependentNonvacuity
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
source: cleanld
tags:
  - public-assembly
  - nonvacuity
  - gaussian
---

# Concrete nonvacuity witness

## Main declarations

- `firstIndexOne`, `oddGaussianSchwartz` — select the sole first-order velocity coordinate and multiply the inverse-dilated physical Gaussian by it.
- `oddGaussianDatum`, `oddGaussianCoeff`, `sourceDatum_oddGaussian` — build a real, homogeneous, velocity-odd Gaussian perturbation and its retained physical moment coefficients.
- `physicalInitialDatum_oddGaussian`, `hasMixedGevreyDecay_oddGaussianCoeff` — inherit all polynomial Gaussian bounds and convert them to the finite Gevrey assumptions of the source carrier.
- `oddGaussianSchwartz_neg`, `integral_oddGaussianSchwartz_eq_zero` — prove velocity oddness and the resulting vanishing velocity integral.
- `oddGaussianDatum_zeroMass`, `oddGaussianDatum_ne_zero` — prove exact zero total mass and genuine nonvanishing.
- `oneVelocity` — supplies the concrete nonzero velocity used in the point-evaluation argument.
- `concreteEquilibriumScale`, `concreteEquilibriumScale_pos` — choose the positive multiplier that places the equilibrium below the theorem's analytic cap.
- `concreteEquilibrium`, `concreteEquilibriumCoeff`, `concreteEquilibrium_ne_zero`, `concreteEquilibrium_real`, `concreteEquilibrium_synthesis`, `concreteEquilibrium_finite`, `concreteEquilibrium_norm_le` — provide a positive small Gaussian equilibrium with all public coefficient assumptions.
- `exists_nonzero_data_mvConclusion` — instantiates the full public theorem in dimension one with zero potential and concrete parameters, exhibiting nonzero equilibrium and perturbation, positive source size, zero total mass, and the complete `MVConclusion`.

## Mathematical role

This module proves that the independent public theorem has genuine admissible data. The perturbation
is spatially homogeneous, so with zero potential its electric field may vanish, but both physical
inputs are nonzero and every assumption of the public theorem is discharged explicitly.

## Deferred tasks

None.
