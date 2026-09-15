---
module_path: LandauDamping/Physical/SourceTransportScattering.lean
import_path: LandauDamping.Physical.SourceTransportScattering
namespace: LandauDamping
dependency_layer: Kinetic
status: production
tags:
  - public-assembly
  - scattering
---

# SourceTransportScattering

## Main theorems

- `Limit.GlobalEquationFamily.finiteGevreyCoeff_scatCoeff` — Current scattering coefficients have finite independent Gevrey energy.
- `IndepMV.finiteGevreyCoeff_physicalMomentCoeff` — Degree signs preserve finite Gevrey energy.
- `IndepMV.gevMixedNorm_physicalMomentCoeff_sub` — Signed physical moment differences have exactly the internal Gevrey norm.
- `Limit.SourceConstruction.transportProfile_eq_scatteringProfile` — The actual free-transport profile equals source-normalized synthesis.
- `Limit.SourceConstruction.transportProfile_momentSynthesis` — Current coefficients synthesize every retained physical moment.

## Mathematical role

Internal assembly helpers for the independent conclusion. They add no public hypotheses. The source-normalized scattering profile uses signed raw coefficients, without the extra spatial factor required for the older unnormalized reconstruction.
