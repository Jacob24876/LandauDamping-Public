---
module_path: LandauDamping/Physical/SourceGaussianSynthesis.lean
import_path: LandauDamping.Physical.SourceGaussianSynthesis
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
---

# Synthesis of Gaussian-cutoff source moments

## Main declarations

- `IsMixedSynthesis.gaussianCutoff` — heat convolution of each integrable coefficient fibre synthesizes the physical Gaussian cutoff.
- `SourceDatum.gaussianCutoff_moment_synthesis` — this identity applies to every retained source moment.

## Mathematical role

Gaussian multiplication commutes with physical velocity moments. Its common factor can be
pulled out of the source lattice sum after the exact inverse-transform identity is applied to
each mode. Positive source Gevrey radius supplies the required fibre integrability.
