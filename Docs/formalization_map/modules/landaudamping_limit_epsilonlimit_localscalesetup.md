---
module_path: LandauDamping/Limit/EpsilonLimit/LocalScaleSetup.lean
import_path: LandauDamping.Limit.EpsilonLimit.LocalScaleSetup
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - r10
  - reg-class
  - interface
---

# `LandauDamping/Limit/EpsilonLimit/LocalScaleSetup.lean`

## Main definitions

- `LocalScaleEpsilonLimitSetup` -- the epsilon-limit data with every analytic licence asked on a punctured scale window only.
- `LocalScaleEpsilonLimitSetup.padSolution` -- the vanishing profile at the bundle's own equilibrium, at an arbitrary scale.
- `LocalScaleEpsilonLimitSetup.paddedFamily` -- the scale family totalized outside the window.
- `LocalScaleEpsilonLimitSetup.toEpsilonLimitEquationSetup` -- the landed bundle, from window-only licences.

## Main theorems

- `LocalScaleEpsilonLimitSetup.epsMax_mem`, `LocalScaleEpsilonLimitSetup.hf0vel`, `LocalScaleEpsilonLimitSetup.hf0hom` -- the window's right endpoint is in the window; the shared equilibrium names velocity moments and is spatially homogeneous.
- `LocalScaleEpsilonLimitSetup.padSolution_a`, `LocalScaleEpsilonLimitSetup.padSolution_a_apply`, `LocalScaleEpsilonLimitSetup.padSolution_f0` -- the padding solution vanishes identically and carries the prescribed equilibrium.
- `LocalScaleEpsilonLimitSetup.paddedFamily_of_mem`, `LocalScaleEpsilonLimitSetup.paddedFamily_of_not_mem`, `LocalScaleEpsilonLimitSetup.paddedFamily_f0`, `LocalScaleEpsilonLimitSetup.paddedFamily_a_of_mem`, `LocalScaleEpsilonLimitSetup.paddedFamily_a_of_not_mem` -- the two branches of the padded family.
- `LocalScaleEpsilonLimitSetup.paddedFamily_class`, `LocalScaleEpsilonLimitSetup.paddedFamily_gev`, `LocalScaleEpsilonLimitSetup.paddedFamily_energy`, `LocalScaleEpsilonLimitSetup.paddedFamily_rhs_intervalIntegrable` -- the class, the Gevrey window, the pair energy input and the right-hand side's interval integrability at *every* positive scale of the padded family.
- `LocalScaleEpsilonLimitSetup.toEpsilonLimitEquationSetup_S`, `LocalScaleEpsilonLimitSetup.toEpsilonLimitEquationSetup_W`, `LocalScaleEpsilonLimitSetup.toEpsilonLimitEquationSetup_T`, `LocalScaleEpsilonLimitSetup.toEpsilonLimitEquationSetup_q0`, `LocalScaleEpsilonLimitSetup.toEpsilonLimitEquationSetup_M`, `LocalScaleEpsilonLimitSetup.toEpsilonLimitEquationSetup_C_W`, `LocalScaleEpsilonLimitSetup.toEpsilonLimitEquationSetup_gamma`, `LocalScaleEpsilonLimitSetup.toEpsilonLimitEquationSetup_N` -- the bundle's scalar fields are the given ones, definitionally.
- `LocalScaleEpsilonLimitSetup.toEpsilonLimitEquationSetup_f0`, `LocalScaleEpsilonLimitSetup.toEpsilonLimitEquationSetup_a_of_mem`, `LocalScaleEpsilonLimitSetup.toEpsilonLimitEquationSetup_conj` -- the equilibrium, the in-window coefficient family, and order-`0` conjugate symmetry at every scale.

## Mathematical role

This is the compactness interface, corrected: regularity and energy licences at arbitrarily
large regularization scales are absent from the source and unnecessary, and the construction
does not produce them. Every conclusion and every representative of the landed bundle is
unchanged, because the padded family agrees with the given one on the window and every consumer
lives on the `eps -> 0` filter.

## Compatibility notes

The structure carries a Gevrey-window field `hgev` where the R10 blueprint listed the pair
licence `L` and the pair energy input `henergy`. That is a simplification, not an addition:
`Limit.regDiffLicense_of_class` derives `L` from two classes and
`Limit.regEnergyInput_of_gevWindowRhs` derives `henergy` from two classes plus two Gevrey
windows, so `hgev` carries both -- *including* at the mixed pairs the landed bundle demands,
which no window-restricted `henergy` field could supply.

## Deferred tasks

None of its own. The disclosed antecedents of the construction that fills it travel with
`Limit.exists_localScaleEpsilonLimitSetup_of_classes`.
