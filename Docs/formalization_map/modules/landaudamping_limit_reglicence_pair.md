---
module_path: LandauDamping/Limit/RegLicence/Pair.lean
import_path: LandauDamping.Limit.RegLicence.Pair
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - cauchy
  - regularized-solution
  - cancellation
  - finite-support
---

# Regularized pair licences

## Main definitions
- `RegDiffLicense` — the ten shear-summability slots and mixed cancellation licence needed by the regularized difference equation and its low-norm estimate.

## Main theorems
- `regDiffLicense_of_class` — derives the entire pair licence from the two single-solution `RegClass` bundles at positive regularization scales.

## Mathematical role
Packages the analytic side conditions used by `diff_hasDerivAt_moment`, `shearDot_dtMoment_split`, and the exact top-order cancellation for a pair of regularized profiles.

## Downstream users
The regularized linear difference estimate and regularized Cauchy stability.

## Compatibility notes
Blueprint item 18 is an exact helper with no source label. Slot-by-slot, the structure contains the five `s` families and three `r` families of `diff_hasDerivAt_moment`, the top and low families of `shearDot_dtMoment_split`, and the mixed licence `CancelLicense q0 t (fieldCoeff eps W (S.a t 0) t) (Seps eps ((S.a t - S'.a t) alpha))`. The constructor derives all ten shear slots from finite regularized field support and derives cancellation from the class's descended weighted-`L2` data; it assumes no pair-level licence.

## Deferred tasks
None.

## Main pair helper declarations

- `RegClass.hfin_one`, `RegClass.hL2_one`, `regDiff_measFibre`, `regDiff_integrable_one`, `regDiff_fin_one` — one-derivative finiteness and difference-family closure used to build a pair licence.
