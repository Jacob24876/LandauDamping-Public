---
module_path: LandauDamping/Book/Independent/SourceFullCoeffContinuity.lean
import_path: LandauDamping.Book.Independent.SourceFullCoeffContinuity
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
---

# Full physical moment coefficient continuity

## Main definitions
None.

## Main theorems
- `Limit.HasMixedGevreyDecay.add`, `Limit.HasMixedGevreyDecay.const_mul_of_norm_one`, `Limit.HasMixedGevreyDecay.mono_radius_order` — closure of the pointwise mixed Gevrey class under the operations used by the canonical full coefficient.
- `Limit.SourceConstruction.exists_hasMixedGevreyDecay_fullPhysicalMomentCoeff_horizon` — one common positive envelope controls the canonical signed equilibrium-plus-sheared-profile coefficient on a construction horizon.
- `Limit.SourceConstruction.continuousOn_fullPhysicalMomentCoeff_horizon` — pointwise closed-horizon time continuity of the canonical coefficient.
- `Limit.SourceConstruction.tendsto_fullPhysicalMomentCoeff_sub_horizon` — weighted mixed-L2 coefficient differences tend to zero at half the common radius.

## Main theorems

- `Limit.SourceConstruction.exists_hasMixedGevreyDecay_fullPhysicalMomentCoeff_components` — Gevrey envelopes for the components of the retained full physical coefficient family.
