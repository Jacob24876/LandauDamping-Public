---
module_path: LandauDamping/Book/Independent/SourceShearContinuity.lean
import_path: LandauDamping.Book.Independent.SourceShearContinuity
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
---

# Weighted coefficient continuity

## Main definitions
None.

## Main theorems
- `eLpNorm_weightedCoeff_eq_ennMixedL2` — identifies the product-measure L2 seminorm of a weighted coefficient with its iterated mixed norm.
- `tendsto_ennMixedL2_weighted_of_dominated` — transfers pointwise coefficient convergence and a common square-integrable envelope to weighted mixed-L2 convergence.
- `tendsto_ennMixedL2_gevWeight_sub_of_uniform_decay` — uniform positive-radius mixed Gevrey decay and pointwise time continuity imply coefficient-difference convergence at half radius.

## Role
The source-construction layer supplies this theorem's common envelope from uniform Gevrey decay on a finite horizon.

## Main theorems

- `Limit.HasMixedGevreyDecay.finiteGevreyCoeff_half` — A half-radius weight is finite under a Gevrey envelope.
