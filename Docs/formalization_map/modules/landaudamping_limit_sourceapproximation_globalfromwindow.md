---
module_path: LandauDamping/Limit/SourceApproximation/GlobalFromWindow.lean
import_path: LandauDamping.Limit.SourceApproximation.GlobalFromWindow
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - landau-damping
  - source-approximation
  - varying-datum
  - epsilon-limit
---

# A global varying-datum family from a positive scale window

## Main definitions

None.

## Main theorems

- `exists_globalEquationFamily_of_varyingDatum_window` — zero-pad a complete varying-data class family outside its positive scale window and construct a global equation family, retaining the padded family, its all-scale horizon identification, its window and zero formulas, and its velocity, regularity, and Gevrey witnesses.

## Mathematical role

This joins the finite regularization window supplied by the source approximation to the global
varying-datum compactness interface. The returned padded family exposes the witnesses already
proved during construction so global scattering and field arguments can use one family at every
scale. Padding affects no limit at zero and introduces no new analytic estimate.

## Downstream users

The source-facing final construction wrapper.

## Deferred tasks

None.
