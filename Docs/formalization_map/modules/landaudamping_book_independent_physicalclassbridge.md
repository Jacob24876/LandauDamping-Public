---
module_path: LandauDamping/Book/Independent/PhysicalClassBridge.lean
import_path: LandauDamping.Book.Independent.PhysicalClassBridge
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
tags:
  - uniqueness
  - comparator
  - physical-class
---

# Independent physical-class bridge

## Main theorems

- `multiIdx_eq_multiIndexLeDeg`, `physicalMeasure_eq_physProdMeasure`, `physicalMoment_eq_physMoment` — the carriers agree.
- `memPhysicalHkEll_iff`, `physicalHkEllNorm_eq_physHkEllNorm` — the independent and project classes and norms agree.
- `PhysicalHkEllTrajectory.limit_mem_class`, `PhysicalHkEllTrajectory.limit_norm_continuous` — independent trajectory licences in project vocabulary.

## Mathematical role

This connects Packet F item 50's source-facing physical class to the existing uniqueness API.

## Downstream users

The physical competitor comparator and final theorem assembly.

## Deferred tasks

None.
