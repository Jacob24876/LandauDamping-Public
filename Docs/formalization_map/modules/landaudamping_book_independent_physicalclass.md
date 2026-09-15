---
module_path: LandauDamping/Book/Independent/PhysicalClass.lean
import_path: LandauDamping.Book.Independent.PhysicalClass
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
tags:
  - uniqueness
  - physical-class
  - independent-statement
---

# Independent physical uniqueness class

## Main definitions

- `physicalMeasure`, `physicalMoment` — the physical cylinder measure and velocity moments.
- `MemPhysicalHkEll`, `physicalHkEllNorm`, `physicalHkEllDistance` — the finite physical Sobolev class, its displayed size, and its derivative-difference size.
- `ContinuousPhysicalHkEllOn` — actual function-space continuity on a time set.
- `PhysicalHkEllTrajectory` — class membership together with periodicity, reality, and genuine velocity integrability.

## Main theorems

- `abs_eLpNorm_toReal_sub_le` — private `L²` reverse-triangle helper used by the finite physical norm.
- `physicalHkEllNorm_reverse_triangle` — the scalar norm difference is bounded by the derivative-difference size.
- `ContinuousPhysicalHkEllOn.norm_continuous` — the packaged continuity implies continuity of the displayed scalar norm.

## Mathematical role

This is the independent vocabulary for the `H^K_L` uniqueness class in `cleanLD.tex`. It is the
first bounded part of Packet F item 50 and does not import the project's physical or limit APIs.

## Downstream users

The independent physical competitor and the final theorem comparator.

## Deferred tasks

None.
