---
module_path: LandauDamping/Book/Independent/SourceDatumScale.lean
import_path: LandauDamping.Book.Independent.SourceDatumScale
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
source: cleanld
tags:
  - source datum
  - scaling
  - nonvacuity
---

# Real scalar closure of source data

## Main declarations

- `SourceDatum.const_mul_real` — scales the physical datum and every retained coefficient by the same real scalar while preserving all carrier licences.
- `sourceDatumSize_const_mul_real` — proves the exact norm identity with factor `|c|`.

## Mathematical role

This helper supports small nonzero datum construction by scalar rescaling. Coefficient energies
scale by `|c|²`; taking square roots and the finite moment sum gives exactly `|c|`.

## Deferred tasks

None.
