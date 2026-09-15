---
module_path: LandauDamping/Book/Independent/SourceZero.lean
import_path: LandauDamping.Book.Independent.SourceZero
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
tags:
  - finite-source
  - exact-zero
  - nonvacuity
---

# Exact zero finite source data

## Main theorems

- `SourceDatum.eq_zero_of_sourceDatumSize_eq_zero` — a finite source datum with exact source size zero vanishes pointwise.

## Mathematical role

This separates the exact-zero branch of the source theorem from estimates whose auxiliary budget
is required to be positive. The proof uses the retained zeroth coefficient and the existing
source synthesis identity; it adds no source hypothesis.

## Downstream users

The final independent public theorem's exact-zero smallness branch.

## Deferred tasks

None.
