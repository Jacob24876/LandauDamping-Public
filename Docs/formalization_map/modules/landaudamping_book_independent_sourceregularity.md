---
module_path: LandauDamping/Book/Independent/SourceRegularity.lean
import_path: LandauDamping.Book.Independent.SourceRegularity
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
tags:
  - landau-damping
  - independent-statement
  - source-regularity
  - gevrey
---

# `LandauDamping/Book/Independent/SourceRegularity.lean`

## Main theorem

- `FiniteGevreyCoeff.integrable_poly_mul` — every polynomial frequency weight is integrable against a coefficient with finite positive-radius Gevrey square norm.
- `SourceDatum.integrable_poly_mul_coeff` proves integrability of every polynomial frequency
  weight times the zeroth source coefficient from the datum's finite Gevrey energy.
- `bracket_eq_mixedBracket_low` — identifies the independent and internal brackets in the low-order estimate.

## Source correspondence

No `alignment:` row is claimed. This is an internal regularity seam used by the coherent source
approximation, rather than an independently labelled source statement.

## Deferred tasks

None recorded by this prerequisite module.
