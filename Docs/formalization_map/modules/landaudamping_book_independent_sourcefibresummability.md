---
module_path: LandauDamping/Book/Independent/SourceFibreSummability.lean
import_path: LandauDamping.Book.Independent.SourceFibreSummability
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
source: cleanLD-datum-construction
tags:
  - landau-damping
  - source-datum
  - mixed-norm
  - gevrey
  - summability
---

# `LandauDamping/Book/Independent/SourceFibreSummability.lean`

## Main theorem

- `FiniteGevreyCoeff.lintegral_eLpNorm_fibre_le_weighted_and_ne_top` — quantitative discrete Cauchy--Schwarz control of the unweighted fibre sum by the weighted mixed `L2` norm, with a finite majorant.
- `FiniteGevreyCoeff.lintegral_eLpNorm_fibre_ne_top` — the finiteness projection of that quantitative estimate.
- `bracket_eq_mixedBracket_fibre` — identifies the independent and internal mixed brackets on a fibre.
- `latticeBracket_le_mixedBracket_fibre` — bounds the lattice bracket by the full mixed bracket.

## Mathematical role

The proof extracts a lattice exponential from the mixed Gevrey weight and applies discrete
Cauchy--Schwarz. This supplies the exact mixed norm needed by Minkowski in the literal source
synthesis bridge, using only the existing coefficient finiteness and positive radius/exponent.

## Deferred tasks

None.
