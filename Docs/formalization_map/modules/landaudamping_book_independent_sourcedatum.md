---
module_path: LandauDamping/Book/Independent/SourceDatum.lean
import_path: LandauDamping.Book.Independent.SourceDatum
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
source: cleanLD.tex
---

# `LandauDamping/Book/Independent/SourceDatum.lean`

## Main declarations

- `FiniteGevreyCoeff` — measurable mixed coefficient with finite source-weighted `ENNReal`
  square integral.
- `IsMomentSynthesisOn` — the independent synthesis identity restricted to `|alpha| ≤ N`.
- `SourceDatum` — smooth real periodic physical datum with pinned retained coefficients.
- `sourceDatumSize`, `sourceDatumSize_nonneg` — its finite retained source functional and
  nonnegativity.

## Mathematical role

This is the public source carrier used before coherent physical approximation. Coefficient
synthesis and finiteness are required only on `multiIdx d m`; no all-order frequency-side
regularity is included.

## Deferred tasks

None.
