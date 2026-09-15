---
module_path: LandauDamping/Book/Independent/SourceLp.lean
import_path: LandauDamping.Book.Independent.SourceLp
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
source: cleanLD.tex
---

# `LandauDamping/Book/Independent/SourceLp.lean`

## Main declarations

- `SourceDatum.integrable_of_memLp_moments` — physical `L²` moments through an admissible trace
  order imply integrability of the physical datum.
- `SourceDatum.memLp_moment` — every retained independent moment synthesizes an `L²` function on
  the physical source box at positive Gevrey radius and exponent.
- `SourceDatum.integrable` — enough retained moments imply physical integrability of the datum.

## Mathematical role

These declarations complete the measure-theoretic source integrability argument. The proof uses
literal inverse velocity slices, the exact `(0,2π]^d` position-box factor, lattice Minkowski, and
the source's pointwise mixed synthesis identity.

## Remaining packet work

None in this module.
