---
module_path: LandauDamping/Book/PublicAssembly/SourcePublic.lean
import_path: LandauDamping.Book.PublicAssembly.SourcePublic
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: exists_sourceConstruction_public
    status: partial
    divergence: Construction clause at the approved completion moment floor and m <= M0, with finite source data in the independent synthesis convention and explicit Hermitian symmetry in the complex coefficient convention; uniqueness, field damping, and scattering are not asserted by this constructor. Literal physical trace and PDE are derived in SourceConstructionTrace and SourceConstruction.
tags:
  - landau-damping
  - public-assembly
  - source-construction
---

# Public finite-source construction

## Main definitions

None.

## Main theorems

- `exists_sourceConstruction_public` — constructs the uniform source family at the public parameters from a sufficiently small finite physical source datum.
- `exists_sourceConstruction_public_uniform` — chooses the threshold and field witness from a numeric analytic cap before quantifying the potential and equilibrium.

## Mathematical role

This removes the internal datum-class and residual premises from the source-construction entry point.

## Downstream users

The public physical trace and Vlasov-equation wrapper.

## Deferred tasks

None.
