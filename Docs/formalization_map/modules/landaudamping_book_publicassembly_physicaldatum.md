---
module_path: LandauDamping/Book/PublicAssembly/PhysicalDatum.lean
import_path: LandauDamping.Book.PublicAssembly.PhysicalDatum
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: thm_MV_public_global_physical
    status: partial
    divergence: >-
      The conclusion is `Limit.thm_MV_public_global`'s, copied character for character with the
      abstract datum family replaced by `Limit.physCompetitorFamily h_in`, so every divergence
      recorded for that theorem is inherited. In particular, both quantitative clauses require
      a positive budget although the source's exact norm may be zero, and the scattering witness
      is chosen inside that budget quantifier (`MATH-R12-zero-smallness-source`). The exponent
      range and approved moment floor agree with the current source.
      What this theorem removes is the datum-side abstraction: the initial perturbation is a
      literal physical `h_in` satisfying `Limit.PhysicalInitialDatum`, whose own three differences
      from the source's displayed datum functional (the sharp Sobolev weight, the all-order moment
      range, the per-mode reading) are inherited from Layer C. The **equilibrium** half of the two
      datum bundles (`hf0env`, `hf0mono`, `hf0gev`) is still carried as a hypothesis; the two
      purely regularity equilibrium fields are discharged here. **Two non-vacuity gaps that this
      theorem inherits rather than introduces**: no declaration in the repository witnesses
      `hf0env`/`hf0gev` at a concrete equilibrium (`MATH-R10-equilibrium-envelope-nonvacuity`),
      and the landed nondegenerate datum witness is spatially homogeneous with nonzero velocity
      integral, so it does not meet clause 4's `f_in 0 0 0 = 0` — the scattering clause is
      reached by no landed witness.
tags:
  - datum-bridge
  - public-assembly
  - main-theorem
---

# The datum bridge, Layer E — the headline at a literal physical `h_in`

## Main theorems

- `thm_MV_public_global_physical` — **the four public clauses, quantified over a literal physical
  initial perturbation** instead of over an abstract coefficient family.

## Mathematical role

`Limit.thm_MV_public_global` quantifies its datum over an abstract coefficient family plus
`Limit.MomentData` and `Limit.GevData`; that is the boundary `MATH-R10-datum-physical-bridge`
records. This theorem has the same conclusion at the datum family
`Limit.physCompetitorFamily h_in`, quantified over `h_in` with `Limit.PhysicalInitialDatum`. The
constants `K_F`, `eps_*`, `C_G` and the scattering constant are still bound before the datum,
which is the source's own quantifier order.

## Compatibility notes

`Limit.thm_MV_public_global` is untouched; this is a theorem alongside it, not a replacement.

## R12 zero-smallness endpoint disclosure (2026-09-13)

The source-to-internal smallness conversion currently assumes a strictly positive budget eps0. A physical source datum may have zero displayed norm, so that endpoint is not covered; this inherited omission is tracked by MATH-R12-zero-smallness-source for Packet F.
