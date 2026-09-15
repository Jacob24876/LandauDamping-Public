---
module_path: LandauDamping/Book/PublicAssembly/PhysicalTrace.lean
import_path: LandauDamping.Book.PublicAssembly.PhysicalTrace
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: exists_publicGlobalVlasovSolution_physical
    status: partial
    divergence: >-
      The initial-datum display is now the source's own, character for character —
      `F(0,x,v) = f0(v) + h_in(x,v)` with `f0` the literal Schwartz equilibrium and `h_in` the
      literal smooth periodic perturbation, at **every** position and velocity — so neither
      summand is a coefficient reconstruction any more. Everything else is inherited unchanged
      from `Limit.exists_publicGlobalVlasovSolution_physicalEquilibrium`: the narrowed exponent
      range `s` in the open interval `(1/3,1)`, the strengthened moment order `m ≥ 3⌊d/2⌋ + 7`, the
      single horizon family, and the carried equilibrium bundles. The equilibrium is read at
      `Limit.velocityDilate f0`, which by `Limit.velocityDilate_surjective` relabels the
      equilibrium binder and restricts no class of equilibria. The datum hypothesis is
      `Limit.PhysicalInitialDatum`, whose own three differences from the source's displayed datum
      functional (the sharp Sobolev weight `⟨k,η⟩^r`, the all-order velocity-moment range, the
      per-mode reading) are inherited from Layer C. The equilibrium half of the two datum bundles
      (`hf0env`, `hf0mono`, `hf0gev`) is still carried as a hypothesis — that is R3's bridge.
      The conclusion carries the existence and everywhere-Vlasov clauses only; the field-damping
      and scattering clauses are `Limit.thm_MV_public_global_physical`'s. **One non-vacuity gap
      inherited rather than introduced**: no declaration in the repository witnesses `hf0env` or
      `hf0gev` at a concrete equilibrium (`MATH-R10-equilibrium-envelope-nonvacuity`).
tags:
  - datum-bridge
  - public-assembly
  - main-theorem
---

# The public global theorem with both summands of its initial trace literal

## Main theorems

- `exists_publicGlobalVlasovSolution_physical` — **the source's initial-datum display, verbatim**:
  a classical solution whose datum is `f0(v) + h_in(x,v)` at every position and velocity, together
  with the everywhere Vlasov equation.

## Mathematical role

`Limit.exists_publicGlobalVlasovSolution_physicalEquilibrium` (2026-09-11) put the source's own
`f0(v)` in the equilibrium summand of the initial-trace clause; the perturbation summand stayed a
coefficient reconstruction, which is what `MATH-R10-datum-physical-bridge` recorded. Reading that
clause at the datum family `Limit.physCompetitorFamily h_in` and rewriting with
`Limit.profileReconstruction_physCompetitorFamily_zero_eq` makes it `h_in x v`, so the whole
display is the source's.

## Compatibility notes

`Limit.exists_publicGlobalVlasovSolution` and its physical-equilibrium variant are untouched; this
is a theorem alongside them. The four-clause headline at a literal datum is
`Limit.thm_MV_public_global_physical` (`Book/PublicAssembly/PhysicalDatum.lean`), which keeps the
coefficient-spelled trace because it copies `Limit.thm_MV_public_global`'s conclusion verbatim.
