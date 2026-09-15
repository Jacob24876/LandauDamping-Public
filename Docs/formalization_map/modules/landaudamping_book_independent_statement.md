---
module_path: LandauDamping/Book/Independent/Statement.lean
import_path: LandauDamping.Book.Independent.Statement
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: MVStatement
    status: partial
    divergence: "This is a proposition, not yet a proved comparator theorem. The public domain
      is 1/3 < s < 1, with K >= 5d+6, L >= 2d+4 and the user-approved moment budget
      max(3 floor(d/2)+7, L+floor(d/2)+2) <= m <= M0. Equilibria are real Schwartz maps.
      Analytic and Gevrey finiteness explicitly license the displayed norms; synthesis is
      required only through the displayed finite moment orders. The same constructed solution
      is required to belong to the physical uniqueness class on every finite horizon.
      Delta0 is uniform over potentials and equilibria, and epsStar and C are chosen from
      numerical parameters and an analytic norm cap before W, f0, and the perturbation."

tags:
  - independent-comparator
  - mathlib-only
  - vlasov
  - landau-damping
  - disclosure
---

# `cleanLD.tex`'s `thm:MV`, restated from scratch in Mathlib

## Main definitions

- `FiniteAnalyticCoeff` — measurability and finite displayed analytic weighted integral.
- `IsVelMomentSynthesisOn` — equilibrium moment synthesis through the stated order.
- `MVConclusion` — the four conclusions of `thm:MV` at fixed data.
- `MVStatement` — `thm:MV` itself.

## Mathematical role

Second half of R10's independent comparator statement side. Writes `thm:MV` a **second** time,
using only Mathlib, so the public claim can be audited without this project's vocabulary.

### What "from scratch" is made to mean

Three of `thm:MV`'s four displays are `L²` norms of Fourier multipliers, which need a
frequency-side representative of the function they act on. Rather than build an inversion theory,
each representative is pinned by an explicit **synthesis identity** — a single displayed formula a
reader checks by reading it. Velocity moments are pinned the same way, so
`‖e^{λ⟨∇⟩^s}(v^α u)‖` is a norm of the object the source names and of nothing else.

Because the representatives are existentially bound, the statement is invariant under any fixed
normalisation of the transform pair: a different convention scales each representative and each
norm by the same positive factor, absorbed by `δ₀`, `ε_*` and `C`. It is **not** invariant under a
`2π` in the Gevrey weight's exponent; see `Book/IndependentComparator.lean`.

## Downstream users

`LandauDamping/Book/IndependentComparator.lean` — the only module that imports both this statement
and the project's own development.

## Compatibility notes

Imports `SourceDatum` and `PhysicalCompetitor`, whose dependency closure contains only the
independent vocabulary and Mathlib. No project construction or AnalysisBase proof is imported.

## Deferred tasks

- **The clause-level comparator `Limit.thm_MV_public ⟹ IndepMV.MVStatement` is not proved.**
  E/F supplies the Fourier and moment bridges, but actual physical class membership, uniform
  construction constants, the zero-size branch and the final assembly remain in progress.
  The standing comparator and class-membership register entries remain open until these proofs
  and the combined independent audit are complete.
