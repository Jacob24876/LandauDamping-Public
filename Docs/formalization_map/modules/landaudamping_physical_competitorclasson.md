---
module_path: LandauDamping/Physical/CompetitorClassOn.lean
import_path: LandauDamping.Physical.CompetitorClassOn
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
source: cleanld
tags:
  - uniqueness
  - physical-side
alignment:
  - label: thm:MV
    declaration: exists_unregClassOn_of_physicalCompetitor
    status: partial
    divergence: >-
      The class is returned at a horizon `T' < T`, not at `T`: `Limit.UnregClassOn.htime` asks for
      coefficient continuity on the closed horizon and nothing in the competitor bundle connects
      `F T` to `F t` for `t < T`, because `cleanLD.tex` asserts `C¹` only on the half-open
      `[t₁, t₂)`. The equilibrium family is `analyticMomentFamilyOfSchwartz (velocityDilate f⁰)`
      rather than `analyticMomentFamilyOfSchwartz f⁰`, and the coefficient family is
      `Limit.physCompetitorFamily` (the moment coefficient times `ν_d·(−1)^{|α|}`) rather than
      `Limit.physMomentCoeff`. Three further binders the source's sentence does not name are
      added — the `L`-floor budget `n + 2 ≤ L` with its Cauchy–Schwarz slack, admissibility of
      `q₀ = d + 1`, and an `AnalyticMomentDatum` for the equilibrium — none of which constrains
      the competitor.
---

# Blueprint item 19.32 — an arbitrary physical competitor is a horizon class member

## Main theorems

- `exists_unregClassOn_of_physicalCompetitor` — **item 19's headline**: from
  `Limit.PhysicalCompetitor`, the source's own classical-solution hypotheses with no coefficient
  vocabulary in them, a genuine `Limit.UnregProfileSolutionOn` together with a
  `Limit.UnregClassOn` for it, at every horizon `T' < T`.

## Mathematical role

Every field is a landed Layer C/D item: `hvel` is item 19.29, `hmeas` item 19.17, `heqn` item
19.30, `hbconj` item 19.18, `hareg` item 19.19, `hS3`/`hS3mid` item 19.20, `hL2`/`hfin` items
19.21/19.22, `hbound` item 19.23 with the horizon-uniform class-norm bound, `htime` the
left-endpoint-inclusive Lipschitz bound. The `f0` fields come from the equilibrium's own
`Limit.AnalyticMomentDatum`.

The size constant `M` is `max` of the competitor's and the equilibrium's, both bound **before**
the time.

## Interval and regime

Every `d`, `K`, `L`, `n`, `T`, and every `T' < T`, at the class floors `physClassFloorK d ≤ K`,
`physClassFloorL d ≤ L`, with the `L`-floor budget `n + 2 ≤ L` and `d < 2(L − (n+2))` that item
19.19 forces (Finding M1 row 3). No smallness and no Gevrey radius on the competitor side.

## Downstream users

Item 20 of `_formalization/r10_physical_uniqueness.blueprint.md` — the public uniqueness clause.

## Deferred tasks

- The horizon restriction `T' < T` closes `MATH-R10-competitor-htime-endpoints` by its own
  terms; the source states the classical-solution property on a half-open interval, so the public
  clause loses nothing.
- No `sorry`, no `admit`, no custom `axiom`.
