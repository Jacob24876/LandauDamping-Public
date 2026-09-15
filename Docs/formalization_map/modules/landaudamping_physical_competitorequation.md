---
module_path: LandauDamping/Physical/CompetitorEquation.lean
import_path: LandauDamping.Physical.CompetitorEquation
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
alignment:
  - label: eq:unreg-profile
    declaration: PhysicalCompetitor.hasDerivAt_physCompetitorFamily
    source: p15-epsilon-limit-scattering
    status: partial
    divergence: >-
      The profile equation is asserted at an arbitrary physical competitor on the OPEN horizon
      only, not on the closed one -- that is the interval on which the competitor's own PDE
      hypothesis holds -- and only at multi-indices the class budget supports (degree at most `L`
      with the Cauchy-Schwarz slack `d < 2(L - |alpha|)`), not at every multi-index. It inherits
      the two counts recorded on `Limit.PhysicalCompetitor`: the competitor is additionally
      assumed real-valued, and the physical class asks for `K` CONTINUOUS derivatives where the
      source's own space asks for `K` weak ones.
tags:
  - uniqueness
  - physical-side
  - velocity-moments
  - electric-field
  - free-transport
---

# `eq:unreg-profile` at a physical competitor

## Main theorems

- `PhysicalCompetitor.hasDerivAt_physCompetitorFamily` — **the item** (blueprint 19.30): the
  competitor's velocity-moment family satisfies `eq:unreg-profile` pointwise in the frequency, at
  every interior horizon time and at every multi-index the class budget supports. This is exactly
  `Limit.UnregProfileSolutionOn.heqn`'s shape.

## Mathematical role

This closes Layer D. Three landed statements meet here:

- the **right-hand side** is what the competitor's family of the profile's time derivative is
  (`Limit.physCompetitorFamily_dsProfile`);
- the **left-hand side** is the integral of that right-hand side
  (`Limit.PhysicalCompetitor.physCompetitorFamily_sub_eq_intervalIntegral`), by FTC on each fibre
  and Fubini — the route `MATH-R10-time-derivative-route` prescribes after the approved
  domination route turned out to be unavailable at a physical competitor;
- the right-hand side is **continuous** in time
  (`Limit.PhysicalCompetitor.continuousOn_physCompetitorFamily_dsProfile`).

The second half of the fundamental theorem of calculus turns those three into the derivative
statement. The integral representation is proved for a closed subinterval of the **open** horizon
— that is where the competitor's equation holds — so the derivative is read at an interior point
through an interval chosen around it; `Limit.UnregProfileSolutionOn.heqn` asserts the equation on
exactly that open interval, so nothing is lost.

## Interval and regime

Every `d`, `K`, `L`, multi-index with `2 <= K`, the class floors `5d + 6 <= K`, `2d + 4 <= L`,
degree at most `L` and the Cauchy-Schwarz slack; every time in the open horizon; every lattice and
velocity frequency. The kernel hypothesis is `cleanLD.tex`'s own decay bound. No smallness, no
Gevrey, no epsilon.

## Downstream users

Blueprint item 19.32 (the competitor as an `UnregProfileSolutionOn`), and through it item 20.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
