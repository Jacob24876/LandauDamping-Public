---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/SolutionOnLimit.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.SolutionOnLimit
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - epsilon-limit
  - solution-concept
  - hypothesis-class
  - velocity-moments
  - horizon
---

# The horizon-indexed unregularized solution concept, inhabited at the `ε` limit

## Main theorems

- `EpsilonLimitSetup.contDiff_limitCoeffRep` — `Limit.UnregClass.hareg`'s **finitized**
  shape (`C^{m+2}`) at the limiting zeroth fibre, unconditionally, at the budgeted moment order.
- `EpsilonLimitSetup.aestronglyMeasurable_limitMomentRep` — product-measure measurability of
  every retained limiting moment, from the fibrewise continuity the Gevrey bundle already carries.
- `EpsilonLimitEquationSetup.unregProfileSolutionOn_limit` — the `ε`-limit family
  **inhabits** `Limit.UnregProfileSolutionOn` at the reduced parameter bundle
  `Limit.momentOrderParameters P n hn`, with all seven fields discharged.

## Mathematical role

This module cashes items (b1) and (b2) of `MATH-R9-limit-class-membership` at the `ε` limit.

**(b1).** `Limit.UnregClass.hareg` was a *separate* `ContDiff ℝ ∞` field of the class, not routed
through `FieldTrace.S3RegX` and therefore untouched by item (a)'s finitization of that bundle. It
now reads `ContDiff ℝ (⌊P.m⌋ + 2)`, matching `S3RegX ⌊P.m⌋`'s own regularity clause exactly, and
`contDiff_limitCoeffRep` supplies that clause at the limit outright — the last of the **eight**
solution-side `UnregClass` fields, the other seven being
`EpsilonLimitSetup.unregClass_solution_data` (`HkmClass/ClassOrder.lean`).

**(b2).** With `Limit.UnregProfileSolutionOn` in hand (`Limit/Profile/UnregOn.lean`),
`unregProfileSolutionOn_limit` constructs an actual inhabitant at the limit. Before it, *no*
unregularized solution concept in this repository could be inhabited there at all, because
`UnregProfileSolution.hvel` and `heqn` quantify over times and multi-indices the limit does not
reach.

**The one hypothesis it carries is item (b4), not (b1) or (b2).** `hf0bd` and `hf0line` — a sup
bound and a one-step naming identity for the equilibrium's higher velocity moments — are
`MATH-R9-equilibrium-higher-moments`, inherited verbatim from
`EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep` and not introduced here.

## Interval and regime

The closed horizon `t ∈ [0, T]` for the regularity and measurability statements, the **open**
`(0, T)` for the equation; moment order `n` with `n + 1 + q ≤ ⌊P.m⌋` and `d < 2q`, and `n > d/2`
for the reduced bundle to be well-formed. `contDiff_limitCoeffRep` and
`aestronglyMeasurable_limitMomentRep` are stated at their own budgets (`m + 2 + q ≤ ⌊P.m⌋` and
`|β| + q ≤ ⌊P.m⌋` respectively), which is what makes them reusable outside the construction.

## Downstream users

None yet. This is the handoff object for the packet that closes
`MATH-R9-limit-class-membership`: what remains after it is items (b3) and (b4) plus a pure
re-index, itemized below.

## Compatibility notes

- `contDiff_limitCoeffRep` is `EpsilonLimitSetup.contDiff_limitMomentRep_zero` read through
  `limitMomentRep_zero`, so that the statement is about `limitCoeffRep` — the object every
  `UnregClass` field is written in — rather than about `limitMomentRep 0`.
- Measurability is glued from fibres by
  `CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice`, legitimate because the
  lattice factor of `CoeffIndex d d` is countable and discrete (`MATH-coeffmeasure-fibrewise`).
- The budgets are not decoration. Off the retained range `limitMomentRep` is a `Filter.limUnder`
  whose convergence was never proved — Mathlib's junk value — so neither regularity nor
  measurability is available there at any cost.

## Deferred tasks

- `MATH-R9-limit-class-membership` — this module does **not** construct a `Limit.UnregClass` at
  the limit. With (b1) and (b2) closed the residual is exact, and none of it is (b1) or (b2):
  1. the **parameter fields** `hq0`, `hN`, `hCW`, `hgam`, `hW`, `hWconj` — hypotheses on `q₀`, on
     the integer bookkeeping and on the potential, i.e. inputs rather than obstructions;
  2. the **equilibrium-side fields** `hf0meas`, `hf0fin`, `hf0bound` — same family as item (b4);
  3. a **horizon-indexed class**. `UnregClass` asserts `hbconj`, `hareg`, `hS3`, `hS3mid`, `hL2`,
     `hfin` at every real `t`, while all six are available at the limit only on `[0, T]`. Closing
     that needs an `UnregClassOn` indexed by `Limit.UnregProfileSolutionOn` — a pure re-index with
     no mathematical content, deliberately not done because item (b3) blocks its consumer anyway.
- `MATH-R9-equilibrium-higher-moments` — item (b4), the two equilibrium hypotheses `hf0bd`,
  `hf0line` carried by `unregProfileSolutionOn_limit`. **CLOSED 2026-09-06.** The two hypotheses
  still stand on `unregProfileSolutionOn_limit` itself, correctly — an arbitrary
  `Limit.EquilibriumClass` equilibrium need not control its higher moments — but both are now
  proved at R3's Schwartz-built equilibrium (`Limit/EquilibriumBridge/SchwartzHigherMoments.lean`)
  and discharged in `EpsilonLimitEquationSetup.unregProfileSolutionOn_limit_of_schwartz`
  (`HkmClass/MomentEquationSchwartz.lean`), which is what locked semantic decision 10 always
  intended. Item 2 above, the equilibrium-side `UnregClass` fields `hf0meas`/`hf0fin`/`hf0bound`,
  is a *different* family and is untouched by that closure.
- `MATH-P15a-uniqueness-assembly` — item (b3): `Limit.hkm_uniqueness_pointwise` carries
  `Limit.UnregDiffLicense` and the `GATE-H1` energy identity as hypotheses, which are pair-level
  and so cannot be fields of any single-solution class. Inhabiting the solution concept and the
  class at the `ε` limit makes uniqueness there *applicable*, not unconditional.
