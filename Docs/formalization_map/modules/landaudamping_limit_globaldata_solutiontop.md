---
module_path: LandauDamping/Limit/GlobalData/SolutionTop.lean
import_path: LandauDamping.Limit.GlobalData.SolutionTop
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: prop:P00-continuation
    declaration: exists_regProfileSolution_globalData13_extraMoment
    status: partial
    divergence: "The same construction and the same solution as
      `Limit.exists_regProfileSolution_globalData13_unconditional`, with the three `GlobalData13`
      clauses read on `multiIndexLeDeg d (floor(P.m) + 1)` instead of `multiIndexLeDeg d floor(P.m)`
      and at the same weight; the twelfth clause -- conjugate symmetry of the order-`0` field at
      every real `t` -- is carried here too, so this statement remains a strengthening of the
      retained-range one at the same solution. It therefore inherits that theorem's disclosed
      departures verbatim
      (the pointwise-envelope carrier `Limit.EnvBound` in place of `X_*` with a horizon-graded
      constant, the two-sided window where the label states `[0,T]`, `MATH-P08-Wreal`'s three
      conjugate symmetries plus the datum's `L^2` size, `(d : R) < q0`, the order-`0` `max 1` clamp,
      and `Limit.GevData`'s mode-uniform datum half) and adds one narrowing of its own: the data
      bundle is asked at `Limit.extraMomentParameters P`, i.e. the equilibrium's and the datum's
      Gevrey envelopes are hypotheses through `|alpha| <= floor(P.m) + 1` rather than
      `|alpha| <= floor(P.m)`."
  - label: prop:P00-continuation
    declaration: exists_regProfileSolution_topMoment_L2_fin
    status: partial
    divergence: "Clauses 6 and 7 of the theorem above, restated in the shape
      `Limit.RegClass.hL2Top` / `Limit.RegClass.hfinTop` ask for, and narrowed twice against those
      two fields: the clauses are asserted on `Set.Ici (0 : R)` where the fields quantify over every
      real `t`, and the fibre `L^2` clause carries the side condition `r <= P.sigma + 1` on the
      Sobolev order (which at `r = Limit.pmidOf q0 d` is exactly the landed
      `Limit.pmidAdmissible`). Nothing numerical is supplied: `RegClass.henerTop` has no
      counterpart here."
tags:
  - landau-damping
  - p22
  - reg-profile
  - existence-theory
  - global-data
  - moment-range
  - epsilon-limit
---

# `LandauDamping/Limit/GlobalData/SolutionTop.lean`

## Main theorems

- `exists_regProfileSolution_globalData13_extraMoment` — the constructed regularized profile solution with its three `GlobalData13` clauses on the one-extra-moment range `|α| ≤ ⌊P.m⌋ + 1`, at the same weight and the same solution.
- `exists_regProfileSolution_topMoment_L2_fin` — the same two qualitative clauses restated in `Limit.RegClass.hL2Top` / `Limit.RegClass.hfinTop` shape, on `Set.Ici (0 : ℝ)`.
- `GevData.of_extraMoment` — the shifted data bundle restricts to the original one.
- `mem_multiIndexLeDeg_extraMomentParameters` — the retained range sits inside the shifted range.

## Mathematical role

`_formalization/deferrals.yaml#MATH-R8-epsilonlimitsetup-uniform-regclass` names three obstructions
between the landed theory and an ε-uniform `Limit.RegClass` at the constructed scale family, and
calls the second — *the moment range* — "the one that blocks the obvious route". This module shows
that the obstruction is an artefact of **where the construction was instantiated**, not a missing
estimate.

`Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional`'s last conjunct is
quantified over an arbitrary `Pp : LDParameters d` carrying `Limit.GevData d Pp Gf0 Gin f0 f_in`,
and the only thing its three `GlobalData13` clauses read off `Pp` is the pair
(weight, moment range). The landed deliverable instantiates that quantifier at `P` and discards the
freedom. Instantiating it a second time at `Limit.extraMomentParameters P` — which moves `m` and
nothing else, so the weight is *definitionally* the same — returns the same three clauses one
velocity moment higher, at the same constructed solution. The price is one hypothesis about the
**data** (`GevData` through `|α| ≤ ⌊P.m⌋ + 1`); nothing about `f_ε` is strengthened and no estimate
is re-run.

## Downstream users

Intended for the epsilon-limit bundle's `Limit.RegClassResidual`, whose `hL2Top` and `hfinTop`
fields this supplies up to the two disclosed narrowings.

## Compatibility notes

### What this does *not* close

`Limit.RegClass.henerTop` is **numerical** — `∑_{|α| ≤ ⌊m⌋+1} gevreyNormB ≤ M` — and no clause here
supplies a bound. Its ε-free source is `Limit.global_bound_of_classes`' `Ener_ε ≤ 2K_E ε₀`, which
would have to be run at `extraMomentParameters P` as well, and that run inherits the **three**
surviving analytic licences of `DEC-P23-headline-licences`.

⚠ Its fourth, the order-`0` reflection symmetry `hcconj` — which **is
`Limit.RegClassResidual.hbconj` verbatim** — used to be priced by `MATH-P08-conjsym-open` as
blocked on a missing Mathlib lemma, and no longer blocks anything: it is clause 12 of both this
theorem and its retained-range parent, propagated from the datum by ODE uniqueness
(`landaudamping_limit_globaldata_conjsym.md`). See `MATH-R8-epsilonlimitsetup-uniform-regclass`
for the full accounting.

Both theorems' Gevrey clauses remain on `Set.Ici (0 : ℝ)`, which is obstruction (3) of the same
register entry and is untouched here.

## Deferred tasks

`MATH-R8-epsilonlimitsetup-uniform-regclass` (narrowed, not closed).
