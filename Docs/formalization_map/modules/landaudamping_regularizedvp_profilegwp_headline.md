---
module_path: LandauDamping/RegularizedVP/ProfileGWP/Headline.lean
import_path: LandauDamping.RegularizedVP.ProfileGWP.Headline
namespace: RegularizedVP
dependency_layer: Kinetic
status: partial
source: p00-reg-vp-gwp
alignment:
  - label: prop:P00-local
    declaration: mr2_maximalSolution
    status: partial
    divergence: >
      The **maximal**-solution clause of MR2 -- that the local theory produces a
      solution on a maximal interval `[0, Tmax)` -- which the local-solution surface
      `mr2_localSolution` does not state. Bundle-conditional. The paper's
      `f_ε ∈ C¹([0, T_ε^max); X_*)` regularity is carried by the
      `AbstractODE.IsMaximalSolution` predicate rather than as a separate `ContDiffOn`
      clause; `mr2_localSolution` carries the explicit `C¹` statement on a closed
      subinterval.
  - label: prop:P00-continuation
    declaration: regularizedVP_gwp_headline
    status: partial
    divergence: >
      The full headline: existence of the maximal solution, globality, the verbatim
      finite-interval bound, and uniqueness. `mr4_continuation_global` on the
      `Surfaces` page proves globality and the bound *for a given* maximal solution;
      this row is the assembled statement, which additionally produces the solution
      and its uniqueness. Bundle-conditional on `E`, which Stage 7 never instantiates,
      and conditional on the `L²` ceiling `hL2ceil` (`DEC-8`). The paper's
      `T_ε^max = ∞` is realized as `Tmax = T` for arbitrary finite `T`. The paper's
      concluding `f_ε ∈ C¹([0,∞); X_*)` sentence carries no `\label` of its own, so
      `prop:P00-continuation` is the closest labelled statement of the headline.
tags:
  - regularized-vp
  - profile-gwp
  - headline
  - maximal-solution
  - global-well-posedness
  - uniqueness
  - landau-damping
---

# P00 — the maximal-solution packaging and the GWP headline

The capstone of Stage 7. Last module of slice 6.

## Main theorems

- `regularizedVP_overlap_uniqueness` — **`[0,T]`-capped overlap uniqueness**: two solutions
  started at the same value on `[0,b]` and `[0,b']` with `b, b' ≤ T` agree on
  `[0, min b b']`. The `hUniq` clause `AbstractODE.exists_isMaximalSolution` consumes.
- `mr2_maximalSolution` — **the maximal clause of MR2**, which slice 4 could not state (there
  was no `IsMaximalSolution` in play yet). `AbstractODE.exists_isMaximalSolution` fed `(∗)`
  and the overlap uniqueness. No `CompleteSpace` hypothesis is needed for this step.
- `regularizedVP_gwp_headline` — **the headline**: a unique global solution on `[0,T)` with
  the verbatim MR4 finite-interval bound.

## Mathematical role

The stage deliverable. Everything below it feeds in: the carrier and its Hilbert structure
(slice 1), base domination (slice 2), the field and L5 (slice 3), the Picard layer and `(∗)`
(slice 4), the skew cancellation and the energy estimates (slice 5), the continuation
criterion (slice 6).

## The two pieces of genuine content

**Overlap uniqueness** mirrors slice 4's uniqueness proof but swaps the mechanism for the
a-priori bound. Slice 4 confined the solution using `localTime`; here the interval is an
arbitrary overlap, so instead each solution is bounded by **compactness** —
`IsCompact.exists_bound_of_continuousOn` on `Icc 0 (min b b')` — and the two bounds fold into
a common radius. The Lipschitz ball argument then runs unchanged.

The horizon cap `b, b' ≤ T` is not decoration. The bundle's Lipschitz and growth data live
only on `t ∈ [0,T]` (`nlConst_spec`), so an uncapped statement is not available; and the cap
is exactly what the abstract constructor's own glued candidate assumes, so nothing is lost.

**`mr2_maximalSolution`** discharges what the migration source explicitly deferred: its
`mr2_localSolution` docstring records that "the maximal-solution existence packaging is
deferred — no `IsMaximalSolution` constructor yet exists". `AnalysisBase` has one, and the
two inputs it needs are exactly `(∗)` and the overlap uniqueness above.

## Conditionality, stated where a reader will look

Two hypotheses, both deliberate and both visible in the statement:

- **the bundle `E`.** Unconditionality needs an instantiation of
  `ImportedRegularizedEstimates`, which needs the P03 → `X_*` Gevrey-product bridge that the
  source itself defers to a separate packet. Stage 7 never instantiates it, and the headline's
  type says so.
- **`hL2ceil`.** Slice 5 discharged the `L²` ceiling for L10, where the solution is assumed
  two-sided differentiable; a maximal solution is only within-differentiable on `[0,Tmax)`, so
  that discharge does not reach here. Registered as **`DEC-8`** rather than left implicit. In
  an instantiation the ceiling comes from `mr4_L2_ceiling`.

The axiom audit (`LandauDamping/Meta/AxiomsAudit.lean`) covers
`regularizedVP_gwp_headline`, so the claim that it reduces to
`propext / Classical.choice / Quot.sound` — with no `sorryAx` anywhere in its dependency
closure — is re-checked by every CI run. What that certifies is the *derivation*, not an
unconditional theorem; the two hypotheses above are what stands between the two.

## Downstream users

None yet. This is the stage's sink. `LandauDamping.RegularizedVP` re-exports it, and
`Meta/AxiomsAudit.lean` audits it.

## Compatibility notes

- Imports `LandauDamping.RegularizedVP.ProfileGWP.Surfaces` only.
- **Verbatim port** of the `M009.e`/`M009.f`/`M010` part of
  `PDE/Kinetic/RegularizedVP/RegularizedProfileGWP.lean` at TestProject tag
  `phase4-reference` (`d806e17`), Mathlib `5e932f97dd` (v4.29.1), modulo the `physRep`
  substitution (`Q1-C`) and `PDEGeometry` → `Geometry`.
- One `show` that changes the goal became `change`, as elsewhere in this stage: the source used
  `show`, and this repo lints for it.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `DEC-7` (Stage 7.5): build the physical recovery, which is what makes
  `lem:P00B-base-domination` a theorem again.
- `DEC-8`: the within-derivative energy identity that would discharge `hL2ceil` here.
- Instantiating `ImportedRegularizedEstimates` is out of Stage 7's scope by the staging plan;
  it needs the P03 → `X_*` bridge, which is on the unformalized frontier.
