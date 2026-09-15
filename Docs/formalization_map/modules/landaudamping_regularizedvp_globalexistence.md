---
module_path: LandauDamping/RegularizedVP/GlobalExistence.lean
import_path: LandauDamping.RegularizedVP.GlobalExistence
namespace: RegularizedVP
dependency_layer: Kinetic
status: partial
source: p00b-xast-continuation
alignment:
  - label: cor:P00B-VP-continuation
    declaration: regularizedVP_continuationCriterion
    status: partial
    divergence: >
      The packet's own specialization of the abstract criterion to the regularized-VP
      ODE, and the **primary** correspondence for this declaration -- added at the
      stage close, when a label sweep against the packet found the declaration cited
      only against the abstract lemma below. Conditional on the assumed bundle `E`.
      The corollary's second sentence ("if for every finite `T` there is a
      finite-interval a priori bound, the solution is global in forward time") is the
      separate declaration `regularizedVP_globalOfAprioriBound`, which carries
      `prop:P00B-global`; the corollary's own content is the first sentence.
  - label: lem:P00B-continuation-abstract
    declaration: regularizedVP_continuationCriterion
    status: partial
    divergence: >
      This is the *specialization* to `NL_ε`, not the abstract lemma. The abstract
      Banach-space lemma itself is `AnalysisBase`'s
      `AbstractODE.banachContinuationOfBounded`, which lives outside this repo's
      formalization index and so cannot be cited by a row here. Conditional on the
      assumed bundle `E`. The paper's `sup_{[0,Tmax)} ‖u‖ ≤ R < ∞` is rendered as
      `∃ R, ∀ t ∈ Ico 0 Tmax, ‖f t‖ ≤ R`, which is the same statement without
      forming a supremum.
  - label: eq:P00B-bounded-before-Tmax
    declaration: regularizedVP_continuationCriterion
    status: partial
    divergence: >
      The boundedness hypothesis of the continuation criterion, in the
      `∃ R, ∀ t` form described above; bundle-conditional.
  - label: eq:P00B-blowup-alternative
    declaration: regularizedVP_continuationCriterion
    status: partial
    divergence: >
      The paper's `limsup_{t↑Tmax} ‖u(t)‖ = ∞` is the contrapositive of the criterion
      and is **not** separately formalized: `regularizedVP_continuationCriterion`
      gives `Tmax < T → ¬(bounded)`, from which the `limsup = ∞` form follows by
      unfolding `limsup` in `ℝ≥0∞`, a step the development does not take because no
      consumer needs it. The paper states the two as "equivalently".
  - label: prop:P00B-global
    declaration: regularizedVP_globalOfAprioriBound
    status: partial
    divergence: >
      Conditional on the assumed bundle `E`, and on the `L²` ceiling `hL2ceil`, which
      slice 5's discharge does **not** reach -- a maximal solution is only
      within-differentiable on `[0,Tmax)`, whereas the discharged `L²` Grönwall needs
      a two-sided `HasDerivAt`. Registered as `DEC-8`. The paper's "global in forward
      time" is realized as `Tmax = T` for arbitrary finite `T`, which is the
      finite-horizon form of the same statement.
  - label: eq:P00B-global-bound
    declaration: regularizedVP_globalOfAprioriBound
    status: partial
    divergence: >
      The finite-interval bound in the sharp homogeneous form
      `‖f t‖ ≤ (1 + ‖f_in‖)·exp(C·T) − 1`, with `C = xastNLConst E · (1 + Kceil)`
      explicit where the paper asserts a finite constant. The paper's own additive
      display `(‖f_in‖ + C)·exp(C·(1+‖f_in‖_{L²}))` is
      `mr4_continuation_global` on the `ProfileGWP/Surfaces` page, obtained from this
      one by real-arithmetic domination. Same gating as `prop:P00B-global`.
tags:
  - regularized-vp
  - continuation-criterion
  - global-existence
  - gronwall
  - abstract-ode
  - bundle-conditional
  - landau-damping
---

# L11 / L12 — the continuation criterion and global existence

`lem:P00B-continuation-abstract` specialized, and `prop:P00B-global` — the P00 payoff.
First module of Stage 7 slice 6.

## Main theorems

- `regularizedVP_continuationCriterion` — **L11**: a maximal solution whose `X_*`-norm stays
  bounded on `[0,Tmax)` reaches the horizon, `Tmax = T`. One application of `AnalysisBase`'s
  `AbstractODE.banachContinuationOfBounded`, with its three structural hypotheses supplied
  by L5 (continuity, and the per-radius Lipschitz + growth pair with the conjunction order
  swapped) and by slice 4's `(∗)`.
- `regularizedVP_globalOfAprioriBound` — **L12**: globality plus the explicit exponential
  a-priori bound `‖f t‖_{X_*} ≤ (1 + ‖f_in‖_{X_*})·exp(C·T) − 1`.

## Mathematical role

Turns the a-priori estimates of slice 5 into existence on the whole horizon. The order of
work inside L12 matters: the finite-interval bound is proved **first** and **independently of**
`T' < Tmax`, which is precisely what makes it usable as the a-priori input L11 demands;
globality is then one application of the criterion. Since `T` is arbitrary, the solution is
global in forward time.

## Why `(∗)`'s quantifier order was worth the care

`AbstractODE.UniformLocalExistence` demands a local time depending on the radius **alone** —
not on the base point, not on the datum. Slice 4 built `localTime` that way deliberately, and
this is where that pays: had `localTime` depended on the base point, the continuation argument
would not have a uniform step size to re-apply along the interval, and the criterion would not
specialize.

## The one seam that stays

`hL2ceil` is still a hypothesis **of this module's L12**, and it is **not** the seam slice 5
closed. Slice 5 discharged the `L²` ceiling for L10, where the solution is assumed *two-sided*
differentiable (`HasDerivAt`). A maximal solution is only differentiable *within* `[0,Tmax)`, so
`regularizedVP_L2_gronwall_of_solution` does not apply to it — the energy identity it routes
through, `AnalysisBase`'s `AbstractODE.normSq_hasDerivAt`, takes a `HasDerivAt`.

Closing it needed a within-derivative form of that energy identity in the base, which was a
cross-repo edit and out of this stage's scope. It was registered as **`DEC-8`**, per the
blueprint's risk 1: if half the `Q1-C`/`Q5` trade fails to close, name which half rather than
reinstating the hypothesis quietly.

**`DEC-8` is closed as of `P16b` (2026-08-21), one module downstream rather than here.**
`AnalysisBase.AbstractODE.normSq_hasDerivWithinAt` is the missing energy identity, and
`RegularizedVP.regularizedVP_L2_gronwall_within` / `physRep_ceiling_of_skewBridge` /
`hL2ceil_of_skewBridge` (`RegularizedVP/Concrete/Ceiling.lean`) are L9 re-run against it, the
last with exactly the shape `regularizedVP_gwp_headline`'s `hL2ceil` consumes. So the honest
score on `Q5` is now: `hGderiv` closed, `hL2ceil` closed for L10 **and** for L12 — the latter
modulo the skew-bridge *datum*, which is a separate obligation
(`MATH-P16-seps-smooth-lift`) and not a regularity seam.

The statements in **this** module keep `hL2ceil` as a hypothesis, deliberately: they are the
faithful transcriptions of the source's own conditional statements, and the discharge belongs
with the ceiling rather than with the continuation argument. Nothing here changed.

Beyond that, no regularity seam is threaded here at all: the solution data comes entirely from
`hmax`, and the one-sided right derivative is read off it through
`isSolutionOn_hasDerivWithinAt_Ici`.

## Downstream users

`ProfileGWP/Surfaces.lean` (`mr4_continuationCriterion`, `mr4_continuation_global_sharp`,
`mr4_continuation_global`) and, through those, the headline.

## Compatibility notes

- Imports `LandauDamping.RegularizedVP.LocalExistence` and `.EnergyEstimates`. Those two are
  siblings over `LocalLipschitz`, and this is the first module that needs both.
- **Verbatim port** of `PDE/Kinetic/RegularizedVP/GlobalExistence.lean` at TestProject tag
  `phase4-reference` (`d806e17`), Mathlib `5e932f97dd` (v4.29.1), modulo the `physRep`
  substitution (`Q1-C`).
- The one raised `maxHeartbeats` (1200000) is inherited from the source and now carries the
  justification comment this repo's style linter requires.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `DEC-8`: the within-derivative energy identity that would discharge `hL2ceil` here.
- `eq:P00B-blowup-alternative`'s `limsup` form is not separately stated; see its row.
- All rows stay `partial` while the bundle is assumed.
