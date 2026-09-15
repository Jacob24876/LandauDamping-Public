---
module_path: LandauDamping/Limit/Existence/Barrier/MainHi.lean
import_path: LandauDamping.Limit.Existence.Barrier.MainHi
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: prop:P00-continuation
    declaration: barrier_regProfileHi
    status: partial
    divergence: "The label's a-priori bound at **every** velocity-moment order, quantified over the
      horizon and over the solution, in the exact shape the four `hbarrierHi` consumers ask for.
      It is narrower than the label in five disclosed ways, four of them inherited from the
      order-`0` slice `Limit.barrierHi_zeroth` and through it from
      `Limit.barrier_regProfileRhsZero`. (1) The bound lives in the pointwise weighted envelope
      `Limit.EnvBound` on the coefficient carrier rather than in `X_*`
      (`MATH-P20-envelope-not-xlow`), and its constant is horizon-graded, which is faithful to the
      label's own `T`-dependent constant but is GATE P20-A branch (A-i)'s departure from the landed
      hypothesis shape (`DEC-P20-barrier-horizon-uniform`). (2) The estimate is two-sided in time
      where the label states `[0, T]`. (3) It carries conjugate-symmetry hypotheses on `W-hat`, on
      the equilibrium and on the datum, and the datum's `L^2` size `N_in`, none of which
      `ass:P00-potential` or `Limit.MomentData` as landed supplies (`MATH-P08-Wreal`) -- the
      solution's own conjugate symmetry is proved rather than assumed. (4) It needs `(d : R) < q0`
      (`MATH-P20-barrier-q0-threshold`) and an a-priori graded envelope on the window with an
      arbitrary sequence of constants absent from the conclusion, which the source obtains from its
      standing `f_eps in C([0,T]; X_*)` (`DEC-P20-barrier-local-boundedness-graded`). (5) The one
      that is new at this grading: the order-`0` value of the constant is `max 1` of the order-`0`
      barrier's, an artefact of `Limit.barrierHiConst`'s clamp, itself forced by
      `Limit.rhsMomentEnvConst_le_of_order`'s `hone : 1 <= Sh 0`. It only enlarges the constant, so
      it weakens the conclusion at order `0` and at no other order
      (`DEC-P20-graded-order0-clamp`)."
tags:
  - landau-damping
  - p20
  - barrier
  - graded
  - continuation
  - headline
---

# `LandauDamping/Limit/Existence/Barrier/MainHi.lean`

P20 graded barrier, blueprint §10 item 22: **the graded a-priori barrier, in `hbarrierHi`'s exact
shape**. `Barrier/GradedGrowth.lean`'s per-order Grönwall with its horizon `sigma` and its solution
`w` moved into the conclusion.

## Main theorems

- `barrier_regProfileHi` — for every horizon `sigma >= 0` and every graded Duhamel-from-`0`
  solution `w` with the datum `f^in` that has smooth velocity fibres, an interval-integrable graded
  right-hand side and *some* a-priori graded envelope on `[-sigma, sigma]`:
  `EnvBound q0 (Limit.barrierHi ... sigma (sum_i beta_i)) (momentOf w t beta)` at every time of the
  window and every multi-index, with a constant built from the parameters and the datum alone.

## Mathematical role

This is the declaration the whole graded barrier layer exists to produce. Its statement is
character for character the `hbarrierHi` hypothesis of `Limit.exists_family_regProfileHiSolution`,
`Limit.exists_global_regProfileHiSolution_of_barrier`,
`Limit.exists_globalData13_solution_fields_glued_of_barrierHi` and `..._of_barrierHi_gev`, up to
the one clamp `Limit.barrierGradeHi_of_nonneg` that makes the grading monotone on all of `R`;
`Barrier/UnconditionalHi.lean` performs the four compositions.

The a-priori envelope `exists S : N -> R, ...` is what makes the argument possible at all and,
because `S` occurs **nowhere** in `Limit.barrierHi`, is what makes the result a genuine a-priori
estimate rather than a restatement of its own hypothesis.

## Compatibility notes

- **The blueprint's separately-scheduled degenerate `sigma = 0` branch is absent, and its absence
  is not a gap.** Item 21 landed at `0 <= sigma` rather than the blueprint's `0 < sigma`: the
  strict inequality was there only to feed item 20's open-to-closed transfer, and the graded step
  never differentiates, so every inequality of the graded chain already holds on the closed window.
  At `sigma = 0` the window is `{0}`, both Grönwalls run at `rho = 0`, and item 21's estimate is
  the datum's own — a genuine instance rather than a special case. Item 22 is consequently a single
  `exact`, not the `rcases eq_or_lt_of_le` that `Limit.barrier_regProfileRhsZero` needs at
  order `0`.
- **The cumulative-induction correction is internal to item 21 and does not surface here.** The
  statement below is the blueprint's, unchanged; see `Barrier/GradedGrowth.lean`'s page for why the
  printed `= n` induction shape does not close and the `<= n` one does.
- **Conjugate symmetry of `w` is not hypothesized.** It is obtained at `beta = 0` from
  `Limit.conjSymmetric_of_duhamel` inside `Limit.barrierHi_zeroth`, and no higher order needs it:
  above order `0` the equation is linear in the unknown, the field factor reading the family only
  through its zeroth moment (blueprint §10.1(c)).
- **The `max 1` clamp weakens the conclusion at order `0` and nowhere else.** At order `0` this
  theorem is strictly weaker than `Limit.barrier_regProfileRhsZero`; it therefore supersedes and
  replaces nothing at that order, and the two are complementary rather than ordered.
  `DEC-P20-graded-order0-clamp` is filed here, with the first conclusion the divergence can attach
  to, exactly as blueprint §10.6 item 7 and `Barrier/GradedBudget.lean` both direct.
- `MATH-P20-barrier-q0-threshold` and `MATH-P08-Wreal` **bind**, both inherited through
  `Limit.barrierHi_zeroth` and removable at no grading.

## Downstream users

`Barrier/UnconditionalHi.lean`, blueprint item 23 — the four discharges of `hbarrierHi` (GATE
P20-G branch (G-i)).

## Deferred tasks

- `DEC-P20-graded-order0-clamp` — **filed here**, `standing`: the order-`0` value of the graded
  barrier is `max 1 (Limit.barrierConst ...)` and not `Limit.barrierConst ...` bare. Revisit only
  if `Limit.rhsMomentEnvConst_le_of_order`'s `hone : 1 <= Sh 0` is ever removed.
- `DEC-P20-graded-barrier-hyp-placement` — **filed here**, `standing`: GATE P20-E branch (E-i), the
  five order-`0`-inherited hypotheses are explicit arguments rather than `Limit.MomentData` fields.
- `MATH-P20-barrier-q0-threshold`, `MATH-P08-Wreal`, `MATH-P20-envelope-not-xlow`,
  `DEC-P20-barrier-horizon-uniform` — all bind, all inherited, none introduced here.
