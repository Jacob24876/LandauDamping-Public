---
module_path: LandauDamping/Limit/Existence/Barrier/GradedGrowth.lean
import_path: LandauDamping.Limit.Existence.Barrier.GradedGrowth
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: eq:P00-continuation
    declaration: envBound_momentOf_le_of_duhamel
    status: partial
    divergence: "Weaker in five ways, four of them inherited from the order-`0` slice
      `Limit.barrierHi_zeroth`: the constant is horizon-graded (GATE P20-A branch (A-i)); the
      estimate is two-sided in time where the source states `[0, T]`; it carries conjugate-symmetry
      hypotheses on `W-hat`, on the equilibrium and on the datum (`MATH-P08-Wreal`), the datum's
      `L^2` size `N_in`, and `q0 > d` (`MATH-P20-barrier-q0-threshold`), none of which
      `ass:P00-potential` or `Limit.MomentData` as landed supplies; and -- the one that is new at
      this grading -- its order-`0` value is `max 1` of the order-`0` barrier's, an artefact of
      `Limit.barrierHiConst`'s clamp, which is forced by
      `Limit.rhsMomentEnvConst_le_of_order`'s `hone : 1 <= Sh 0`."
tags:
  - landau-damping
  - p20
  - barrier
  - graded
  - continuation
---

# `LandauDamping/Limit/Existence/Barrier/GradedGrowth.lean`

P20 graded barrier, blueprint §10 item 21 and its risk **R-H3**: **the per-order Grönwall and the
induction over the total order**. One `Limit.le_mul_exp_of_integral_le` per velocity-moment order,
run inside a single induction whose hypothesis is quantified over all lower orders and all times of
the window at once.

## Main theorems

- `envBound_momentOf_le_of_duhamel` — `eq:P00-continuation` in graded form: a graded Duhamel
  solution that stays in the envelope space on `[-sigma, sigma]` obeys
  `EnvBound q0 (Limit.barrierHi ... sigma (sum_i beta_i)) (momentOf w t beta)` at every time of the
  window and every multi-index, with a constant built from the parameters and the datum alone. The
  a-priori envelope `S` occurs **nowhere** in the conclusion, which is what makes this an a-priori
  estimate rather than a restatement of its own hypothesis.

## Mathematical role

Above order `0` the equation is **linear in the unknown**: `Limit.regProfileRhs`'s field factor
reads the moment family only through `b 0`, which the order-`0` barrier has already pinned to
`B0 = Limit.barrierConst ... sigma`. So there is no quadratic self-interaction to break, no energy
identity to form, and none of the order-`0` packet's two-norm layer is repeated — that layer is
spent exactly once, in `Limit.barrierHi_zeroth`. Blueprint §10.1 records the verdict; this module is
where it pays off.

At order `n + 1` the differential inequality is
`Y(x) <= S_in(n+1) + int_0^{|x|} (a + b.Y)` with `a = Limit.barrierHiStep(n+1).B-hat(n)` and
`b = Limit.rhsMomentTop(B0)` — constants, forced by the previous order. Its closed-form majorant
`(S_in(n+1) + a.sigma).exp(b.sigma)` is the second `max` arm of `Limit.barrierHiConst_succ` **on the
nose**, so the induction closes by `le_max_right` with no arithmetic in between. **No smallness
condition appears at any order or horizon**, unlike the Picard budget `Limit.momentBudget`.

## Compatibility notes

- **The induction shape is a correction to the blueprint's printed one, and it is the module's one
  real finding.** The blueprint prints the induction statement at total order **exactly** `n`. That
  does not close: `Limit.envBound_regProfileRhs_affine` (item 18) asks for
  `hlow : forall gamma, sum_j gamma_j <= n -> EnvBound q0 (B-hat (sum_j gamma_j)) (momentOf w u gamma)`,
  i.e. every order strictly below `n` as well, because the moment remainder inside
  `Limit.rhsMomentEnvConst` descends through `Limit.sepsMomentEnv`'s `Finset.Iic` and reads the
  budget at every index `<= beta`. An `= n` hypothesis says nothing at order `n - 1`, and
  `Limit.barrierHiConst_monotone` runs the wrong way to recover it. What is proved is the
  **cumulative** form `sum_j beta_j <= n`, whose induction hypothesis **is** `hlow` verbatim, with
  the headline instantiated at `n := sum_j beta_j`. This is the blueprint's own prose intent; no
  statement is weakened and no constant changes.
- **The forward/backward reflection and everything else sit INSIDE the induction step**, as R-H3
  required — the unknown `Y u = Limit.envSupOrder q0 (n+1) (momentOf w u)`, its continuity, the
  affine closure, both integral inequalities and both Grönwalls all mention `n` and none is hoisted
  out.
- **Blueprint item 20 is NOT consumed here, and the reason is a simplification rather than a gap.**
  Order `0`'s `Limit.envBound_le_of_duhamel` runs on the open window and spends
  `Limit.envBound_of_envBound_interior` to reach `+-sigma`, because its field bound goes through
  `Limit.mixedL2Norm_le_of_duhamel`, which differentiates. The graded step never differentiates:
  item 18's hypothesis is `u in Set.Icc (-sigma) sigma`, so the affine bound, both integral
  inequalities and both Grönwalls live on the **closed** window from the start. Item 20 was landed
  as GATE P20-F's decided branch (F-i) and remains the order-`0` chain's own tool.
- **The horizon hypothesis is `0 <= sigma` where the blueprint prints `0 < sigma`.** The strict
  inequality was there only to feed item 20, whose `sigma = 0` case is genuinely degenerate (an
  empty open window). Nothing here degenerates at `sigma = 0`: the window is `{0}`, both Grönwalls
  run at `rho = 0`, and the estimate is the datum's own. Dropping an unused hypothesis strengthens
  the statement and removes the special case blueprint item 22 was scheduled to write.
- `MATH-P20-barrier-q0-threshold` **binds** this module, but only through
  `Limit.barrierHi_zeroth`: `d < q0` is used nowhere else in the file.
- `MATH-P08-Wreal` **binds**: the three conjugate-symmetry hypotheses are inherited from the
  order-`0` slice and are not removable at any grading.

## Downstream users

Blueprint items 22 (`Barrier/MainHi.lean`, `hbarrierHi`'s exact shape) and 23
(`Barrier/UnconditionalHi.lean`, the four discharges), neither of which is written yet.

## Deferred tasks

- `MATH-P20-apriori-barrier` and `DEC-P20-barrier-local-boundedness-graded` — the graded ESTIMATE
  those entries track is this theorem. They close when items 22-23 put it in `hbarrierHi`'s exact
  shape and discharge the four consumers; the estimate itself is no longer what is owed.
- `DEC-P20-graded-order0-clamp` — the `max 1` at order `0` first becomes a weakened *conclusion*
  here, and is disclosed on the `alignment:` row above. Blueprint §10.6 item 7 files the entry with
  the graded headline (item 22-23), where the four consumers first see it.
- `MATH-P20-barrier-q0-threshold`, `MATH-P08-Wreal` — both bind, both inherited.
