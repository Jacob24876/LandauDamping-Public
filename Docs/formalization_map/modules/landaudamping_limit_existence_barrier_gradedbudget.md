---
module_path: LandauDamping/Limit/Existence/Barrier/GradedBudget.lean
import_path: LandauDamping.Limit.Existence.Barrier.GradedBudget
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
tags:
  - landau-damping
  - p20
  - barrier
  - graded
---

# `LandauDamping/Limit/Existence/Barrier/GradedBudget.lean`

P20 graded barrier, blueprint §10 items 14 and 15: **the bi-graded barrier constant** — the value
the per-order Grönwall of `Barrier/GradedGrowth.lean` lands on — together with the two
monotonicities and the datum placement that the four `hbarrierHi` consumers ask of a grading
`B : R -> N -> R`.

## Main definitions

- `barrierHiStep` — the order-`n` coefficient of the graded differential inequality,
  `rhsMomentTop + rhsMomentLow n`: the sum of the two coefficients
  `Limit.rhsMomentEnvConst_le_of_order` collapses the right-hand side onto.
- `barrierHiConst` — the recursion, at an abstract order-`0` value `B0`:
  `Bhat 0 = max 1 B0` and
  `Bhat (n+1) = max (Bhat n) ((S_in(n+1) + step(n+1) . Bhat n . sigma) . exp(Top . sigma))`.
  A plain `Nat.rec` on the total order reading **one** previous value, with a `max` for free
  monotonicity.
- `barrierHi` — the recursion evaluated at the order-`0` barrier
  `Limit.barrierConst d heps q0 sigma C_W gamma (Sf0 0) (Sin 0) Nin`, so the constant is built from
  the parameters and the **datum** alone and grows in both slots.
- `barrierGradeHi` — `barrierHi` clamped below `0` (`barrierHi ... (max sigma 0) n`), which is the
  globally-monotone-in-the-horizon shape the consumers' `B : R -> N -> R` is asked for.

## Main theorems

- `barrierHiStep_nonneg` — the step coefficient is nonnegative on `[0, infinity)`.
- `barrierHiConst_zero`, `barrierHiConst_succ` — the two `rfl` equations, so that no proof unfolds
  the definition.
- `barrierHiConst_monotone` — monotone in the **order**, by construction from the `max`, with no
  hypothesis. This is the consumers' `hBorder` slot.
- `one_le_barrierHiConst`, `barrierHiConst_nonneg` — at least `1`, hence nonnegative, at every
  order, with no hypothesis.
- `barrierHiConst_zero_ge` — the order-`0` value dominates `B0`, which is how the order-`0` barrier
  enters the graded conclusion.
- `Sin_le_barrierHiConst` — the datum's own budget sits inside the barrier at every order.
- `rhsMomentTop_le_of_S0_le`, `rhsMomentLow_le_of_S0_le` — the two landed collapse coefficients are
  monotone in the order-`0` value `B0` at a fixed horizon.
- `rhsMomentTop_mono_of_nonneg`, `rhsMomentLow_mono_of_nonneg` — and jointly in the horizon and in
  `B0`, on `[0, infinity)`.
- `barrierHiStep_mono_of_nonneg` — the same for the step coefficient.
- `barrierHiConst_mono_of_nonneg` — the recursion grows with the horizon and with `B0` at every
  order: a `Nat.rec` over the `max` with `Real.exp_le_exp` and `mul_le_mul` at every step.
- `barrierHi_zero`, `barrierConst_le_barrierHi` — the order-`0` value of the bi-graded barrier, and
  the order-`0` barrier's place inside it.
- `barrierGradeHi_of_nonneg` — on `[0, infinity)` the clamp does nothing.
- `barrierGradeHi_order` — the consumers' `hBorder` slot, filled.
- `barrierGradeHi_horizon` — the consumers' `hBhorizon` slot, filled: monotone in the horizon on all
  of `R`, at every order.
- `Sin_le_barrierGradeHi` — the consumers' `hSinB` slot, filled, and stated **without** their
  `0 <= sigma` because the clamp makes it superfluous.
- `one_le_barrierGradeHi`, `barrierGradeHi_nonneg` — the two size facts the `EnvBound` bookkeeping
  asks for.

## Mathematical role

Blueprint §10.1 is the finding this file is built on: the graded estimate never forms an energy
identity at `beta /= 0`, because `Limit.regProfileRhs`'s field factor reads the family **only
through `b 0`**. So once the order-`0` barrier is known a-priori the order-`n` inequality is

    Shat(n)(t) <= S_in(n) + int_0^{|t|} ( Top(B0) . Shat(n)(u) + Low(n, B0) . Shat(n-1)(u) ) du ,

linear in the unknown with constant coefficients and forced by the previous order. `barrierHiConst`
is the closed-form solution of that recursion, order by order:
`Limit.le_mul_exp_of_integral_le`'s conclusion `(Y_0 + a.sigma) exp(b.sigma)` on the nose, which is
why item 21 will need no new scalar lemma.

## Compatibility notes

- **The recursion is *not* `Limit.momentBudget`'s, and the difference is an improvement.**
  `Limit.momentBudget_ball` needs the smallness condition `r . Top <= 1/2` (`BudgetRec.lean:179`)
  because a *ball* estimate must reproduce itself, and its `max` arm carries a factor `2` precisely
  to leave room for one. The barrier's step is a **Grönwall**, which absorbs any `Top` at any
  horizon: **nothing in this file carries a smallness condition, at any order or horizon.**
  `Limit.diffBudget`'s three `max` arms exist to give a *contraction* a ratio `<= 3/4`; nothing here
  contracts, and the single `max` is only for `hBorder`.
- **The `max 1 B0` clamp at order `0` is a disclosed divergence, not a convenience.**
  `Limit.rhsMomentEnvConst_le_of_order` carries `hone : 1 <= Sh 0` — the background term of the
  right-hand side carries no budget of its own and is absorbed against it — while
  `Limit.barrierConst` has no lower bound of `1`. The clamp is therefore forced. It is free (it only
  enlarges the constant), but it means the eventual graded headline's order-`0` conclusion will be
  at `max 1 (barrierConst ...)`, strictly weaker at order `0` than
  `Limit.exists_global_regProfileRhsZeroSolution_unconditional`'s. Blueprint §10.4 and §10.6 item 7
  record it and name the register entry (`DEC-P20-graded-order0-clamp`) that carries it; **the entry
  is filed with the graded headline, not here**, because nothing in this file concludes anything
  about a solution and there is as yet no `alignment:` row for the divergence to sit on.
- **Two of the blueprint's printed item-15 lemmas were already landed and are cited, not rebuilt.**
  `dtTopConst_mono_of_nonneg` and `quadLowConst_mono_of_nonneg` exist as `Limit.dtTopConst_le_of_le`
  and `Limit.quadLowConst_le_of_le` (`Budget.lean:386,430`), with `(ht : 0 <= t) (htT : t <= T)`
  where the blueprint writes `(hsigma : 0 <= sigma) (hle : sigma <= sigma')` — the same statement
  under `Budget.lean`'s own naming convention for horizon monotonicity. Declaring twins would have
  been a wrapper of a wrapper. What is genuinely new, and what the blueprint's `_mono_of_nonneg`
  names are used for here, is the **joint** monotonicity in the horizon *and* in `B0`: the landed
  `Limit.rhsMomentTop_le_of_le` / `Limit.rhsMomentLow_le_of_le` hold `S0` fixed, and `barrierHi`
  cannot, because its `B0` is itself the horizon-graded `Limit.barrierConst ... sigma`.
- **`0 <= S_in n` is needed in `barrierHiConst_mono_of_nonneg` and *not* in
  `Sin_le_barrierHiConst`.** In the first, the step's Grönwall arm is a product `(S_in + P) . E`
  with `E >= 1`, and a negative left factor **reverses** under a larger `E` — monotonicity is
  genuinely false without it. In the second, a two-way split replaces it: at order `n + 1` either
  `S_in(n+1) <= 1`, and the base clamp already covers it, or `S_in(n+1) > 1 > 0`, and the Grönwall
  arm does. The asymmetry is deliberate.
- The clamp `barrierGradeHi` is `Limit.barrierGrade`'s, one grading up, and for the identical
  recorded reason: `hbarrierHi` asks its grading to be `Monotone` on all of `R`, while every
  constant here turns around below `0` (through `Limit.shearEnvConst`, through
  `Limit.dtTopConst`'s `(1 + sigma)`, and through `Limit.barrierConst`). Nothing is weakened —
  the consumers read `B` only at `sigma >= 0` and at `(Limit.glueIndex t : R) >= 0`.
- No `alignment:` rows: items 14 and 15 carry no source label — they are the constant of
  `eq:P00-continuation` graded by the velocity-moment order, and the labelled statement is the
  estimate that concludes at them (blueprint items 21–23, unwritten). `source:` is set because the
  module exists for that estimate.

## Downstream users

The still-unwritten `Limit/Existence/Barrier/GradedClosure.lean` (item 18 instantiates
`barrierHiStep`), `GradedGrowth.lean` (item 21 concludes at `barrierHi`), `MainHi.lean` (item 22)
and `UnconditionalHi.lean` (item 23, where `barrierGradeHi_order`, `barrierGradeHi_horizon` and
`Sin_le_barrierGradeHi` fill the `hBorder` / `hBhorizon` / `hSinB` slots of
`Limit.exists_global_regProfileHiSolution_of_barrier`,
`Limit.exists_family_regProfileHiSolution` and the two
`Limit.exists_globalData13_solution_fields_glued_of_barrierHi{,_gev}`).

## Deferred tasks

- `DEC-P20-graded-order0-clamp` — **owed, and filed with the graded headline** (blueprint §10.6
  item 7). This file lands the definition that forces the clamp; the weakened conclusion first
  appears at item 21.
- `DEC-P20-barrier-horizon-uniform` — its graded and Gevrey halves close only with item 23.
- `MATH-P20-apriori-barrier` — the graded form stays open; this file is a prerequisite of the
  estimate, not progress on the estimate.
- `HYG-all-lean-hard-cap` — **filed in this commit**, and it is a pre-existing failure rather than
  one this invocation caused. `python scripts/check_file_sizes.py` exits nonzero on **two** files,
  not one: the known `Meta/AxiomsAudit.lean` and `LandauDamping/All.lean`, which was already 1694
  lines (194 past the 1500-line hard cap) at `63204d4`. Wiring these two modules in took it to
  1724, recorded rather than absorbed. `check_file_sizes.py` is not in `AGENTS.md`'s
  once-per-packet gate list, which is why nobody had registered it — the same mechanism
  `HYG-axioms-audit-hard-cap` diagnoses for its own file.
