---
module_path: LandauDamping/Limit/Existence/HiSetup.lean
import_path: LandauDamping.Limit.Existence.HiSetup
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: prop:P00-local
    declaration: exists_picardSetupHi
    status: partial
    divergence: "Satisfiability of the GRADED hypothesis bundle, in the pointwise envelope on the
      coefficient carrier: the label asserts local solvability for every fixed positive `eps` and
      finite `T`, with `T` running up to a maximal time, whereas this produces, at each fixed
      absolute horizon `T`, one explicit admissible window radius positive and uniform in the base
      point, at which all three smallness conditions hold at EVERY velocity-moment order. No maximal
      interval and no uniqueness are claimed, and the all-order data it consumes is the added
      hypothesis disclosed on `Limit.MomentData`."
  - label: prop:P00-local
    declaration: exists_picardSetupHi_zero
    status: partial
    divergence: "The same graded inhabitation statement specialised to base time `0` with the
      absolute horizon equal to the window radius, i.e. the landed base-`0` shape, so that a
      consumer written against `Limit.exists_picardSetup_zero` has a graded counterpart. No maximal
      interval and no uniqueness are claimed."
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - picard
  - moment-hierarchy
---

# `LandauDamping/Limit/Existence/HiSetup.lean`

P20b **Layer I4, part 2** — the graded Picard setup and its inhabitants. Blueprint items 24 and 25.

## Main definitions

- `PicardSetupHi` — **item 24**, the hypothesis bundle of the graded construction. Five fields.
  `hbase` is the landed `Limit.PicardSetup` **verbatim**, at the order-`0` slices `S_in(0)` /
  `S_{f0}(0)` of the two graded budgets (so everything the order-`0` contraction needs is literally
  available on a graded setup, with no restatement); `hdata` is `Limit.MomentData`;
  `htop : r . Top <= 1/2` is blueprint §0.4's **single** new *contraction-side* smallness condition —
  one condition, uniform in the order, and that uniformity is exactly `Limit.rhsMomentTop`'s
  independence of the order; `hzero` is the graded order-`0` **ball** condition; and `hone : 1 <= S_0`.
  The last two are a disclosed addition to the blueprint's three — see the compatibility note.
- `budget` (`PicardSetupHi` namespace) — `Limit.momentBudget` at the setup's own parameters.

## Main theorems

- `mono_radius` — **a graded setup shrinks freely in the elapsed radius, at the same absolute
  horizon.** All three smallness conditions read "absolute constant times elapsed factor" with a
  nonnegative constant, so decreasing `r` only makes them easier. This is what the absolute/elapsed
  separation buys and what any graded restart or continuation consumes.
- `budget_zero`, `budget_monotone`, `budget_nonneg` — the budget's three facts, at the setup.
- `budget_ball` — the graded ball inequality at the setup's own budget, at **every** order and with
  no argument: `Limit.momentBudget_ball` at the bundle's `htop` and `hzero`.
- `one_le_budget` — `1 <= budget n` at every order, `hone` widened by monotonicity. This is what
  `Limit.rhsMomentEnvConst_le_of_order`'s absorption of the background constant consumes, in
  `HiParam.lean`.
- `exists_picardSetupHi` — **item 25.** `PicardSetupHi` has inhabitants at every graded datum and
  every base time, with a window radius positive and depending only on
  `(eps, q0, T, C_W, S_{f0}(0), S_in(0))`. The landed `Limit.exists_picardSetup`'s proof with a
  **third and fourth** minimand: with the ball radius `S_0 := S_in(0) + 1` and the constants at the
  fixed absolute horizon `T` giving `C_1`, `L_1`, `A_1`, `B_1`,
  `r := min 1 (min (1/(C_1+1)) (min (1/(2(L_1+1))) (min (1/(2(A_1+1))) (1/(B_1+1)))))` satisfies all
  four conditions. **No monotonicity in the horizon is needed** — the constants already sit at `T`,
  which is why the re-issued item is *shorter* than the pre-P20a plan.
- `exists_picardSetupHi_zero` — the base-`0` corollary, pinning the absolute horizon equal to the
  window radius. Proved directly rather than by specialization, because that pinning forces every
  constant to be coarsened from `T = 1` (`Limit.rhsEnvConst_le_of_le`,
  `Limit.rhsLipEnvConst_le_of_le`, `Limit.rhsMomentTop_le_of_le` and — added for the new `hzero`
  field — `Limit.rhsMomentLow_le_of_le`).

## Mathematical role

`run_acceleration.md` §7: a hypothesis bundle whose inhabitants are not exhibited proves nothing.
`exists_picardSetupHi` is what makes every graded statement of Layers I5–I7 non-vacuous.

The quantifier order is `exists r, forall t0`, never `forall t0, exists r` — `AGENTS.md`'s
constants-uniform-by-type rule, and the shape a continuation induction needs (a step length that does
not shrink as the base point moves).

## Compatibility notes

- ⚠ **Degenerate parameter** (`run_acceleration.md` §8.4, the same check P20a made on
  `Limit.exists_picardSetup`). At `T = 0` the inner quantifier of `exists_picardSetupHi` is
  **vacuous** — no `t0` satisfies `|t0| + r <= 0` with `r > 0` — so the statement is true and says
  nothing; every consumer must pass a `T` strictly larger than the base times it needs. The base-`0`
  corollary is not affected: it produces its own strictly positive horizon.
- ⚠ **Role separation (blueprint §2, risk R-A0).** `htop` reads "absolute constant `Top(T)` times
  **elapsed** factor `r`", the same shape as the landed `hball`/`hcontr`. Writing `T` in the factor
  slot would give a strictly stronger smallness condition that still compiles and would silently
  reintroduce P20a §0.1's `2T` collapse — the one failure mode a green build cannot catch.
- ⚠ **Disclosed divergence from blueprint item 24, which lists three fields.** `hzero` and `hone`
  are added, and **no consumer gains a hypothesis**: both are discharged inside item 25 by two
  further minimands in the same `min`, so the entry point still takes exactly the data item 18
  supplies. The reason they are fields rather than arguments is mechanical. The landed `hball`
  inside `hbase` reads `S_in(0) + rhsEnvConst … . r <= S_0`, which is *not* the order-`0` graded ball
  condition: the graded top constant carries an extra factor `<T>` and the graded low constant
  carries `Limit.quadLowConst 0` on top of the background term (blueprint §0.4), so `hbase.hball`
  does not imply it and item 17 (`Limit.momentBudget_ball`) takes it as an explicit argument. And the
  per-order derivative bound of the Duhamel integrand needs `1 <= Shat(n-1)` to absorb the background
  constant (`Limit.rhsMomentEnvConst_le_of_order`'s `hone`). Threading both through items 26–38 would
  put two extra hypotheses on roughly ten declarations; carrying them on the bundle keeps every
  downstream signature at one hypothesis, which is what the bundle is for. Disclosed on
  `BudgetRec.lean`'s page as well.
- Item 25's hypothesis `0 <= S_in(0)` is dropped, being derivable from
  `Limit.MomentData.hinenvZero.nonneg`; its envelope/smoothness/monotonicity hypotheses are carried
  inside the `Limit.MomentData` argument rather than separately, which is what item 18 exists for.
- Both the base-point-uniform form and the base-`0` corollary are landed deliberately: the blueprint
  records this as the one place P20a's "do not proliferate `_zero` corollaries" rule is worth an
  exception, because it is the entry point of the construction.

## Downstream users

`Limit/Existence/HiParam.lean` (blueprint item 23), and Layers I5–I7 of blueprint Part A
(`HiPicard.lean`, `HiLimit.lean`, `MomentEqn.lean`).

## Deferred tasks

`DEC-P20b-hierarchy-basetime` (the record of GATE P20b-E's decided branch) stays open until Part A
lands.
