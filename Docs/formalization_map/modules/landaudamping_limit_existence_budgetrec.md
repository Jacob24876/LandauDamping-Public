---
module_path: LandauDamping/Limit/Existence/BudgetRec.lean
import_path: LandauDamping.Limit.Existence.BudgetRec
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15-epsilon-limit-scattering
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - envelope
  - moment-hierarchy
  - constants
---

# `LandauDamping/Limit/Existence/BudgetRec.lean`

P20b **Layer I3, part 2** — the graded budget, and "one horizon serves every order". Blueprint items
16 and 17.

## Main definitions

- `momentBudget` — **item 16.** `Shat(0) = S_0` and
  `Shat(n+1) = max (Shat n) (2 . (S_in(n+1) + r . Low(n+1) . Shat n))`. A plain structural recursion
  reading **one** previous value, which is all the collapse of `Budget.lean` needs. Two design
  choices carry the whole proof of `momentBudget_ball`: the `max` with the previous value makes the
  budget monotone *by construction*, so no growth estimate on `Low` is ever needed; and the factor
  `2` leaves half of `Shat(n+1)` unspent, which is exactly the half `htop` fills.
  **Role check (blueprint §2):** the `r` is the **elapsed** factor the Duhamel integral contributes
  (`Limit.envBound_intervalIntegral`'s `B . |t - t0| <= B . r`); the `T` inside
  `Limit.rhsMomentLow` is **absolute** and must not become `r`.

## Main theorems

- `momentBudget_zero`, `momentBudget_succ` — the two equation lemmas, so that no proof below unfolds
  the definition.
- `momentBudget_monotone` — monotone, **with no hypothesis at all**, from the `max`.
- `momentBudget_nonneg` — nonnegative, from `0 <= S_0` alone.
- `momentBudget_ball` — **item 17, and the whole content of "one horizon serves every order."**
  `S_in(n) + r . (Top . Shat(n) + Low(n) . Shat(n-1)) <= Shat(n)` at every `n`, from the single
  order-independent smallness condition `htop : r . Top <= 1/2` plus the order-`0` instance `hzero`.
  The step is two halves of `Shat(n+1)`: the recursion gives
  `2 . (S_in(n+1) + r . Low(n+1) . Shat(n)) <= Shat(n+1)`, and `htop` gives
  `r . Top . Shat(n+1) <= Shat(n+1)/2` — which is where `Top`'s independence of the order is spent,
  since a single `r` cannot beat a growing `Top(n)`.

## Mathematical role

Under the base-time generalization (GATE P20b-E branch (E-i)) `momentBudget_ball` says something
sharper than its pre-P20a form: the smallness is on the **elapsed** radius at a **fixed absolute**
horizon `T`, so one budget serves every order *and* every base time sharing `T` — which is what
`Limit.PicardSetup.mono_radius` and `Limit.PicardSetupHi.mono_radius` make usable.

## Downstream users

`Limit/Existence/HiSetup.lean` (`PicardSetupHi.budget` and its four projections), and the graded ball
estimate of Layer I5 (blueprint item 28).

## Compatibility notes

- ⚠ **Divergence from the blueprint's item text, disclosed.** Item 17's `hzero` is stated as the
  order-`0` instance of the conclusion, `S_in(0) + r . (Top . S_0 + Low(0) . S_0) <= S_0`, rather
  than as the blueprint's `S_in(0) + r . rhsEnvConst d heps q0 T C_W (Sf0 0) S_0 <= S_0`. **The
  blueprint's form does not imply the base case and the theorem is false with it**, for exactly the
  reason blueprint §0.4 gives: the graded top constant carries the extra factor `<T>` that the landed
  order-`0` constant does not, and the graded low constant carries `Limit.quadLowConst 0` on top of
  the background term, so the landed ball condition `hball` is strictly too weak to serve as the base
  case. The present `hzero` is the *literal* `n = 0` case of the conclusion, which is what the
  blueprint's sketch says it is; it is discharged downstream exactly as `hball` is, by shrinking the
  elapsed radius `r`. This makes item 17's hypothesis stronger, hence the theorem weaker than the
  blueprint's text. No source label is attached to the item, so no `alignment:` row changes.
  **Resolved downstream:** `Limit.PicardSetupHi` now carries this `hzero` as a *field*, discharged
  inside `Limit.exists_picardSetupHi` by a fourth minimand, so no consumer of Layers I5–I7 sees it as
  a hypothesis. See `HiSetup.lean`'s page.
- Item 17's `hSin`, `hSf0` and `hr` are omitted: the induction uses none of them, and only
  `0 <= S_0` is needed. Dropping an unused hypothesis strengthens the statement.
- No `alignment:` rows: both items carry `label:—` in the blueprint. The budget is a construct of the
  existence proof.

## Deferred tasks

None of its own.
